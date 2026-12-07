"""Long-running workers for differential fuzzing (plan §5.2): the spec and the three reference
parsers, each one process for the whole run, asked one document at a time.

Every worker speaks the contract of `oracle/spike/canon_diff.py`: one line in, one line out. The
reference parsers run their `pruvo-canon` program in their pinned image with no network
(`oracle/docker/<lib>/`); the spec runs `oracle/examples/suite_check.rs`. Each answer has a time
limit; a worker that misses it is killed and restarted, and the document's result is `timeout`.

A result is one of ("ok", canonical form), ("reject", reason), ("limit", "limit") for the
spec's expansion budget, or ("timeout", "") and ("crash", message).
"""
import os, pathlib, select, subprocess, sys, time, uuid

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "oracle" / "spike"))
import xmlts_run as xr  # noqa: E402  (decoding, as the W3C run decodes)

LIBS = ["libxml2", "expat", "xerces-c"]
TOOLS = ["spec"] + LIBS


LEFT = set()  # containers whose removal failed; Panel.close tries them again


def remove_container(name):
    """Removes the named container; True when it is gone (removed, or never there)."""
    try:
        r = subprocess.run(["docker", "rm", "-f", name], stdout=subprocess.DEVNULL,
                           stderr=subprocess.PIPE, timeout=30, text=True)
    except (OSError, subprocess.TimeoutExpired):
        return False
    return r.returncode == 0 or "No such container" in r.stderr


class Worker:
    """One tool as a child process, with a line protocol and a per-answer deadline. A reference
    parser runs in a named container, so that stopping the worker removes the container too: a
    parser busy on a document does not stop when its `docker run` client is killed. The name holds
    a random UUID, so a removal never reaches another campaign's container on the same daemon."""

    def __init__(self, tool, timeout):
        self.tool, self.timeout = tool, timeout
        self.proc, self.buf, self.name, self.late = None, b"", None, False

    def _start(self):
        if self.tool == "spec":
            exe = ROOT / "target" / "release" / "examples" / "suite_check"
            cmd = [str(exe)]
        else:
            self.name = f"pruvo-fuzz-{self.tool}-{uuid.uuid4().hex}"
            cmd = ["docker", "run", "--rm", "--name", self.name, "--network", "none", "-i",
                   f"pruvo-oracle-{self.tool}", "pruvo-canon"]
        self.proc = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                     stderr=subprocess.DEVNULL, cwd=ROOT)
        self.buf = b""

    def stop(self):
        if self.proc:
            proc, self.proc = self.proc, None
            proc.kill()
            try:
                proc.wait(timeout=30)
            except subprocess.TimeoutExpired:
                print(f"warning: {self.tool} client did not exit", file=sys.stderr)
        if self.name:
            name, self.name = self.name, None
            if not remove_container(name):
                LEFT.add(name)

    def send(self, doc):
        """Sends the document (bytes) without waiting for the answer."""
        if not self.proc:
            self._start()
        if self.tool == "spec":
            text = xr.decode(doc)
            if not isinstance(text, str):
                self.pending = ("reject", "ENCODING")
                return
            line = xr.hexes(text) + "\t-\n"
        else:
            line = doc.hex() + "\n"
        self.pending = None
        try:
            self.proc.stdin.write(line.encode())
            self.proc.stdin.flush()
        except BrokenPipeError:
            self.pending = ("crash", "worker exited")
            self.stop()

    def receive(self, deadline):
        """The answer to the last document sent, waiting until `deadline` (time.monotonic())."""
        if self.pending:
            return self.pending
        fd = self.proc.stdout.fileno()
        while b"\n" not in self.buf:
            # The deadline is shared by the four tools: an answer already waiting is read even
            # when the time is up, so a slow tool does not turn the others' answers into timeouts.
            left = max(0.0, deadline - time.monotonic())
            if not select.select([fd], [], [], left)[0]:
                self.late = True  # the panel stops it once every answer has been read
                return ("timeout", "")
            chunk = os.read(fd, 1 << 16)
            if not chunk:
                self.stop()
                return ("crash", "worker exited")
            self.buf += chunk
        line, self.buf = self.buf.split(b"\n", 1)
        v, _, x = line.decode("utf-8", "replace").partition("\t")
        if self.tool == "spec":
            if v == "ok":
                return ("ok", "".join(chr(int(h, 16)) for h in x.split()))
            return ("limit", "limit") if v == "limit" else ("reject", v)
        if v == "ok":
            return ("ok", bytes.fromhex(x).decode("utf-8", "replace"))
        return ("reject", x)


class Panel:
    """The four tools, asked together: each document goes to all four, then the answers are
    read, each within the time limit."""

    def __init__(self, timeout=10.0):
        self.workers = [Worker(t, timeout) for t in TOOLS]
        self.timeout = timeout

    def ask(self, doc):
        for w in self.workers:
            w.send(doc)
        deadline = time.monotonic() + self.timeout
        for w in self.workers:
            w.late = False
        # Every answer is read before any late worker is stopped, so the time a cleanup takes
        # never lets another worker's answer in after the deadline.
        results = [w.receive(deadline) for w in self.workers]
        for w in self.workers:
            if w.late:
                w.stop()
        return results

    def close(self):
        """Stops every worker, even when stopping one of them fails."""
        for w in self.workers:
            try:
                w.stop()
            except Exception as e:  # noqa: BLE001  (the others must still stop)
                print(f"warning: stopping {w.tool}: {e}", file=sys.stderr)
        for name in sorted(LEFT):
            if remove_container(name):
                LEFT.discard(name)
            else:
                print(f"warning: could not remove container {name}", file=sys.stderr)


def agree(results):
    """All reject, or all accept with the same canonical form. A limit, timeout or crash is
    never an agreement."""
    if all(v == "reject" for v, _ in results):
        return True
    return all(v == "ok" for v, _ in results) and len({x for _, x in results}) == 1


def pattern(results):
    """The shape of a disagreement, as `canon_diff.py` writes it: R reject, L the spec's
    expansion budget, T timeout, C crash, and a letter per distinct accepted form."""
    forms, shape = {}, []
    for v, x in results:
        if v == "ok":
            shape.append(forms.setdefault(x, "ABCD"[len(forms)]))
        else:
            shape.append({"reject": "R", "limit": "L", "timeout": "T", "crash": "C"}[v])
    return " ".join(shape)

#!/usr/bin/env python3
"""Write a release's notes from the format's claims file. Usage: scripts/release_notes.py FORMAT VERSION COMMIT"""

import json
import sys
from pathlib import Path


def main(name, version, commit):
    claims = json.loads((Path(__file__).resolve().parent.parent / f"formats/{name}/claims.json").read_text(encoding="utf-8"))
    file, repo = f"pruvo-{name}-{version}", "thepolytheist/pruvo"
    steps = "".join(f"{s['run']}\n" for s in claims["reproduce"]["steps"])
    out = [
        f"{claims['title']}, as source, from commit {commit}.",
        "**This is a pre-release. No version of Pruvo is supported for production use yet** ([security "
        f"policy](https://github.com/{repo}/blob/{commit}/SECURITY.md)).",
        "## What is proven",
        "\n".join(f"- {c['statement']} (`{c['id']}`)" for c in claims["claims"] if c["assurance"] == "proven"),
        "## Before you use it",
        "\n".join(f"- {x['text']} **{x['caller_must']}**" for x in claims["limits"] if x["kind"] == "hazard"),
        f"`{file}.claims.json` has the exact statements, what is trusted and every other limit. "
        f"[Spec review](https://github.com/{repo}/blob/{commit}/formats/{name}/claims.json): {claims['spec_review']['text']}",
        "## Check it",
        "```bash\n"
        f"sha256sum -c {file}.sha256\n"
        f"gh attestation verify {file}.tar.gz --repo {repo} \\\n"
        f"  --signer-workflow {repo}/.github/workflows/release.yml\n"
        "```",
        f"`{file}.sigstore.json` is the signature on the archive, the claims file and `block.yaml`. With "
        f"`--bundle {file}.sigstore.json`, the last command reads it from there and not from GitHub.",
        "The signature says that this repository's release workflow built the file from that commit. It does not "
        f"say that the proofs hold. To check them yourself, on {claims['reproduce']['platform']}:",
        "```bash\n"
        f"tar -xzf {file}.tar.gz && cd {file}\n"
        f"{steps}"
        "```",
    ]
    print("\n\n".join(out))


if __name__ == "__main__":
    if len(sys.argv) != 4:
        sys.exit(__doc__)
    main(*sys.argv[1:])

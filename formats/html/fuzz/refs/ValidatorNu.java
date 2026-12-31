import java.io.BufferedReader;
import java.io.InputStreamReader;
import java.io.PrintStream;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.HexFormat;
import java.util.List;
import nu.validator.htmlparser.common.DocumentMode;
import nu.validator.htmlparser.common.TokenHandler;
import nu.validator.htmlparser.common.XmlViolationPolicy;
import nu.validator.htmlparser.impl.CoalescingTreeBuilder;
import nu.validator.htmlparser.impl.ElementName;
import nu.validator.htmlparser.impl.HtmlAttributes;
import nu.validator.htmlparser.impl.Tokenizer;
import nu.validator.htmlparser.impl.UTF16Buffer;

/**
 * validator.nu's parser, from which Firefox's is translated, as a reference tokenizer and parser (see
 * ../README.md for the format of a line). It gives its errors as sentences, so they are not compared.
 */
public final class ValidatorNu implements TokenHandler {
    private final boolean foreign;
    private final StringBuilder out = new StringBuilder();
    private final StringBuilder text = new StringBuilder();

    private ValidatorNu(boolean foreign) {
        this.foreign = foreign;
    }

    private static String hex(String s) {
        return HexFormat.of().formatHex(s.getBytes(StandardCharsets.UTF_8));
    }

    private static String optional(String s) {
        return s == null ? "-" : hex(s);
    }

    private void token(String s) {
        if (text.length() > 0) {
            out.append("t:").append(hex(text.toString())).append(',');
            text.setLength(0);
        }
        out.append(s);
    }

    @Override public void startTokenization(Tokenizer self) {
    }

    @Override public boolean wantsComments() {
        return true;
    }

    @Override public void doctype(String name, String publicId, String systemId, boolean forceQuirks) {
        token("d:" + optional(name) + ":" + optional(publicId) + ":" + optional(systemId) + ":"
                + (forceQuirks ? 1 : 0) + ",");
    }

    @Override public void startTag(ElementName name, HtmlAttributes attributes, boolean selfClosing) {
        StringBuilder s = new StringBuilder("s:" + hex(name.getName()) + ":" + (selfClosing ? 1 : 0) + ":");
        for (int i = 0; i < attributes.getLength(); i++) {
            s.append(hex(attributes.getQNameNoBoundsCheck(i))).append('=');
            s.append(hex(attributes.getValueNoBoundsCheck(i))).append(';');
        }
        token(s + ",");
    }

    @Override public void endTag(ElementName name) {
        token("e:" + hex(name.getName()) + ",");
    }

    @Override public void comment(char[] buf, int start, int length) {
        token("c:" + hex(new String(buf, start, length)) + ",");
    }

    @Override public void processingInstruction(String target, char[] buf, int start, int length) {
        token("p:" + hex(target) + ":" + hex(new String(buf, start, length)) + ",");
    }

    @Override public void characters(char[] buf, int start, int length) {
        text.append(buf, start, length);
    }

    @Override public void zeroOriginatingReplacementCharacter() {
        text.append('\uFFFD');
    }

    @Override public void zeroOrReplacementCharacter() {
        text.append('\0');
    }

    @Override public void eof() {
        token(".");
    }

    @Override public void endTokenization() {
    }

    @Override public boolean cdataSectionAllowed() {
        return foreign;
    }

    @Override public void ensureBufferSpace(int inputLength) {
    }

    private static int state(String content) {
        return switch (content) {
            case "data" -> Tokenizer.DATA;
            case "rcdata" -> Tokenizer.RCDATA;
            case "rawtext" -> Tokenizer.RAWTEXT;
            case "script" -> Tokenizer.SCRIPT_DATA;
            case "plaintext" -> Tokenizer.PLAINTEXT;
            case "cdata" -> Tokenizer.CDATA_SECTION;
            default -> throw new IllegalArgumentException(content);
        };
    }

    private static void allow(Tokenizer tokenizer) {
        tokenizer.setCommentPolicy(XmlViolationPolicy.ALLOW);
        tokenizer.setContentNonXmlCharPolicy(XmlViolationPolicy.ALLOW);
        tokenizer.setContentSpacePolicy(XmlViolationPolicy.ALLOW);
        tokenizer.setNamePolicy(XmlViolationPolicy.ALLOW);
        tokenizer.setXmlnsPolicy(XmlViolationPolicy.ALLOW);
        tokenizer.setProcessingInstructionsEnabled(true);
    }

    private static void run(Tokenizer tokenizer, String input) throws Exception {
        char[] chars = input.toCharArray();
        UTF16Buffer buffer = new UTF16Buffer(chars, 0, chars.length);
        boolean lastWasCR = false;
        while (buffer.hasMore()) {
            buffer.adjust(lastWasCR);
            lastWasCR = false;
            if (buffer.hasMore()) {
                lastWasCR = tokenizer.tokenizeBuffer(buffer);
            }
        }
        tokenizer.eof();
        tokenizer.end();
    }

    private static String tokenize(String content, String last, boolean foreign, String input) throws Exception {
        ValidatorNu handler = new ValidatorNu(foreign);
        Tokenizer tokenizer = new Tokenizer(handler, true);
        allow(tokenizer);
        tokenizer.start();
        if (last.equals("-")) {
            tokenizer.setState(state(content));
        } else {
            tokenizer.setStateAndEndTagExpectation(state(content), last);
        }
        run(tokenizer, input);
        return handler.out.toString();
    }

    /** A node of the tree. {@code open} is what the Web Platform Tests write for it, without the indentation. */
    private static final class Node {
        private Node parent;
        private final List<Node> children = new ArrayList<>();
        private String open;
        private StringBuilder text;
        private final List<String[]> attributes = new ArrayList<>();

        private void add(HtmlAttributes from) {
            for (int i = 0; i < from.getLength(); i++) {
                String prefix = switch (from.getURINoBoundsCheck(i)) {
                    case "http://www.w3.org/1999/xlink" -> "xlink ";
                    case "http://www.w3.org/XML/1998/namespace" -> "xml ";
                    case "http://www.w3.org/2000/xmlns/" -> "xmlns ";
                    default -> "";
                };
                String name = prefix + from.getLocalNameNoBoundsCheck(i);
                if (attributes.stream().noneMatch(a -> a[0].equals(name))) {
                    attributes.add(new String[] {name, from.getValueNoBoundsCheck(i)});
                }
            }
        }

        private void insert(int at, Node child) {
            child.detach();
            child.parent = this;
            children.add(at, child);
        }

        private void append(Node child) {
            insert(children.size(), child);
        }

        private void insertText(int at, String s) {
            if (at > 0 && children.get(at - 1).text != null) {
                children.get(at - 1).text.append(s);
                return;
            }
            Node n = new Node();
            n.text = new StringBuilder(s);
            insert(at, n);
        }

        private void detach() {
            if (parent != null) {
                parent.children.remove(place());
                parent = null;
            }
        }

        private int place() {
            for (int i = parent.children.size() - 1;; i--) {
                if (parent.children.get(i) == this) {
                    return i;
                }
            }
        }

        private void dump(int depth, StringBuilder out) {
            for (Node c : children) {
                String indent = "| " + "  ".repeat(depth);
                out.append(indent).append(c.text != null ? "\"" + c.text + "\"" : c.open).append('\n');
                c.attributes.sort(Comparator.comparing(a -> a[0]));
                for (String[] a : c.attributes) {
                    out.append(indent).append("  ").append(a[0]).append("=\"").append(a[1]).append("\"\n");
                }
                boolean template = c.text == null && c.open.equals("<template>");
                if (template) {
                    out.append(indent).append("  content\n");
                }
                c.dump(depth + (template ? 2 : 1), out);
            }
        }
    }

    /** The tree builder. Like the parser's own, it keeps a template's contents as the element's children. */
    private static final class Tree extends CoalescingTreeBuilder<Node> {
        private final Node document = new Node();
        private String mode = "no";

        private static Node node(String open) {
            Node n = new Node();
            n.open = open;
            return n;
        }

        @Override protected Node createElement(String ns, String name, HtmlAttributes attributes, Node parent) {
            Node n = node(switch (ns) {
                case "http://www.w3.org/2000/svg" -> "<svg ";
                case "http://www.w3.org/1998/Math/MathML" -> "<math ";
                default -> "<";
            } + name + ">");
            n.add(attributes);
            return n;
        }

        @Override protected Node createElement(String ns, String name, HtmlAttributes attributes, Node form,
                Node parent) {
            return createElement(ns, name, attributes, parent);
        }

        @Override protected Node createHtmlElementSetAsRoot(HtmlAttributes attributes) {
            Node n = createElement("http://www.w3.org/1999/xhtml", "html", attributes, null);
            document.append(n);
            return n;
        }

        @Override protected void detachFromParent(Node element) {
            element.detach();
        }

        @Override protected boolean hasChildren(Node element) {
            return !element.children.isEmpty();
        }

        @Override protected void appendElement(Node child, Node newParent) {
            newParent.append(child);
        }

        @Override protected void appendChildrenToNewParent(Node oldParent, Node newParent) {
            while (!oldParent.children.isEmpty()) {
                newParent.append(oldParent.children.get(0));
            }
        }

        @Override protected void insertFosterParentedChild(Node child, Node table, Node stackParent) {
            if (table.parent != null) {
                child.detach();
                table.parent.insert(table.place(), child);
            } else {
                stackParent.append(child);
            }
        }

        @Override protected Node createAndInsertFosterParentedElement(String ns, String name,
                HtmlAttributes attributes, Node table, Node stackParent) {
            Node n = createElement(ns, name, attributes, null);
            insertFosterParentedChild(n, table, stackParent);
            return n;
        }

        @Override protected void insertFosterParentedCharacters(String text, Node table, Node stackParent) {
            if (table.parent != null) {
                table.parent.insertText(table.place(), text);
            } else {
                stackParent.insertText(stackParent.children.size(), text);
            }
        }

        @Override protected void appendCharacters(Node parent, String text) {
            parent.insertText(parent.children.size(), text);
        }

        @Override protected void appendComment(Node parent, String comment) {
            parent.append(node("<!-- " + comment + " -->"));
        }

        @Override protected void appendCommentToDocument(String comment) {
            appendComment(document, comment);
        }

        @Override protected void appendProcessingInstruction(Node parent, String target, String data) {
            parent.append(node("<?" + target + " " + data + "?>"));
        }

        @Override protected void appendProcessingInstructionToDocument(String target, String data) {
            appendProcessingInstruction(document, target, data);
        }

        @Override protected void addAttributesToElement(Node element, HtmlAttributes attributes) {
            element.add(attributes);
        }

        @Override protected void appendDoctypeToDocument(String name, String publicId, String systemId) {
            String ids = publicId.isEmpty() && systemId.isEmpty() ? "" : " \"" + publicId + "\" \"" + systemId + "\"";
            document.append(node("<!DOCTYPE " + name + ids + ">"));
        }

        @Override protected void documentMode(DocumentMode m, String publicId, String systemId) {
            mode = switch (m) {
                case QUIRKS_MODE -> "quirks";
                case ALMOST_STANDARDS_MODE -> "limited";
                default -> "no";
            };
        }
    }

    /** The tree of a document, or of the fragment that {@code context} gives, and the document's mode. */
    private static String tree(String context, boolean scripting, String input) throws Exception {
        Tree builder = new Tree();
        builder.setNamePolicy(XmlViolationPolicy.ALLOW);
        builder.setScriptingEnabled(scripting);
        builder.setIgnoringComments(false);
        if (!context.equals("-")) {
            String[] c = context.split(":");
            builder.setFragmentContext(c[1].intern(), switch (c[0]) {
                case "svg" -> "http://www.w3.org/2000/svg";
                case "math" -> "http://www.w3.org/1998/Math/MathML";
                default -> "http://www.w3.org/1999/xhtml";
            }, null, false);
        }
        Tokenizer tokenizer = new Tokenizer(builder, true);
        allow(tokenizer);
        tokenizer.start();
        run(tokenizer, input);
        StringBuilder out = new StringBuilder();
        (context.equals("-") ? builder.document : builder.document.children.get(0)).dump(0, out);
        return hex(out.toString()) + " " + builder.mode;
    }

    public static void main(String[] args) throws Exception {
        BufferedReader in = new BufferedReader(new InputStreamReader(System.in, StandardCharsets.US_ASCII));
        PrintStream out = new PrintStream(System.out, false, StandardCharsets.US_ASCII);
        for (String line = in.readLine(); line != null; line = in.readLine()) {
            String[] f = line.split(" ", -1);
            String input = new String(HexFormat.of().parseHex(f[3]), StandardCharsets.UTF_8);
            boolean flag = f[2].equals("1");
            out.println(f[0].equals("tree") ? tree(f[1], flag, input) : tokenize(f[0], f[1], flag, input) + " ?");
        }
        out.flush();
    }
}

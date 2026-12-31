import java.io.BufferedReader;
import java.io.InputStreamReader;
import java.io.PrintStream;
import java.nio.charset.StandardCharsets;
import java.util.HexFormat;
import nu.validator.htmlparser.common.TokenHandler;
import nu.validator.htmlparser.common.XmlViolationPolicy;
import nu.validator.htmlparser.impl.ElementName;
import nu.validator.htmlparser.impl.HtmlAttributes;
import nu.validator.htmlparser.impl.Tokenizer;
import nu.validator.htmlparser.impl.UTF16Buffer;

/**
 * validator.nu's tokenizer, from which Firefox's is translated, as a reference tokenizer (see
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

    private static String tokenize(String content, String last, boolean foreign, String input) throws Exception {
        ValidatorNu handler = new ValidatorNu(foreign);
        Tokenizer tokenizer = new Tokenizer(handler, true);
        tokenizer.setCommentPolicy(XmlViolationPolicy.ALLOW);
        tokenizer.setContentNonXmlCharPolicy(XmlViolationPolicy.ALLOW);
        tokenizer.setContentSpacePolicy(XmlViolationPolicy.ALLOW);
        tokenizer.setNamePolicy(XmlViolationPolicy.ALLOW);
        tokenizer.setXmlnsPolicy(XmlViolationPolicy.ALLOW);
        tokenizer.setProcessingInstructionsEnabled(true);
        tokenizer.start();
        if (last.equals("-")) {
            tokenizer.setState(state(content));
        } else {
            tokenizer.setStateAndEndTagExpectation(state(content), last);
        }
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
        return handler.out.toString();
    }

    public static void main(String[] args) throws Exception {
        BufferedReader in = new BufferedReader(new InputStreamReader(System.in, StandardCharsets.US_ASCII));
        PrintStream out = new PrintStream(System.out, false, StandardCharsets.US_ASCII);
        for (String line = in.readLine(); line != null; line = in.readLine()) {
            String[] f = line.split(" ", -1);
            String input = new String(HexFormat.of().parseHex(f[3]), StandardCharsets.UTF_8);
            out.println(tokenize(f[0], f[1], f[2].equals("1"), input) + " ?");
        }
        out.flush();
    }
}

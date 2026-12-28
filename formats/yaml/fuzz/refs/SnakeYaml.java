// The driver for snakeyaml-engine. The contract is in formats/yaml/fuzz/README.md.

import java.io.BufferedReader;
import java.io.InputStreamReader;
import java.io.PrintStream;
import java.nio.charset.StandardCharsets;
import java.util.HexFormat;
import java.util.Optional;
import org.snakeyaml.engine.v2.api.LoadSettings;
import org.snakeyaml.engine.v2.api.lowlevel.Parse;
import org.snakeyaml.engine.v2.common.ScalarStyle;
import org.snakeyaml.engine.v2.events.*;

public class SnakeYaml {
  static void string(StringBuilder out, String mark, String s) {
    out.append(mark).append('\'');
    s.codePoints().forEach(c -> out.append(String.format("<%X>", c)));
    out.append('\'');
  }

  static void node(StringBuilder out, String mark, NodeEvent e, Optional<String> tag) {
    out.append(mark);
    e.getAnchor().ifPresent(a -> string(out, "&", a.getValue()));
    tag.ifPresent(t -> string(out, "!", t));
  }

  static String events(String text) {
    StringBuilder out = new StringBuilder();
    // The limits on aliases do not apply to events; that on the length of a text is above any here.
    for (Event event : new Parse(LoadSettings.builder().build()).parseString(text)) {
      switch (event) {
        case DocumentStartEvent e -> out.append(" +D");
        case DocumentEndEvent e -> out.append(" -D");
        case SequenceStartEvent e -> node(out, " +S", e, e.getTag());
        case SequenceEndEvent e -> out.append(" -S");
        case MappingStartEvent e -> node(out, " +M", e, e.getTag());
        case MappingEndEvent e -> out.append(" -M");
        case AliasEvent e -> string(out, " *", e.getAlias().getValue());
        case ScalarEvent e -> {
          node(out, e.getScalarStyle() == ScalarStyle.PLAIN ? " :" : " \"", e, e.getTag());
          string(out, "=", e.getValue());
        }
        default -> {}
      }
    }
    return out.toString();
  }

  public static void main(String[] args) throws Exception {
    BufferedReader in = new BufferedReader(new InputStreamReader(System.in, StandardCharsets.US_ASCII));
    PrintStream out = new PrintStream(new java.io.BufferedOutputStream(System.out), false, StandardCharsets.US_ASCII);
    for (String line; (line = in.readLine()) != null; ) {
      String text = new String(HexFormat.of().parseHex(line), StandardCharsets.UTF_8);
      try {
        out.print(events(text) + "\n");
      } catch (RuntimeException | StackOverflowError e) {
        out.print("reject\n");
      }
    }
    out.flush();
  }
}

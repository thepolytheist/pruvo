// The driver for snakeyaml-engine in values.py, with its Core schema. The contract is in
// formats/yaml/fuzz/README.md.

import java.io.BufferedReader;
import java.io.InputStreamReader;
import java.io.PrintStream;
import java.math.BigInteger;
import java.nio.charset.StandardCharsets;
import java.util.Collections;
import java.util.HexFormat;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import org.snakeyaml.engine.v2.api.Load;
import org.snakeyaml.engine.v2.api.LoadSettings;
import org.snakeyaml.engine.v2.schema.CoreSchema;

public class LoadSnakeYaml {
  /** Writes a value. `open` has the collections that it is inside of, by identity. */
  static void show(Object v, Set<Object> open, StringBuilder out) {
    if (v == null) {
      out.append(" null");
    } else if (v instanceof Boolean) {
      out.append(' ').append(v);
    } else if (v instanceof Integer || v instanceof Long || v instanceof BigInteger) {
      out.append(String.format(" int='%016X'", Double.doubleToLongBits(((Number) v).doubleValue())));
    } else if (v instanceof Double d) {
      out.append(String.format(" float='%016X'", Double.doubleToLongBits(d)));
    } else if (v instanceof String s) {
      out.append(" str='");
      s.codePoints().forEach(c -> out.append(String.format("<%X>", c)));
      out.append('\'');
    } else if (open.contains(v)) {
      out.append(" cycle");
    } else if (v instanceof List<?> l) {
      open.add(v);
      out.append(" +S");
      for (Object x : l) show(x, open, out);
      out.append(" -S");
      open.remove(v);
    } else if (v instanceof Map<?, ?> m) {
      open.add(v);
      out.append(" +M");
      for (var e : m.entrySet()) {
        show(e.getKey(), open, out);
        show(e.getValue(), open, out);
      }
      out.append(" -M");
      open.remove(v);
    } else {
      out.append(" bad");
    }
  }

  static String load(String text) {
    var out = new StringBuilder();
    var settings = LoadSettings.builder().setSchema(new CoreSchema()).build();
    try {
      for (Object v : new Load(settings).loadAllFromString(text)) show(v, Collections.newSetFromMap(new IdentityHashMap<>()), out);
    } catch (Exception | StackOverflowError e) {
      return "reject";
    }
    return out.append(" ok").toString();
  }

  public static void main(String[] args) throws Exception {
    var in = new BufferedReader(new InputStreamReader(System.in, StandardCharsets.UTF_8));
    var out = new PrintStream(System.out, false, StandardCharsets.UTF_8);
    for (String line; (line = in.readLine()) != null; ) {
      out.println(load(new String(HexFormat.of().parseHex(line), StandardCharsets.UTF_8)));
    }
    out.flush();
  }
}

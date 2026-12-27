// The driver for BurntSushi/toml. The contract is in formats/toml/fuzz/README.md.
package main

import (
	"bufio"
	"encoding/hex"
	"fmt"
	"io"
	"math"
	"os"
	"sort"
	"strings"
	"time"

	"github.com/BurntSushi/toml"
)

func str(s string, out *strings.Builder) {
	out.WriteByte('\'')
	for _, c := range s {
		fmt.Fprintf(out, "<%X>", c)
	}
	out.WriteByte('\'')
}

// The library marks the local kinds by the name of the time's location.
func datetime(t time.Time, out *strings.Builder) {
	kind := t.Location().String()
	if kind != "time-local" {
		fmt.Fprintf(out, "D%04d-%02d-%02d", t.Year(), t.Month(), t.Day())
	}
	if kind != "date-local" {
		fmt.Fprintf(out, "T%02d:%02d:%02d", t.Hour(), t.Minute(), t.Second())
		if f := strings.TrimRight(fmt.Sprintf("%09d", t.Nanosecond()), "0"); f != "" {
			out.WriteString("." + f)
		}
	}
	if !strings.HasSuffix(kind, "-local") {
		_, offset := t.Zone()
		fmt.Fprintf(out, "%+d", offset/60)
	}
}

func show(v any, out *strings.Builder) {
	switch v := v.(type) {
	case string:
		str(v, out)
	case int64:
		fmt.Fprintf(out, "%d", v)
	case float64:
		if math.IsNaN(v) {
			out.WriteString("fnan")
		} else {
			fmt.Fprintf(out, "f%016X", math.Float64bits(v))
		}
	case bool:
		fmt.Fprintf(out, "%t", v)
	case time.Time:
		datetime(v, out)
	case []any:
		out.WriteByte('[')
		for _, x := range v {
			show(x, out)
			out.WriteByte(',')
		}
		out.WriteByte(']')
	case []map[string]any:
		out.WriteByte('[')
		for _, x := range v {
			show(x, out)
			out.WriteByte(',')
		}
		out.WriteByte(']')
	case map[string]any:
		names := make([]string, 0, len(v))
		for k := range v {
			names = append(names, k)
		}
		sort.Strings(names)
		out.WriteByte('{')
		for _, k := range names {
			str(k, out)
			out.WriteByte(':')
			show(v[k], out)
			out.WriteByte(',')
		}
		out.WriteByte('}')
	default:
		panic(fmt.Sprintf("a value of type %T", v))
	}
}

func main() {
	in := bufio.NewReaderSize(os.Stdin, 1<<20)
	w := bufio.NewWriterSize(os.Stdout, 1<<20)
	defer w.Flush()
	for {
		line, err := in.ReadString('\n')
		if err == io.EOF {
			return
		}
		x, err := hex.DecodeString(strings.TrimSuffix(line, "\n"))
		if err != nil {
			panic(err)
		}
		var v map[string]any
		var out strings.Builder
		if _, err := toml.Decode(string(x), &v); err != nil {
			out.WriteString("reject")
		} else {
			show(v, &out)
		}
		fmt.Fprintln(w, out.String())
	}
}

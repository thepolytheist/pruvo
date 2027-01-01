// Driver of fxamacker/cbor for formats/cbor/fuzz/run.py. See the README.md there for the lines it reads
// and writes.
package main

import (
	"bufio"
	"encoding/hex"
	"errors"
	"fmt"
	"math"
	"math/big"
	"os"
	"sort"
	"strings"

	"github.com/fxamacker/cbor/v2"
)

func value(v any) string {
	switch v := v.(type) {
	case nil: // null, and undefined too
		return "s22"
	case bool:
		if v {
			return "s21"
		}
		return "s20"
	case uint64:
		return fmt.Sprint(v)
	case int64:
		return fmt.Sprint(v)
	case big.Int:
		return v.String()
	case []byte:
		return "h" + hex.EncodeToString(v)
	case cbor.ByteString:
		return "h" + hex.EncodeToString([]byte(v))
	case string:
		return "t" + hex.EncodeToString([]byte(v))
	case float64:
		return fmt.Sprintf("f%016x", math.Float64bits(v))
	case cbor.SimpleValue:
		return fmt.Sprintf("s%d", uint8(v))
	case cbor.Tag:
		return fmt.Sprintf("%d(%s)", v.Number, value(v.Content))
	case []any:
		parts := make([]string, len(v))
		for i, x := range v {
			parts[i] = value(x)
		}
		return "[" + strings.Join(parts, ",") + "]"
	case map[any]any:
		parts := make([]string, 0, len(v))
		for k, x := range v {
			parts = append(parts, value(k)+":"+value(x))
		}
		sort.Strings(parts)
		return "{" + strings.Join(parts, ",") + "}"
	}
	return fmt.Sprintf("<%T>", v) // a tag that the library gives a Go type of its own
}

func main() {
	mode, err := cbor.DecOptions{
		DupMapKey:        cbor.DupMapKeyEnforcedAPF, // the default gives the last one
		MapKeyByteString: cbor.MapKeyByteStringAllowed,
		MaxNestedLevels:  1000,
	}.DecMode()
	if err != nil {
		panic(err)
	}
	in := bufio.NewReader(os.Stdin)
	out := bufio.NewWriter(os.Stdout)
	defer out.Flush()
	for {
		line, err := in.ReadString('\n')
		if err != nil {
			return
		}
		x, err := hex.DecodeString(strings.TrimSuffix(line, "\n"))
		if err != nil {
			panic(err)
		}
		var v any
		var depth *cbor.MaxNestedLevelError
		if err := mode.Unmarshal(x, &v); errors.As(err, &depth) {
			fmt.Fprintln(out, "limit")
		} else if err != nil {
			fmt.Fprintln(out, "reject")
		} else {
			fmt.Fprintln(out, value(v))
		}
	}
}

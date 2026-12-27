// The RapidJSON driver (see contract.h). The SAX reader reports numbers as text, checks UTF-8 and
// keeps its own stack; every relaxation is off.
#include "contract.h"

#include <string>
#include <vector>

#include "rapidjson/memorystream.h"
#include "rapidjson/reader.h"

using namespace rapidjson;

struct Out {
  std::string s;
  std::vector<bool> arrays;  // the open arrays and objects

  bool done(const char *t) {
    s += t;
    return end();
  }
  // After a value: its comma, unless it is the whole text.
  bool end() {
    if (!arrays.empty()) s += ',';
    return true;
  }
  void str(const char *p, SizeType n) {
    char *buf = nullptr;
    size_t len = 0;
    FILE *f = open_memstream(&buf, &len);
    if (!f) abort();
    put_string(f, p, n);
    fclose(f);
    s.append(buf, len);
    free(buf);
  }
  bool Null() { return done("null"); }
  bool Bool(bool b) { return done(b ? "true" : "false"); }
  bool Int(int) { abort(); }
  bool Uint(unsigned) { abort(); }
  bool Int64(int64_t) { abort(); }
  bool Uint64(uint64_t) { abort(); }
  bool Double(double) { abort(); }
  bool RawNumber(const char *p, SizeType n, bool) {
    s.append(p, n);
    return end();
  }
  bool String(const char *p, SizeType n, bool) {
    str(p, n);
    return end();
  }
  bool Key(const char *p, SizeType n, bool) {
    str(p, n);
    s += ':';
    return true;
  }
  bool StartObject() {
    s += '{';
    arrays.push_back(false);
    return true;
  }
  bool EndObject(SizeType) {
    arrays.pop_back();
    return done("}");
  }
  bool StartArray() {
    s += '[';
    arrays.push_back(true);
    return true;
  }
  bool EndArray(SizeType) {
    arrays.pop_back();
    return done("]");
  }
};

int main() {
  char *buf = nullptr;
  size_t cap = 0;
  long n;
  while ((n = read_text(&buf, &cap)) >= 0) {
    MemoryStream in(buf, static_cast<size_t>(n));
    Reader reader;
    Out out;
    const unsigned flags = kParseNumbersAsStringsFlag | kParseValidateEncodingFlag | kParseIterativeFlag;
    // RapidJSON takes a zero byte for the end of the text, so one it stopped at before the end was
    // not read, and the text is not JSON.
    bool ok = !reader.Parse<flags>(in, out).IsError() && in.Tell() == static_cast<size_t>(n);
    fputs(ok ? out.s.c_str() : "reject", stdout);
    putchar('\n');
  }
  return 0;
}

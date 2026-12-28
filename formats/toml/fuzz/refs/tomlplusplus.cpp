// The driver for toml++. The contract is in formats/toml/fuzz/README.md.
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <iostream>
#include <string>
#include <toml++/toml.hpp>

static void put(std::string &out, const char *format, auto... args) {
  char buf[64];
  out.append(buf, std::snprintf(buf, sizeof buf, format, args...));
}

// UTF-8 as code points: '<61><1F600>'.
static void string(std::string &out, std::string_view s) {
  out += '\'';
  for (size_t i = 0; i < s.size();) {
    unsigned c = (unsigned char)s[i];
    size_t n = c < 0x80 ? 1 : c < 0xE0 ? 2 : c < 0xF0 ? 3 : 4;
    if (n > 1) c &= 0x7F >> n;
    for (size_t k = 1; k < n; k++) c = c << 6 | (i + k < s.size() ? s[i + k] & 0x3F : 0);
    put(out, "<%X>", c);
    i += n;
  }
  out += '\'';
}

static void date(std::string &out, const toml::date &d) {
  put(out, "D%04d-%02d-%02d", (int)d.year, (int)d.month, (int)d.day);
}

static void time(std::string &out, const toml::time &t) {
  put(out, "T%02d:%02d:%02d", (int)t.hour, (int)t.minute, (int)t.second);
  if (t.nanosecond) {
    put(out, ".%09u", (unsigned)t.nanosecond);
    while (out.back() == '0') out.pop_back();
  }
}

static void show(std::string &out, const toml::node &v) {
  if (auto *t = v.as_table()) {
    out += '{';
    for (auto &&[k, x] : *t) {
      string(out, k.str());
      out += ':';
      show(out, x);
      out += ',';
    }
    out += '}';
  } else if (auto *a = v.as_array()) {
    out += '[';
    for (auto &x : *a) {
      show(out, x);
      out += ',';
    }
    out += ']';
  } else if (auto *s = v.as_string()) {
    string(out, s->get());
  } else if (auto *i = v.as_integer()) {
    put(out, "%lld", (long long)i->get());
  } else if (auto *f = v.as_floating_point()) {
    double x = f->get();
    uint64_t bits;
    std::memcpy(&bits, &x, sizeof bits);
    if (std::isnan(x)) out += "fnan";
    else put(out, "f%016llX", (unsigned long long)bits);
  } else if (auto *b = v.as_boolean()) {
    out += b->get() ? "true" : "false";
  } else if (auto *d = v.as_date()) {
    date(out, d->get());
  } else if (auto *t = v.as_time()) {
    time(out, t->get());
  } else if (auto *dt = v.as_date_time()) {
    date(out, dt->get().date);
    time(out, dt->get().time);
    if (dt->get().offset) put(out, "%+d", (int)dt->get().offset->minutes);
  }
}

int main() {
  std::ios::sync_with_stdio(false);
  std::string line, x, out;
  while (std::getline(std::cin, line)) {
    auto digit = [](char c) { return c <= '9' ? c - '0' : c - 'a' + 10; };
    x.clear();
    out.clear();
    for (size_t i = 0; i + 1 < line.size(); i += 2)
      x += (char)(digit(line[i]) * 16 + digit(line[i + 1]));
    try {
      show(out, toml::parse(std::string_view{x}));
    } catch (const toml::parse_error &) {
      out = "reject";
    }
    out += '\n';
    std::cout << out;
  }
}

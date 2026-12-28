/* What the C drivers share: the contract of formats/yaml/fuzz/README.md. One text per line in, in hex;
 * one line out: `reject`, or the events. */
#ifndef PRUVO_YAML_CONTRACT_H
#define PRUVO_YAML_CONTRACT_H

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* The line being written. It is kept until the text is read to its end, since that may still fail. */
static char *line;
static size_t line_len, line_cap;

static void put(const char *s) {
  size_t n = strlen(s);
  if (line_len + n + 1 > line_cap) {
    line_cap = 2 * (line_len + n + 1);
    line = (char *)realloc(line, line_cap);
    if (!line) abort();
  }
  memcpy(line + line_len, s, n + 1);
  line_len += n;
}

static int hex_digit(int c) {
  return c <= '9' ? c - '0' : c - 'a' + 10;
}

/* Reads a line of hex into *buf. Returns the number of bytes, or -1 at the end of the input. A zero
 * byte that is not part of the text follows it. */
static long read_text(char **buf, size_t *cap) {
  size_t n = 0;
  int c;
  while ((c = getchar()) != EOF) {
    if (n + 2 > *cap) {
      *cap = *cap ? 2 * *cap : 4096;
      *buf = (char *)realloc(*buf, *cap);
      if (!*buf) abort();
    }
    if (c == '\n') {
      (*buf)[n] = 0;
      line_len = 0;
      return (long)n;
    }
    int d = getchar();
    if (d == EOF) abort();
    (*buf)[n++] = (char)(hex_digit(c) * 16 + hex_digit(d));
  }
  return -1;
}

/* A mark, then UTF-8 as code points: `&'<61><1F600>'`. */
static void put_string(const char *mark, const char *s, size_t len) {
  const unsigned char *p = (const unsigned char *)s;
  char cp[16];
  put(mark);
  put("'");
  for (size_t i = 0; i < len;) {
    unsigned c = p[i];
    int n = c < 0x80 ? 1 : c < 0xE0 ? 2 : c < 0xF0 ? 3 : 4;
    if (n > 1) c &= 0x7F >> n;
    for (int k = 1; k < n; k++) c = c << 6 | (i + k < len ? p[i + k] & 0x3F : 0);
    snprintf(cp, sizeof cp, "<%X>", c);
    put(cp);
    i += n;
  }
  put("'");
}

static void write_line(int ok) {
  puts(!ok ? "reject" : line_len ? line : "");
}

#endif

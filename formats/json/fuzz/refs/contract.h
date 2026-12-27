/* What every driver shares: the contract of formats/json/fuzz/README.md. One text per line in, in
 * hex; one line out: `reject`, or the value. */
#ifndef PRUVO_JSON_CONTRACT_H
#define PRUVO_JSON_CONTRACT_H

#include <stdio.h>
#include <stdlib.h>

static int hex_digit(int c) {
  return c <= '9' ? c - '0' : c - 'a' + 10;
}

/* Reads a line of hex into *buf. Returns the number of bytes, or -1 at the end of the input. The
 * text is followed by zero bytes that are not part of it. */
static long read_text(char **buf, size_t *cap) {
  size_t n = 0;
  int c;
  while ((c = getchar()) != EOF) {
    if (n + 16 > *cap) {
      *cap = *cap ? 2 * *cap : 4096;
      *buf = (char *)realloc(*buf, *cap);
      if (!*buf) abort();
    }
    if (c == '\n') {
      for (int i = 0; i < 8; i++) (*buf)[n + i] = 0;
      return (long)n;
    }
    int d = getchar();
    if (d == EOF) abort();
    (*buf)[n++] = (char)(hex_digit(c) * 16 + hex_digit(d));
  }
  return -1;
}

/* Writes UTF-8 as code points: '<61><1F600>'. */
static void put_string(FILE *out, const char *s, size_t len) {
  const unsigned char *p = (const unsigned char *)s;
  fputc('\'', out);
  for (size_t i = 0; i < len;) {
    unsigned c = p[i];
    int n = c < 0x80 ? 1 : c < 0xE0 ? 2 : c < 0xF0 ? 3 : 4;
    if (n > 1) c &= 0x7F >> n;
    for (int k = 1; k < n; k++) c = c << 6 | (i + k < len ? p[i + k] & 0x3F : 0);
    fprintf(out, "<%X>", c);
    i += n;
  }
  fputc('\'', out);
}

#endif

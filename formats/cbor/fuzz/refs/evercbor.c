/* Driver of EverCBOR's two C libraries for formats/cbor/fuzz/run.py. See the README.md there for the lines
 * it reads and writes. Built twice: with -DDET it is CBORDet, which takes the deterministic form only,
 * and without, CBORNondet, which takes any definite-length encoding. Neither knows floating-point numbers. */
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef DET
#include <everparse/CBORDet.h>
#else
#include <everparse/CBORNondet.h>
#endif

/* A string that grows. */
typedef struct {
  char *at;
  size_t len, cap;
} text;

static void put(text *t, const char *s, size_t n) {
  if (t->len + n + 1 > t->cap) {
    t->cap = 2 * (t->len + n + 1);
    t->at = realloc(t->at, t->cap);
    if (t->at == NULL)
      abort();
  }
  memcpy(t->at + t->len, s, n);
  t->len += n;
  t->at[t->len] = 0;
}

static void puts_(text *t, const char *s) { put(t, s, strlen(s)); }

static void put_u64(text *t, const char *before, uint64_t n) {
  char s[32];
  snprintf(s, sizeof s, "%s%" PRIu64, before, n);
  puts_(t, s);
}

static void put_hex(text *t, const uint8_t *p, uint64_t n) {
  for (uint64_t i = 0; i < n; i++) {
    char s[3];
    snprintf(s, sizeof s, "%02x", p[i]);
    put(t, s, 2);
  }
}

static int by_text(const void *a, const void *b) {
  return strcmp(((const text *)a)->at, ((const text *)b)->at);
}

static void must(bool ok) {
  if (!ok)
    abort();
}

/* The few calls in which the two libraries differ. */
static uint8_t major(cbor_raw x);
static uint64_t number(cbor_raw x);
static uint8_t simple(cbor_raw x);
static uint64_t string(cbor_raw x, uint8_t **p);
static uint64_t tagged(cbor_raw x, cbor_raw *content);

#ifdef DET
typedef cbor_det_array_iterator_t items;
typedef cbor_det_map_iterator_t pairs;
static uint8_t major(cbor_raw x) { return cbor_det_major_type(x); }
static uint64_t number(cbor_raw x) { return cbor_det_read_uint64(x); }
static uint8_t simple(cbor_raw x) { return cbor_det_read_simple_value(x); }
static uint64_t string(cbor_raw x, uint8_t **p) {
  *p = cbor_det_get_string(x);
  return cbor_det_get_string_length(x);
}
static uint64_t tagged(cbor_raw x, cbor_raw *content) {
  *content = cbor_det_get_tagged_payload(x);
  return cbor_det_get_tagged_tag(x);
}
static items start_items(cbor_raw x) { return cbor_det_array_iterator_start(x); }
static bool no_items(items i) { return cbor_det_array_iterator_is_empty(i); }
static cbor_raw next_item(items *i) { return cbor_det_array_iterator_next(i); }
static uint64_t count(cbor_raw x) { return cbor_det_get_map_length(x); }
static pairs start_pairs(cbor_raw x) { return cbor_det_map_iterator_start(x); }
static bool no_pairs(pairs i) { return cbor_det_map_iterator_is_empty(i); }
static void next_pair(pairs *i, cbor_raw *k, cbor_raw *v) {
  cbor_map_entry e = cbor_det_map_iterator_next(i);
  *k = cbor_det_map_entry_key(e);
  *v = cbor_det_map_entry_value(e);
}
static bool parse(uint8_t *x, size_t n, cbor_raw *v) {
  size_t used = cbor_det_validate(x, n);
  if (used == 0 || used != n)
    return false;
  *v = cbor_det_parse(x, used);
  return true;
}
#else
typedef cbor_nondet_array_iterator_t items;
typedef cbor_nondet_map_iterator_t pairs;
static uint8_t major(cbor_raw x) { return cbor_nondet_major_type(x); }
static uint64_t number(cbor_raw x) {
  uint64_t n;
  must(cbor_nondet_read_uint64(x, &n));
  return n;
}
static uint8_t simple(cbor_raw x) {
  uint8_t n;
  must(cbor_nondet_read_simple_value(x, &n));
  return n;
}
static uint64_t string(cbor_raw x, uint8_t **p) {
  uint64_t n;
  must(cbor_nondet_get_string(x, p, &n));
  return n;
}
static uint64_t tagged(cbor_raw x, cbor_raw *content) {
  uint64_t n;
  must(cbor_nondet_get_tagged(x, content, &n));
  return n;
}
static items start_items(cbor_raw x) {
  items i;
  must(cbor_nondet_array_iterator_start(x, &i));
  return i;
}
static bool no_items(items i) { return cbor_nondet_array_iterator_is_empty(i); }
static cbor_raw next_item(items *i) {
  cbor_raw x;
  must(cbor_nondet_array_iterator_next(i, &x));
  return x;
}
static uint64_t count(cbor_raw x) {
  uint64_t n;
  must(cbor_nondet_get_map_length(x, &n));
  return n;
}
static pairs start_pairs(cbor_raw x) {
  pairs i;
  must(cbor_nondet_map_iterator_start(x, &i));
  return i;
}
static bool no_pairs(pairs i) { return cbor_nondet_map_iterator_is_empty(i); }
static void next_pair(pairs *i, cbor_raw *k, cbor_raw *v) { must(cbor_nondet_map_iterator_next(i, k, v)); }
static bool parse(uint8_t *x, size_t n, cbor_raw *v) {
  /* No bound on how deep maps nest within keys. */
  return cbor_nondet_parse(false, 0, &x, &n, v) && n == 0;
}
#endif

static void value(text *t, cbor_raw x) {
  uint8_t *p;
  cbor_raw y;
  switch (major(x)) {
  case CBOR_MAJOR_TYPE_UINT64:
    put_u64(t, "", number(x));
    break;
  case CBOR_MAJOR_TYPE_NEG_INT64: { /* -1 - n */
    uint64_t n = number(x);
    if (n == UINT64_MAX)
      puts_(t, "-18446744073709551616");
    else
      put_u64(t, "-", n + 1);
    break;
  }
  case CBOR_MAJOR_TYPE_BYTE_STRING:
  case CBOR_MAJOR_TYPE_TEXT_STRING: {
    puts_(t, major(x) == CBOR_MAJOR_TYPE_BYTE_STRING ? "h" : "t");
    uint64_t n = string(x, &p);
    put_hex(t, p, n);
    break;
  }
  case CBOR_MAJOR_TYPE_ARRAY: {
    items i = start_items(x);
    puts_(t, "[");
    for (bool first = true; !no_items(i); first = false) {
      if (!first)
        puts_(t, ",");
      value(t, next_item(&i));
    }
    puts_(t, "]");
    break;
  }
  case CBOR_MAJOR_TYPE_MAP: {
    uint64_t n = count(x), m = 0;
    text *all = calloc(n + 1, sizeof *all);
    if (all == NULL)
      abort();
    for (pairs i = start_pairs(x); !no_pairs(i); m++) {
      cbor_raw k, v;
      must(m < n);
      next_pair(&i, &k, &v);
      value(&all[m], k);
      puts_(&all[m], ":");
      value(&all[m], v);
    }
    must(m == n);
    qsort(all, n, sizeof *all, by_text);
    puts_(t, "{");
    for (uint64_t i = 0; i < n; i++) {
      if (i > 0)
        puts_(t, ",");
      put(t, all[i].at, all[i].len);
      free(all[i].at);
    }
    puts_(t, "}");
    free(all);
    break;
  }
  case CBOR_MAJOR_TYPE_TAGGED:
    put_u64(t, "", tagged(x, &y));
    puts_(t, "(");
    value(t, y);
    puts_(t, ")");
    break;
  default:
    put_u64(t, "s", simple(x));
  }
}

int main(void) {
  char *line = NULL;
  size_t cap = 0;
  ssize_t len;
  while ((len = getline(&line, &cap, stdin)) >= 0) {
    size_t n = (size_t)len / 2;
    /* A buffer of its own size, so that a sanitizer sees any read past it. */
    uint8_t *x = malloc(n == 0 ? 1 : n);
    if (x == NULL)
      abort();
    for (size_t i = 0; i < n; i++) {
      unsigned b;
      must(sscanf(line + 2 * i, "%2x", &b) == 1);
      x[i] = (uint8_t)b;
    }
    cbor_raw v;
    if (parse(x, n, &v)) {
      text t = {0};
      value(&t, v);
      puts(t.at);
      free(t.at);
    } else {
      puts("reject");
    }
    free(x);
  }
  free(line);
  return 0;
}

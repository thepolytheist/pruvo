/* The driver for libfyaml. The contract is in formats/yaml/fuzz/README.md. */
#include <libfyaml.h>

#include "contract.h"

static void token(const char *mark, struct fy_token *t) {
  size_t n = 0;
  const char *s = t ? fy_token_get_text(t, &n) : NULL;
  put_string(mark, s ? s : "", s ? n : 0);
}

static void props(struct fy_token *anchor, struct fy_token *tag) {
  if (anchor) token("&", anchor);
  if (tag) token("!", tag);
}

int main(void) {
  char *text = NULL;
  size_t cap = 0;
  long n;
  FILE *null = fopen("/dev/null", "w");
  while ((n = read_text(&text, &cap)) >= 0) {
    struct fy_diag_cfg diag_cfg;
    fy_diag_cfg_default(&diag_cfg);
    diag_cfg.fp = null;
    struct fy_diag *diag = fy_diag_create(&diag_cfg);
    struct fy_parse_cfg cfg = {.flags = FYPCF_DEFAULT_PARSE | FYPCF_QUIET, .diag = diag};
    struct fy_parser *p = fy_parser_create(&cfg);
    if (!p || fy_parser_set_string(p, text, (size_t)n)) abort();
    struct fy_event *e;
    int end = 0;
    while ((e = fy_parser_parse(p))) {
      switch (e->type) {
        case FYET_STREAM_END: end = 1; break;
        case FYET_DOCUMENT_START: put(" +D"); break;
        case FYET_DOCUMENT_END: put(" -D"); break;
        case FYET_SEQUENCE_START:
          put(" +S");
          props(e->sequence_start.anchor, e->sequence_start.tag);
          break;
        case FYET_SEQUENCE_END: put(" -S"); break;
        case FYET_MAPPING_START:
          put(" +M");
          props(e->mapping_start.anchor, e->mapping_start.tag);
          break;
        case FYET_MAPPING_END: put(" -M"); break;
        case FYET_ALIAS: token(" *", e->alias.anchor); break;
        case FYET_SCALAR: {
          struct fy_token *v = e->scalar.value;
          int plain = !v || fy_scalar_token_get_style(v) == FYSS_PLAIN;
          put(plain ? " :" : " \"");
          props(e->scalar.anchor, e->scalar.tag);
          token("=", v);
          break;
        }
        default: break;
      }
      fy_parser_event_free(p, e);
    }
    write_line(end && !fy_parser_get_stream_error(p));
    fy_parser_destroy(p);
    fy_diag_destroy(diag);
  }
  return 0;
}

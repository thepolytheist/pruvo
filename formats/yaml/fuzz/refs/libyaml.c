/* The driver for libyaml. The contract is in formats/yaml/fuzz/README.md. */
#include <yaml.h>

#include "contract.h"

static void props(const yaml_char_t *anchor, const yaml_char_t *tag) {
  if (anchor) put_string("&", (const char *)anchor, strlen((const char *)anchor));
  if (tag) put_string("!", (const char *)tag, strlen((const char *)tag));
}

int main(void) {
  char *text = NULL;
  size_t cap = 0;
  long n;
  while ((n = read_text(&text, &cap)) >= 0) {
    yaml_parser_t p;
    yaml_event_t e;
    if (!yaml_parser_initialize(&p)) abort();
    yaml_parser_set_input_string(&p, (const unsigned char *)text, (size_t)n);
    int ok = 1, end = 0;
    while (!end && (ok = yaml_parser_parse(&p, &e))) {
      switch (e.type) {
        case YAML_STREAM_END_EVENT: end = 1; break;
        case YAML_DOCUMENT_START_EVENT: put(" +D"); break;
        case YAML_DOCUMENT_END_EVENT: put(" -D"); break;
        case YAML_SEQUENCE_START_EVENT:
          put(" +S");
          props(e.data.sequence_start.anchor, e.data.sequence_start.tag);
          break;
        case YAML_SEQUENCE_END_EVENT: put(" -S"); break;
        case YAML_MAPPING_START_EVENT:
          put(" +M");
          props(e.data.mapping_start.anchor, e.data.mapping_start.tag);
          break;
        case YAML_MAPPING_END_EVENT: put(" -M"); break;
        case YAML_ALIAS_EVENT:
          put_string(" *", (const char *)e.data.alias.anchor, strlen((const char *)e.data.alias.anchor));
          break;
        case YAML_SCALAR_EVENT:
          put(e.data.scalar.style == YAML_PLAIN_SCALAR_STYLE ? " :" : " \"");
          props(e.data.scalar.anchor, e.data.scalar.tag);
          put_string("=", (const char *)e.data.scalar.value, e.data.scalar.length);
          break;
        default: break;
      }
      yaml_event_delete(&e);
    }
    write_line(ok);
    yaml_parser_delete(&p);
  }
  return 0;
}

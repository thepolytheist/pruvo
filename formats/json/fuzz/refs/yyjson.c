/* The yyjson driver (see contract.h). Numbers are read as raw text; every other option is off. */
#include "contract.h"
#include "yyjson.h"

static void put(yyjson_val *v) {
  switch (yyjson_get_type(v)) {
    case YYJSON_TYPE_NULL: fputs("null", stdout); break;
    case YYJSON_TYPE_BOOL: fputs(yyjson_get_bool(v) ? "true" : "false", stdout); break;
    case YYJSON_TYPE_RAW: fwrite(yyjson_get_raw(v), 1, yyjson_get_len(v), stdout); break;
    case YYJSON_TYPE_STR: put_string(stdout, yyjson_get_str(v), yyjson_get_len(v)); break;
    case YYJSON_TYPE_ARR: {
      yyjson_arr_iter it = yyjson_arr_iter_with(v);
      yyjson_val *x;
      putchar('[');
      while ((x = yyjson_arr_iter_next(&it))) {
        put(x);
        putchar(',');
      }
      putchar(']');
      break;
    }
    case YYJSON_TYPE_OBJ: {
      yyjson_obj_iter it = yyjson_obj_iter_with(v);
      yyjson_val *k;
      putchar('{');
      while ((k = yyjson_obj_iter_next(&it))) {
        put(k);
        putchar(':');
        put(yyjson_obj_iter_get_val(k));
        putchar(',');
      }
      putchar('}');
      break;
    }
    default: abort();
  }
}

int main(void) {
  char *buf = NULL;
  size_t cap = 0;
  long n;
  while ((n = read_text(&buf, &cap)) >= 0) {
    yyjson_doc *doc = yyjson_read(buf, (size_t)n, YYJSON_READ_NUMBER_AS_RAW);
    if (doc) {
      put(yyjson_doc_get_root(doc));
    } else {
      fputs("reject", stdout);
    }
    yyjson_doc_free(doc);
    putchar('\n');
  }
  return 0;
}

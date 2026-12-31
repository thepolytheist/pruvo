/* lexbor as a reference tokenizer and parser (see ../README.md for the format of a line). */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include <lexbor/dom/dom.h>
#include <lexbor/html/interfaces/document.h>
#include <lexbor/html/interfaces/template_element.h>
#include <lexbor/html/parser.h>
#include <lexbor/html/tokenizer.h>
#include <lexbor/html/tokenizer/state.h>
#include <lexbor/html/tokenizer/state_rawtext.h>
#include <lexbor/html/tokenizer/state_rcdata.h>
#include <lexbor/html/tokenizer/state_script.h>
#include <lexbor/ns/ns.h>
#include <lexbor/tag/tag.h>

/* The characters of the text tokens since the last other token. */
static unsigned char *text;
static size_t text_len, text_cap;

static void check(int ok, const char *what)
{
    if (!ok) {
        fprintf(stderr, "lexbor: %s failed\n", what);
        exit(2);
    }
}

static void hex(const lxb_char_t *s, size_t n)
{
    static const char digits[] = "0123456789abcdef";
    for (size_t i = 0; i < n; i++) {
        putchar(digits[s[i] >> 4]);
        putchar(digits[s[i] & 15]);
    }
}

static void flush(void)
{
    if (text_len > 0) {
        printf("t:");
        hex(text, text_len);
        putchar(',');
        text_len = 0;
    }
}

static void attr_name(lxb_html_token_attr_t *a)
{
    size_t n = 0;
    const lxb_char_t *s = lxb_html_token_attr_name(a, &n);
    hex(s, n);
}

/* The tokenizer keeps a DOCTYPE's parts as attributes: the name, then `public` or `system` with the first
 * identifier as its value, then one without a name for the second. */
static void doctype(const lxb_html_token_t *t)
{
    lxb_html_token_attr_t *a = t->attr_first, *public = NULL, *system = NULL;
    printf("d:");
    if (a == NULL) {
        putchar('-');
    }
    else {
        attr_name(a);
        a = a->next;
    }
    if (a != NULL) {
        if (a->name != NULL && a->name->attr_id == LXB_DOM_ATTR_PUBLIC) {
            public = a;
            system = a->next;
        }
        else {
            system = a;
        }
    }
    for (int i = 0; i < 2; i++) {
        a = i == 0 ? public : system;
        putchar(':');
        if (a == NULL || a->value_begin == NULL) {
            putchar('-');
        }
        else {
            hex(a->value, a->value_size);
        }
    }
    printf(":%d,", (t->type & LXB_HTML_TOKEN_TYPE_FORCE_QUIRKS) != 0);
}

static lxb_html_token_t *done(lxb_html_tokenizer_t *tkz, lxb_html_token_t *t, void *ctx)
{
    size_t n = t->text_start == NULL ? 0 : (size_t) (t->text_end - t->text_start);
    (void) ctx;
    if (t->tag_id == LXB_TAG__TEXT) {
        if (text_len + n > text_cap) {
            text_cap = 2 * (text_len + n);
            text = realloc(text, text_cap);
            check(text != NULL, "realloc");
        }
        if (n > 0) {
            memcpy(text + text_len, t->text_start, n);
        }
        text_len += n;
        return t;
    }
    flush();
    if (t->tag_id == LXB_TAG__END_OF_FILE) {
        putchar('.');
    }
    else if (t->tag_id == LXB_TAG__EM_COMMENT) {
        printf("c:");
        hex(t->text_start, n);
        putchar(',');
    }
    else if (t->tag_id == LXB_TAG__PROCESSINGINSTRUCTION) {
        printf("p:");
        hex(t->text_start, t->null_count);
        putchar(':');
        hex(t->text_start + t->null_count, n - t->null_count);
        putchar(',');
    }
    else if (t->tag_id == LXB_TAG__EM_DOCTYPE) {
        doctype(t);
    }
    else {
        size_t len = 0;
        const lxb_char_t *name = lxb_tag_name_by_id(t->tag_id, &len);
        if (t->type & LXB_HTML_TOKEN_TYPE_CLOSE) {
            printf("e:");
            hex(name, len);
        }
        else {
            printf("s:");
            hex(name, len);
            printf(":%d:", (t->type & LXB_HTML_TOKEN_TYPE_CLOSE_SELF) != 0);
            for (lxb_html_token_attr_t *a = t->attr_first; a != NULL; a = a->next) {
                attr_name(a);
                putchar('=');
                hex(a->value, a->value_begin == NULL ? 0 : a->value_size);
                putchar(';');
            }
        }
        putchar(',');
    }
    return t;
}

static lxb_html_tokenizer_state_f state(const char *content)
{
    if (!strcmp(content, "rcdata")) return lxb_html_tokenizer_state_rcdata_before;
    if (!strcmp(content, "rawtext")) return lxb_html_tokenizer_state_rawtext_before;
    if (!strcmp(content, "script")) return lxb_html_tokenizer_state_script_data_before;
    if (!strcmp(content, "plaintext")) return lxb_html_tokenizer_state_plaintext_before;
    if (!strcmp(content, "cdata")) return lxb_html_tokenizer_state_cdata_section_before;
    return lxb_html_tokenizer_state_data_before;
}

static void words(const char *s)
{
    hex((const lxb_char_t *) s, strlen(s));
}

static void string(const lexbor_str_t *s)
{
    if (s->data != NULL) {
        hex(s->data, s->length);
    }
}

/* An attribute's name as the Web Platform Tests write it: its namespace, a space and its local name. */
static char *name_of(lxb_dom_attr_t *a)
{
    const char *ns = a->node.ns == LXB_NS_XLINK ? "xlink " : a->node.ns == LXB_NS_XML ? "xml "
                     : a->node.ns == LXB_NS_XMLNS ? "xmlns " : "";
    size_t n = 0, k = strlen(ns);
    const lxb_char_t *local = lxb_dom_attr_qualified_name(a, &n), *colon = memchr(local, ':', n);
    if (k > 0 && colon != NULL) {
        n -= (size_t) (colon + 1 - local);
        local = colon + 1;
    }
    char *name = malloc(k + n + 1);
    check(name != NULL, "malloc");
    memcpy(name, ns, k);
    memcpy(name + k, local, n);
    name[k + n] = 0;
    return name;
}

struct attribute {
    char *name;
    const lexbor_str_t *value;
};

static int by_name(const void *a, const void *b)
{
    return strcmp(((const struct attribute *) a)->name, ((const struct attribute *) b)->name);
}

static void start_line(size_t depth)
{
    words("| ");
    while (depth-- > 0) {
        words("  ");
    }
}

/* The children of `n` as the Web Platform Tests write them. */
static void dump(lxb_dom_node_t *n, size_t depth)
{
    for (lxb_dom_node_t *c = n->first_child; c != NULL; c = c->next) {
        size_t len = 0;
        start_line(depth);
        if (c->type == LXB_DOM_NODE_TYPE_TEXT) {
            words("\"");
            string(&lxb_dom_interface_character_data(c)->data);
            words("\"\n");
        }
        else if (c->type == LXB_DOM_NODE_TYPE_COMMENT) {
            words("<!-- ");
            string(&lxb_dom_interface_character_data(c)->data);
            words(" -->\n");
        }
        else if (c->type == LXB_DOM_NODE_TYPE_PROCESSING_INSTRUCTION) {
            words("<?");
            string(&lxb_dom_interface_processing_instruction(c)->target);
            words(" ");
            string(&lxb_dom_interface_character_data(c)->data);
            words("?>\n");
        }
        else if (c->type == LXB_DOM_NODE_TYPE_DOCUMENT_TYPE) {
            lxb_dom_document_type_t *t = lxb_dom_interface_document_type(c);
            const lxb_char_t *name = lxb_dom_document_type_name(t, &len);
            words("<!DOCTYPE ");
            hex(name, len);
            if (t->public_id.length + t->system_id.length > 0) {
                words(" \"");
                string(&t->public_id);
                words("\" \"");
                string(&t->system_id);
                words("\"");
            }
            words(">\n");
        }
        else {
            lxb_dom_element_t *e = lxb_dom_interface_element(c);
            const lxb_char_t *name = lxb_dom_element_qualified_name(e, &len);
            size_t count = 0, i = 0;
            check(c->type == LXB_DOM_NODE_TYPE_ELEMENT, "a node of a known type");
            words(c->ns == LXB_NS_SVG ? "<svg " : c->ns == LXB_NS_MATH ? "<math " : "<");
            hex(name, len);
            words(">\n");
            for (lxb_dom_attr_t *a = e->first_attr; a != NULL; a = a->next) {
                count++;
            }
            struct attribute *all = malloc((count + 1) * sizeof *all);
            check(all != NULL, "malloc");
            for (lxb_dom_attr_t *a = e->first_attr; a != NULL; a = a->next) {
                all[i].name = name_of(a);
                all[i++].value = a->value;
            }
            qsort(all, count, sizeof *all, by_name);
            for (i = 0; i < count; i++) {
                start_line(depth + 1);
                words(all[i].name);
                words("=\"");
                if (all[i].value != NULL) {
                    string(all[i].value);
                }
                words("\"\n");
                free(all[i].name);
            }
            free(all);
            if (c->local_name == LXB_TAG_TEMPLATE && c->ns == LXB_NS_HTML) {
                start_line(depth + 1);
                words("content\n");
                dump(lxb_dom_interface_node(lxb_html_interface_template(c)->content), depth + 2);
            }
        }
        dump(c, depth + 1);
    }
}

/* The tree of a document, or of the fragment that `context` gives, and the document's mode. `names` is a
 * document that makes the context, since lexbor asks for the number that it gave to the element's name. */
static void tree(lxb_dom_document_t *names, char *context, int scripting, const lxb_char_t *input, size_t n)
{
    lxb_html_parser_t *parser = lxb_html_parser_create();
    lxb_dom_node_t *root;
    lxb_dom_document_t *document;

    check(lxb_html_parser_init(parser) == LXB_STATUS_OK, "parser_init");
    lxb_html_parser_scripting_set(parser, scripting);
    if (!strcmp(context, "-")) {
        root = lxb_dom_interface_node(lxb_html_parse(parser, input, n));
        check(root != NULL, "parse");
        document = lxb_dom_interface_document(root);
    }
    else {
        char *name = strchr(context, ':');
        *name++ = 0;
        lxb_ns_id_t ns = !strcmp(context, "svg") ? LXB_NS_SVG : !strcmp(context, "math") ? LXB_NS_MATH : LXB_NS_HTML;
        lxb_dom_element_t *e =
            lxb_dom_document_create_element(names, (const lxb_char_t *) name, strlen(name), NULL);
        check(e != NULL, "create_element");
        root = lxb_html_parse_fragment_by_tag_id(parser, NULL, lxb_dom_interface_node(e)->local_name, ns, input, n);
        check(root != NULL, "parse_fragment");
        document = root->owner_document;
    }
    dump(root, 0);
    printf(" %s\n", document->compat_mode == LXB_DOM_DOCUMENT_CMODE_QUIRKS ? "quirks"
           : document->compat_mode == LXB_DOM_DOCUMENT_CMODE_LIMITED_QUIRKS ? "limited" : "no");
    lxb_html_document_destroy(lxb_html_interface_document(document));
    lxb_html_parser_destroy(parser);
}

int main(void)
{
    char *line = NULL;
    size_t cap = 0;
    ssize_t len;

    /* The tokenizer asks its tree one thing: the current element's namespace. This tree is in <svg>. */
    lxb_html_parser_t *svg = lxb_html_parser_create();
    check(lxb_html_parser_init(svg) == LXB_STATUS_OK, "parser_init");
    check(lxb_html_parse_chunk_begin(svg) != NULL, "chunk_begin");
    check(lxb_html_parse_chunk_process(svg, (const lxb_char_t *) "<svg>", 5) == LXB_STATUS_OK, "chunk");

    lxb_html_document_t *names = lxb_html_document_create();
    check(names != NULL, "document_create");

    while ((len = getline(&line, &cap, stdin)) > 0) {
        char *content = strtok(line, " \n"), *last = strtok(NULL, " \n");
        char *foreign = strtok(NULL, " \n"), *data = strtok(NULL, " \n");
        size_t n = data == NULL ? 0 : strlen(data) / 2;
        lxb_char_t *input = malloc(n + 1);
        check(input != NULL, "malloc");
        for (size_t i = 0; i < n; i++) {
            char h[3] = {data[2 * i], data[2 * i + 1], 0};
            input[i] = (lxb_char_t) strtoul(h, NULL, 16);
        }
        if (!strcmp(content, "tree")) {
            tree(lxb_dom_interface_document(names), last, *foreign == '1', input, n);
            free(input);
            continue;
        }
        lxb_html_tokenizer_t *tkz = lxb_html_tokenizer_create();
        check(lxb_html_tokenizer_init(tkz) == LXB_STATUS_OK, "init");
        check(lxb_html_tokenizer_tags_make(tkz, 64) == LXB_STATUS_OK, "tags_make");
        check(lxb_html_tokenizer_attrs_make(tkz, 64) == LXB_STATUS_OK, "attrs_make");
        lxb_html_tokenizer_input_validation_set(tkz, true);
        lxb_html_tokenizer_callback_token_done_set(tkz, done, NULL);
        if (*foreign == '1') {
            lxb_html_tokenizer_tree_set(tkz, svg->tree);
        }
        check(lxb_html_tokenizer_begin(tkz) == LXB_STATUS_OK, "begin");
        lxb_html_tokenizer_state_set(tkz, state(content));
        if (strcmp(last, "-") != 0) {
            lxb_html_tokenizer_tmp_tag_id_set(
                tkz, lxb_tag_id_by_name(tkz->tags, (const lxb_char_t *) last, strlen(last)));
        }
        check(lxb_html_tokenizer_chunk(tkz, input, n) == LXB_STATUS_OK, "chunk");
        check(lxb_html_tokenizer_end(tkz) == LXB_STATUS_OK, "end");
        size_t errors = lexbor_array_obj_length(tkz->parse_errors);
        putchar(' ');
        if (errors == 0) {
            putchar('-');
        }
        for (size_t i = 0; i < errors; i++) {
            const lxb_html_tokenizer_error_t *e = lexbor_array_obj_get(tkz->parse_errors, i);
            size_t k;
            const lxb_char_t *id = lxb_html_tokenizer_error_to_string(e->id, &k);
            printf("%s%.*s", i ? "," : "", (int) k, (const char *) id);
        }
        putchar('\n');
        lxb_html_tokenizer_tree_set(tkz, NULL);
        lxb_html_tokenizer_destroy(tkz);
        free(input);
    }
    lxb_html_document_destroy(names);
    lxb_html_parser_destroy(svg);
    free(line);
    free(text);
    return 0;
}

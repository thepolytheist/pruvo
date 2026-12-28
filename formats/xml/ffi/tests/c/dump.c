/*
 * Dumps what a C caller sees of each document: compiled once against libxml2 and once against
 * libpruvo_xml_ffi (formats/xml/ffi/tests/c_abi.rs), and the outputs compared. Reads file names, one per line,
 * from stdin; parses each with argv[1] as options; prints "== name", then "REJECT" or the tree
 * and, for every element, the accessors' results. DTD nodes, which the shim does not build
 * (decision 0023, item 3), are skipped. libxml2 prints its errors to stderr.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <libxml/parser.h>
#include <libxml/tree.h>
#include <libxml/xmlerror.h>
#include <libxml/xmlmemory.h>

static void str(const char *k, const xmlChar *s) {
    printf(" %s=", k);
    if (!s) { printf("(null)"); return; }
    putchar('[');
    for (const xmlChar *p = s; *p; p++) {
        if (*p < 0x20 || *p == '[' || *p == ']' || *p == '\\') printf("\\x%02x", *p);
        else putchar(*p);
    }
    putchar(']');
}

static void owned(const char *k, xmlChar *s) { str(k, s); if (s) xmlFree(s); }

static void ns(const char *k, const xmlNs *n) {
    printf(" %s=", k);
    if (!n) { printf("-"); return; }
    str("p", n->prefix); str("h", n->href);
}

static void element(xmlDocPtr d, xmlNodePtr e, int depth) {
    printf("%*sE", depth, ""); str("name", e->name); ns("ns", e->ns);
    for (xmlNsPtr x = e->nsDef; x; x = x->next) ns("def", x);
    printf("\n");
    for (xmlAttrPtr a = e->properties; a; a = a->next) {
        printf("%*s@", depth, ""); str("name", a->name); ns("ns", a->ns);
        printf(" parent=%d", a->parent == e);
        owned("get", xmlGetProp(e, a->name));
        owned("getns", xmlGetNsProp(e, a->name, a->ns ? a->ns->href : NULL));
        printf(" has=%d", xmlHasProp(e, a->name) != NULL);
        owned("content", xmlNodeGetContent((xmlNodePtr)a));
        if (a->ns) ns("byhref", xmlSearchNsByHref(d, (xmlNodePtr)a, a->ns->href));
        printf("\n");
    }
    printf("%*s", depth, "");
    owned("content", xmlNodeGetContent(e));
    ns("search", xmlSearchNs(d, e, e->ns ? e->ns->prefix : NULL));
    if (e->ns) ns("byhref", xmlSearchNsByHref(d, e, e->ns->href));
    owned("nope", xmlGetProp(e, (const xmlChar *)"no-such-attribute"));
    printf("\n");
    /* Every declaration of this element and its ancestors, searched for from here: by prefix,
     * and by namespace name, which finds nothing where a nearer element redeclares the prefix. */
    for (xmlNodePtr up = e; up && up->type == XML_ELEMENT_NODE; up = up->parent)
        for (xmlNsPtr x = up->nsDef; x; x = x->next) {
            printf("%*s", depth, "");
            str("scope-p", x->prefix); str("h", x->href);
            ns("search", xmlSearchNs(d, e, x->prefix));
            ns("byhref", xmlSearchNsByHref(d, e, x->href));
            if (e->properties) ns("attr-byhref", xmlSearchNsByHref(d, (xmlNodePtr)e->properties, x->href));
            printf("\n");
        }
}

static void dump(xmlDocPtr d, xmlNodePtr n, int depth) {
    for (; n; n = n->next) {
        if (n->type == XML_DTD_NODE) continue;
        if (n->doc != d) printf("BAD doc pointer\n");
        if (n->type == XML_ELEMENT_NODE) {
            element(d, n, depth);
            dump(d, n->children, depth + 1);
        } else {
            printf("%*sN%d", depth, "", n->type); str("name", n->name); str("content", n->content);
            owned("get", xmlNodeGetContent(n));
            printf("\n");
        }
    }
}

#ifdef DUMP_MODES
/*
 * Built against libxml2 only (formats/xml/ffi/tests/c_abi.rs, decision 0024, item 7): argv[2] reads each
 * document another way, as lxml does, so the preload library's other entry points are compared
 * too. "io": xmlCtxtReadIO over the open file. "push": a push context, the first 4 bytes passed
 * to xmlCtxtResetPush, the rest to xmlParseChunk 7 bytes at a time.
 */
static int io_read(void *f, char *buf, int len) { return (int)fread(buf, 1, (size_t)len, f); }
static int io_close(void *f) { return fclose(f); }

static xmlDocPtr read_doc(const char *name, int options, const char *mode) {
    if (!mode || !strcmp(mode, "file")) return xmlReadFile(name, NULL, options);
    xmlDocPtr d = NULL;
    if (!strcmp(mode, "io")) {
        FILE *f = fopen(name, "rb");
        if (!f) return NULL;
        xmlParserCtxtPtr c = xmlNewParserCtxt();
        d = xmlCtxtReadIO(c, io_read, io_close, f, name, NULL, options);
        xmlFreeParserCtxt(c);
        return d;
    }
    FILE *f = fopen(name, "rb");
    if (!f) return NULL;
    static char data[1 << 22];
    size_t n = fread(data, 1, sizeof data, f);
    fclose(f);
    xmlParserCtxtPtr c = xmlCreatePushParserCtxt(NULL, NULL, NULL, 0, name);
    xmlCtxtUseOptions(c, options);
    size_t first = n < 4 ? n : 4;
    if (xmlCtxtResetPush(c, data, (int)first, name, NULL) == 0) {
        size_t at = first;
        while (at < n) {
            size_t k = n - at < 7 ? n - at : 7;
            xmlParseChunk(c, data + at, (int)k, 0);
            at += k;
        }
        xmlParseChunk(c, NULL, 0, 1);
        d = c->myDoc;
        c->myDoc = NULL;
        if (d && !c->wellFormed) { xmlFreeDoc(d); d = NULL; }
    }
    xmlFreeParserCtxt(c);
    return d;
}
#endif

int main(int argc, char **argv) {
    int options = argc > 1 ? atoi(argv[1]) : 0;
    char name[4096];
    while (fgets(name, sizeof name, stdin)) {
        name[strcspn(name, "\n")] = 0;
        printf("== %s\n", name);
#ifdef DUMP_MODES
        xmlDocPtr d = read_doc(name, options, argc > 2 ? argv[2] : NULL);
#else
        xmlDocPtr d = xmlReadFile(name, NULL, options);
#endif
        if (!d) { printf("REJECT\n"); continue; }
        printf("D"); str("version", d->version); str("encoding", d->encoding);
        printf(" standalone=%d\n", d->standalone);
        owned("content", xmlNodeGetContent((xmlNodePtr)d));
        printf("\n");
        dump(d, d->children, 1);
        xmlFreeDoc(d);
    }
    return 0;
}

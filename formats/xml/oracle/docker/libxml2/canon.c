/* pruvo-canon for libxml2: the differential-fuzzing contract (plan §5.2, step 1).
 *
 * Reads one document per line on stdin, as hexadecimal bytes (two digits per byte, no
 * separators), and writes one line per document:
 *   ok<TAB><the canonical form as hexadecimal UTF-8 bytes>
 *   reject<TAB><libxml2's first error message>
 * The canonical form is decision 0013's: James Clark's first form, without the PIs of the
 * DTD (ledger 0033), names as written, attributes and namespace declarations sorted by name.
 *
 * Configuration (the oracle's usual one, as `xmllint --noent --nonet`): entities substituted
 * (XML_PARSE_NOENT), defaulted attributes added (XML_PARSE_DTDATTR), CDATA merged as text
 * (XML_PARSE_NOCDATA), no network (XML_PARSE_NONET), and no external DTD or entity loaded
 * from anywhere (XML_PARSE_NO_XXE): without it, NOENT and DTDATTR read local files. A diagnostic at level error or
 * fatal rejects; a warning does not (ledgers 0001 and 0002). Not verified; part of the oracle. */
#include <libxml/parser.h>
#include <libxml/tree.h>
#include <libxml/xmlerror.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { char *p; size_t n, cap; } buf;

static void put(buf *b, const char *s, size_t n) {
    if (b->n + n + 1 > b->cap) {
        b->cap = (b->n + n + 1) * 2;
        b->p = realloc(b->p, b->cap);
        if (!b->p) { perror("realloc"); exit(2); }
    }
    memcpy(b->p + b->n, s, n);
    b->n += n;
}
static void puts_(buf *b, const char *s) { put(b, s, strlen(s)); }

/* Decision 0013, point 1: & < > " tab LF CR escaped; everything else as itself. */
static void esc(buf *b, const char *s) {
    for (; *s; s++) {
        switch (*s) {
        case '&': puts_(b, "&amp;"); break;
        case '<': puts_(b, "&lt;"); break;
        case '>': puts_(b, "&gt;"); break;
        case '"': puts_(b, "&quot;"); break;
        case '\t': puts_(b, "&#9;"); break;
        case '\n': puts_(b, "&#10;"); break;
        case '\r': puts_(b, "&#13;"); break;
        default: put(b, s, 1);
        }
    }
}

typedef struct { char *name, *value; } att;

/* UTF-8 byte order is code point order, so strcmp sorts as decision 0013, point 2 says. */
static int by_name(const void *x, const void *y) {
    return strcmp(((const att *)x)->name, ((const att *)y)->name);
}

static char *qname(const xmlNs *ns, const xmlChar *local) {
    const char *l = (const char *)local;
    if (!ns || !ns->prefix) return strdup(l);
    const char *p = (const char *)ns->prefix;
    char *r = malloc(strlen(p) + 1 + strlen(l) + 1);
    sprintf(r, "%s:%s", p, l);
    return r;
}

static void node(buf *b, xmlNodePtr n);

static void element(buf *b, xmlNodePtr e) {
    size_t cnt = 0, i = 0;
    for (xmlAttrPtr a = e->properties; a; a = a->next) cnt++;
    for (xmlNsPtr d = e->nsDef; d; d = d->next) cnt++;
    att *all = malloc((cnt ? cnt : 1) * sizeof(att));
    for (xmlAttrPtr a = e->properties; a; a = a->next, i++) {
        all[i].name = qname(a->ns, a->name);
        xmlChar *v = xmlNodeGetContent((xmlNodePtr)a);
        all[i].value = strdup(v ? (const char *)v : "");
        xmlFree(v);
    }
    for (xmlNsPtr d = e->nsDef; d; d = d->next, i++) {
        if (d->prefix) {
            all[i].name = malloc(strlen((const char *)d->prefix) + 7);
            sprintf(all[i].name, "xmlns:%s", (const char *)d->prefix);
        } else {
            all[i].name = strdup("xmlns");
        }
        all[i].value = strdup(d->href ? (const char *)d->href : "");
    }
    qsort(all, cnt, sizeof(att), by_name);
    char *q = qname(e->ns, e->name);
    puts_(b, "<");
    puts_(b, q);
    for (i = 0; i < cnt; i++) {
        puts_(b, " ");
        puts_(b, all[i].name);
        puts_(b, "=\"");
        esc(b, all[i].value);
        puts_(b, "\"");
        free(all[i].name);
        free(all[i].value);
    }
    free(all);
    puts_(b, ">");
    for (xmlNodePtr c = e->children; c; c = c->next) node(b, c);
    puts_(b, "</");
    puts_(b, q);
    puts_(b, ">");
    free(q);
}

static void node(buf *b, xmlNodePtr n) {
    switch (n->type) {
    case XML_ELEMENT_NODE:
        element(b, n);
        break;
    case XML_TEXT_NODE:
    case XML_CDATA_SECTION_NODE:
        if (n->content) esc(b, (const char *)n->content);
        break;
    case XML_PI_NODE:
        puts_(b, "<?");
        puts_(b, (const char *)n->name);
        puts_(b, " ");
        if (n->content) puts_(b, (const char *)n->content);
        puts_(b, "?>");
        break;
    case XML_ENTITY_REF_NODE:
        /* Not produced with XML_PARSE_NOENT; written as its content if it is. */
        for (xmlNodePtr c = n->children; c; c = c->next) node(b, c);
        break;
    default: /* comments; the DTD and its PIs (ledger 0033) */
        break;
    }
}

static char first_error[512];

static void on_error(void *u, const xmlError *e) {
    (void)u;
    if (e->level >= XML_ERR_ERROR && !first_error[0]) {
        /* Printable ASCII only, so a message is one line of the response whatever it quotes
         * (a CR, U+2028), and truncation cannot cut a UTF-8 sequence. */
        const char *m = e->message ? e->message : "error";
        size_t i = 0;
        for (; m[i] && i + 1 < sizeof first_error; i++) {
            unsigned char c = (unsigned char)m[i];
            first_error[i] = (c >= 0x20 && c < 0x7f) ? (char)c : (c >= 0x80 ? '?' : ' ');
        }
        first_error[i] = 0;
    }
}

static int hexval(int c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static void run(const char *doc, int n) {
    first_error[0] = 0;
    xmlParserCtxtPtr ctxt = xmlNewParserCtxt();
    xmlCtxtSetErrorHandler(ctxt, on_error, NULL);
    xmlDocPtr d = xmlCtxtReadMemory(ctxt, doc, n, NULL, NULL,
                                    XML_PARSE_NOENT | XML_PARSE_DTDATTR | XML_PARSE_NOCDATA |
                                        XML_PARSE_NONET | XML_PARSE_NO_XXE);
    if (!d || first_error[0]) {
        printf("reject\t%s\n", first_error[0] ? first_error : "no document");
    } else {
        buf b = {0};
        for (xmlNodePtr c = d->children; c; c = c->next) node(&b, c);
        fputs("ok\t", stdout);
        for (size_t i = 0; i < b.n; i++) printf("%02x", (unsigned char)b.p[i]);
        putchar('\n');
        free(b.p);
    }
    fflush(stdout);
    if (d) xmlFreeDoc(d);
    xmlFreeParserCtxt(ctxt);
}

int main(void) {
    char *line = NULL;
    size_t cap = 0;
    ssize_t len;
    while ((len = getline(&line, &cap, stdin)) >= 0) {
        while (len > 0 && (line[len - 1] == '\n' || line[len - 1] == '\r')) len--;
        char *doc = malloc((size_t)len / 2 + 1);
        int n = 0;
        for (ssize_t i = 0; i + 1 < len; i += 2) {
            int hi = hexval(line[i]), lo = hexval(line[i + 1]);
            if (hi < 0 || lo < 0) { fprintf(stderr, "bad hex input\n"); return 2; }
            doc[n++] = (char)(hi * 16 + lo);
        }
        run(doc, n);
        free(doc);
    }
    free(line);
    return 0;
}

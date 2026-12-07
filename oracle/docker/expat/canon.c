/* pruvo-canon for expat: the differential-fuzzing contract (plan §5.2, step 1).
 *
 * Reads one document per line on stdin, as hexadecimal bytes (two digits per byte, no
 * separators), and writes one line per document:
 *   ok<TAB><the canonical form as hexadecimal UTF-8 bytes>
 *   reject<TAB><expat's error message>
 * The canonical form is decision 0013's: James Clark's first form, without the PIs of the
 * DTD (ledger 0033), names as written, attributes and namespace declarations sorted by name.
 *
 * Configuration (the oracle's usual one, as `xmlwf -p`): namespace processing on, parameter
 * entities parsed, no external entity loaded (no external entity handler), internal entities
 * expanded, defaulted attributes reported. Not verified; part of the oracle (AGENTS.md). */
#include <expat.h>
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
static void esc(buf *b, const char *s, size_t n) {
    for (size_t i = 0; i < n; i++) {
        switch (s[i]) {
        case '&': puts_(b, "&amp;"); break;
        case '<': puts_(b, "&lt;"); break;
        case '>': puts_(b, "&gt;"); break;
        case '"': puts_(b, "&quot;"); break;
        case '\t': puts_(b, "&#9;"); break;
        case '\n': puts_(b, "&#10;"); break;
        case '\r': puts_(b, "&#13;"); break;
        default: put(b, s + i, 1);
        }
    }
}

typedef struct { char *name, *value; } att;

/* A name from expat's namespace triplets, "uri SEP local [SEP prefix]", as written. */
#define SEP '\x01'
static char *as_written(const char *n) {
    const char *a = strchr(n, SEP);
    if (!a) return strdup(n);
    const char *local = a + 1, *b = strchr(local, SEP);
    if (!b) return strdup(local);
    size_t ll = (size_t)(b - local), pl = strlen(b + 1);
    char *r = malloc(pl + 1 + ll + 1);
    memcpy(r, b + 1, pl);
    r[pl] = ':';
    memcpy(r + pl + 1, local, ll);
    r[pl + 1 + ll] = 0;
    return r;
}

typedef struct {
    buf out;
    int in_dtd;
    att *decls; size_t ndecls, capdecls;   /* namespace declarations of the next start tag */
    char **stack; size_t depth, capstack;  /* names of the open elements */
} state;

/* UTF-8 byte order is code point order, so strcmp sorts as decision 0013, point 2 says. */
static int by_name(const void *x, const void *y) {
    return strcmp(((const att *)x)->name, ((const att *)y)->name);
}

static void ns_start(void *u, const XML_Char *prefix, const XML_Char *uri) {
    state *s = u;
    if (s->ndecls == s->capdecls) {
        s->capdecls = s->capdecls ? 2 * s->capdecls : 8;
        s->decls = realloc(s->decls, s->capdecls * sizeof(att));
    }
    char *name;
    if (prefix) {
        name = malloc(strlen(prefix) + 7);
        strcpy(name, "xmlns:");
        strcat(name, prefix);
    } else {
        name = strdup("xmlns");
    }
    s->decls[s->ndecls].name = name;
    s->decls[s->ndecls].value = strdup(uri ? uri : "");
    s->ndecls++;
}

static void start(void *u, const XML_Char *name, const XML_Char **atts) {
    state *s = u;
    size_t n = 0;
    while (atts[2 * n]) n++;
    size_t total = n + s->ndecls;
    att *all = malloc((total ? total : 1) * sizeof(att));
    for (size_t i = 0; i < n; i++) {
        all[i].name = as_written(atts[2 * i]);
        all[i].value = strdup(atts[2 * i + 1]);
    }
    for (size_t i = 0; i < s->ndecls; i++) all[n + i] = s->decls[i];
    s->ndecls = 0;
    qsort(all, total, sizeof(att), by_name);
    char *q = as_written(name);
    puts_(&s->out, "<");
    puts_(&s->out, q);
    for (size_t i = 0; i < total; i++) {
        puts_(&s->out, " ");
        puts_(&s->out, all[i].name);
        puts_(&s->out, "=\"");
        esc(&s->out, all[i].value, strlen(all[i].value));
        puts_(&s->out, "\"");
        free(all[i].name);
        free(all[i].value);
    }
    free(all);
    puts_(&s->out, ">");
    if (s->depth == s->capstack) {
        s->capstack = s->capstack ? 2 * s->capstack : 16;
        s->stack = realloc(s->stack, s->capstack * sizeof(char *));
    }
    s->stack[s->depth++] = q;
}

static void end(void *u, const XML_Char *name) {
    state *s = u;
    (void)name;
    char *q = s->stack[--s->depth];
    puts_(&s->out, "</");
    puts_(&s->out, q);
    puts_(&s->out, ">");
    free(q);
}

static void text(void *u, const XML_Char *t, int len) {
    esc(&((state *)u)->out, t, (size_t)len);
}

static void pi(void *u, const XML_Char *target, const XML_Char *data) {
    state *s = u;
    if (s->in_dtd) return; /* the model has no PIs of the DTD (ledger 0033) */
    puts_(&s->out, "<?");
    puts_(&s->out, target);
    puts_(&s->out, " ");
    puts_(&s->out, data);
    puts_(&s->out, "?>");
}

static void dtd_start(void *u, const XML_Char *n, const XML_Char *sys, const XML_Char *pub,
                      int internal) {
    (void)n; (void)sys; (void)pub; (void)internal;
    ((state *)u)->in_dtd = 1;
}
static void dtd_end(void *u) { ((state *)u)->in_dtd = 0; }

static int hexval(int c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static void run(const unsigned char *doc, size_t n) {
    state s;
    memset(&s, 0, sizeof s);
    XML_Parser p = XML_ParserCreateNS(NULL, SEP);
    XML_SetReturnNSTriplet(p, 1);
    XML_SetParamEntityParsing(p, XML_PARAM_ENTITY_PARSING_ALWAYS);
    XML_SetUserData(p, &s);
    XML_SetElementHandler(p, start, end);
    XML_SetCharacterDataHandler(p, text);
    XML_SetProcessingInstructionHandler(p, pi);
    XML_SetNamespaceDeclHandler(p, ns_start, NULL);
    XML_SetDoctypeDeclHandler(p, dtd_start, dtd_end);
    if (XML_Parse(p, (const char *)doc, (int)n, 1) == XML_STATUS_ERROR) {
        /* expat's messages are fixed ASCII strings, one line each. */
        printf("reject\t%s\n", XML_ErrorString(XML_GetErrorCode(p)));
    } else {
        fputs("ok\t", stdout);
        for (size_t i = 0; i < s.out.n; i++) printf("%02x", (unsigned char)s.out.p[i]);
        putchar('\n');
    }
    fflush(stdout);
    XML_ParserFree(p);
    while (s.depth) free(s.stack[--s.depth]);
    for (size_t i = 0; i < s.ndecls; i++) { free(s.decls[i].name); free(s.decls[i].value); }
    free(s.stack);
    free(s.decls);
    free(s.out.p);
}

int main(void) {
    char *line = NULL;
    size_t cap = 0;
    ssize_t len;
    while ((len = getline(&line, &cap, stdin)) >= 0) {
        while (len > 0 && (line[len - 1] == '\n' || line[len - 1] == '\r')) len--;
        unsigned char *doc = malloc((size_t)len / 2 + 1);
        size_t n = 0;
        for (ssize_t i = 0; i + 1 < len; i += 2) {
            int hi = hexval(line[i]), lo = hexval(line[i + 1]);
            if (hi < 0 || lo < 0) { fprintf(stderr, "bad hex input\n"); return 2; }
            doc[n++] = (unsigned char)(hi * 16 + lo);
        }
        run(doc, n);
        free(doc);
    }
    free(line);
    return 0;
}

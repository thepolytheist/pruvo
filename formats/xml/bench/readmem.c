/* The benchmark's C side (decision 0026, item 1): parses documents with xmlReadMemory and frees
 * them with xmlFreeDoc, the same calls against the pinned libxml2 and against libpruvo_xml_ffi, which
 * this file is linked with in turn by scripts/bench.sh.
 *
 *   readmem time LABEL FILE...   times one run as parsing every FILE once, in order: two warm-up
 *                                runs, then runs until at least 30 have run and a second has
 *                                passed. Prints "LABEL\tRUN\tNANOSECONDS" per run.
 *   readmem check FILE...        prints each FILE the library does not accept, and nothing else.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <libxml/parser.h>

/* NOERROR and NOWARNING keep libxml2 from writing diagnostics while it is timed; libpruvo_xml_ffi
 * accepts both and writes none. */
#define OPTIONS (XML_PARSE_NOENT | XML_PARSE_NOCDATA | XML_PARSE_NONET | XML_PARSE_NOERROR | XML_PARSE_NOWARNING)
#define MIN_RUNS 30
#define MIN_NS 1000000000LL

struct doc {
    char *bytes;
    int len;
    const char *name;
};

static struct doc load(const char *path) {
    struct doc d = {0, 0, path};
    FILE *f = fopen(path, "rb");
    if (!f) {
        perror(path);
        exit(2);
    }
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    rewind(f);
    d.bytes = malloc(n > 0 ? (size_t)n : 1);
    if (!d.bytes || fread(d.bytes, 1, (size_t)n, f) != (size_t)n) {
        fprintf(stderr, "%s: read failed\n", path);
        exit(2);
    }
    fclose(f);
    d.len = (int)n;
    return d;
}

static long long now_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (long long)t.tv_sec * 1000000000LL + t.tv_nsec;
}

/* Parses every document once; 0 when one is not accepted. */
static int run(struct doc *ds, int n) {
    for (int i = 0; i < n; i++) {
        xmlDocPtr p = xmlReadMemory(ds[i].bytes, ds[i].len, ds[i].name, NULL, OPTIONS);
        if (!p) return 0;
        xmlFreeDoc(p);
    }
    return 1;
}

int main(int argc, char **argv) {
    if (argc >= 3 && strcmp(argv[1], "check") == 0) {
        for (int i = 2; i < argc; i++) {
            struct doc d = load(argv[i]);
            if (!run(&d, 1)) printf("%s\n", argv[i]);
            free(d.bytes);
        }
        return 0;
    }
    if (argc < 4 || strcmp(argv[1], "time") != 0) {
        fprintf(stderr, "usage: readmem time LABEL FILE... | readmem check FILE...\n");
        return 2;
    }
    int n = argc - 3;
    struct doc *ds = calloc((size_t)n, sizeof *ds);
    for (int i = 0; i < n; i++) ds[i] = load(argv[i + 3]);
    for (int w = 0; w < 2; w++) {
        if (!run(ds, n)) {
            fprintf(stderr, "%s: a document was not accepted\n", argv[2]);
            return 1;
        }
    }
    long long total = 0;
    for (int r = 0; r < MIN_RUNS || total < MIN_NS; r++) {
        long long t0 = now_ns();
        int ok = run(ds, n);
        long long t = now_ns() - t0;
        if (!ok) {
            fprintf(stderr, "%s: a document was not accepted in run %d\n", argv[2], r);
            return 1;
        }
        total += t;
        printf("%s\t%d\t%lld\n", argv[2], r, t);
    }
    return 0;
}

/* Decision 0024: a program that sets libxml2's allocator with xmlMemSetup and refers to the
 * xmlFree variable itself, so the variable is copied into the executable. The preload must free
 * and grow libxml2's blocks with the allocator libxml2 uses, not with the variable's original
 * copy in the library. This allocator hands out blocks 16 bytes into what malloc returns, so a
 * block freed or grown by plain free or realloc fails loudly. */
#include <libxml/parser.h>
#include <libxml/tree.h>
#include <libxml/xmlmemory.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define PAD 16
static int frees;

static void *m_malloc(size_t n) {
    char *p = malloc(n + PAD);
    return p == NULL ? NULL : p + PAD;
}
static void m_free(void *p) {
    if (p != NULL) {
        frees++;
        free((char *)p - PAD);
    }
}
static void *m_realloc(void *p, size_t n) {
    char *q = realloc(p == NULL ? NULL : (char *)p - PAD, n + PAD);
    return q == NULL ? NULL : q + PAD;
}
static char *m_strdup(const char *s) {
    size_t n = strlen(s) + 1;
    char *p = m_malloc(n);
    if (p != NULL)
        memcpy(p, s, n);
    return p;
}

int main(void) {
    if (xmlMemSetup(m_free, m_malloc, m_realloc, m_strdup) != 0)
        return 1;
    /* Deep enough to grow the context's node table, with an encoding named over a declaration,
     * so the preload replaces the document's encoding string. */
    char doc[4096] = "<?xml version='1.0' encoding='utf-8'?>";
    for (int i = 0; i < 40; i++)
        strcat(doc, "<a>");
    for (int i = 0; i < 40; i++)
        strcat(doc, "</a>");
    xmlDocPtr d = xmlReadMemory(doc, (int)strlen(doc), NULL, "UTF-8", 0);
    if (d == NULL || d->encoding == NULL || strcmp((const char *)d->encoding, "UTF-8") != 0) {
        printf("parse failed\n");
        return 1;
    }
    xmlChar *s = xmlStrdup(BAD_CAST "x");
    xmlFree(s); /* the reference that copies the variable into this executable */
    xmlFreeDoc(d);
    if (frees == 0) {
        printf("the allocator was not used\n");
        return 1;
    }
    printf("ok\n");
    return 0;
}

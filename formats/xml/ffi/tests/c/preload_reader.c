/* Decision 0024: libxml2's streaming reader (xmlTextReader, xmllint --stream) feeds the push
 * parser and keeps pushing until the context says nothing is left to parse. The preload parses
 * the whole document when the push ends and must leave the context in that state, or the reader
 * never stops. An alarm turns a hang into a failure. */
#include <libxml/xmlreader.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

/* Reads the document through, and prints each node's depth, type and name. */
static int walk(const char *doc, char *out, size_t cap) {
    xmlTextReaderPtr r = xmlReaderForMemory(doc, (int)strlen(doc), NULL, NULL, 0);
    if (r == NULL)
        return -2;
    int ret;
    out[0] = '\0';
    while ((ret = xmlTextReaderRead(r)) == 1) {
        char line[128];
        const xmlChar *n = xmlTextReaderConstName(r);
        snprintf(line, sizeof line, "%d %d %s;", xmlTextReaderDepth(r), xmlTextReaderNodeType(r),
                 n == NULL ? "-" : (const char *)n);
        strncat(out, line, cap - strlen(out) - 1);
    }
    xmlFreeTextReader(r);
    return ret;
}

int main(void) {
    alarm(10);
    char got[1024];
    int ret = walk("<r a='1'><x>t</x><!--c--><y></y></r>", got, sizeof got);
    const char *want = "0 1 r;1 1 x;2 3 #text;1 15 x;1 8 #comment;1 1 y;1 15 y;0 15 r;";
    if (ret != 0 || strcmp(got, want) != 0) {
        printf("well-formed: %d %s\n", ret, got);
        return 1;
    }
    /* A rejected document ends the reading with an error, not a hang. */
    ret = walk("<r>", got, sizeof got);
    if (ret != -1) {
        printf("malformed: %d %s\n", ret, got);
        return 1;
    }
    printf("ok\n");
    return 0;
}

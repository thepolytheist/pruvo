/* Decision 0024: a library linked with libxml2 and loaded with RTLD_LOCAL, as Python loads
 * lxml's extension (formats/xml/ffi/tests/c/preload_local.c loads it). Its parse must go through the preload,
 * and the preload must find libxml2 although libxml2 is not in the global search order. */
#include <libxml/parser.h>
#include <libxml/tree.h>
#include <string.h>

int local_parse(void) {
    const char x[] = "<a x='1'><b>t</b></a>";
    xmlDocPtr d = xmlReadMemory(x, (int)strlen(x), NULL, NULL, 0);
    if (d == NULL)
        return 1;
    xmlNodePtr r = xmlDocGetRootElement(d);
    int bad = r == NULL || strcmp((const char *)r->name, "a") != 0 || r->children == NULL ||
              strcmp((const char *)r->children->name, "b") != 0;
    xmlFreeDoc(d);
    if (bad)
        return 2;
    /* The rejection names the verified parser's rule, so the preload decided it. */
    d = xmlReadMemory("<a>", 3, NULL, NULL, XML_PARSE_NOERROR | XML_PARSE_NOWARNING);
    if (d != NULL) {
        xmlFreeDoc(d);
        return 3;
    }
    const xmlError *e = xmlGetLastError();
    if (e == NULL || e->message == NULL || strncmp(e->message, "pruvo: ", 7) != 0)
        return 4;
    return 0;
}

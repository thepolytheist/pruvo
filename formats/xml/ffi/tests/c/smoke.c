/* A C caller of libpruvo_xml_ffi, compiled against the pinned libxml2 headers (formats/xml/ffi/tests/c_abi.rs). */
#include <stdio.h>
#include <string.h>
#include <libxml/parser.h>
#include <libxml/tree.h>
#include <libxml/xmlerror.h>
#include <libxml/xmlmemory.h>
#include "pruvo_xml.h"

#define CHECK(c) do { if (!(c)) { printf("FAIL line %d: %s\n", __LINE__, #c); return 1; } } while (0)

int main(void) {
    const char *x = "<p:a xmlns:p='urn:p' p:x='1'>t<b/></p:a>";
    xmlDocPtr d = xmlReadMemory(x, (int)strlen(x), "u.xml", NULL, XML_PARSE_NOENT);
    CHECK(d != NULL);
    CHECK(xmlGetLastError() == NULL);
    xmlNodePtr a = xmlDocGetRootElement(d);
    CHECK(a && a->type == XML_ELEMENT_NODE && strcmp((const char *)a->name, "a") == 0);
    CHECK(a->ns == a->nsDef && strcmp((const char *)a->ns->href, "urn:p") == 0);
    CHECK(a->properties && a->properties->ns == a->ns);
    CHECK(strcmp((const char *)a->properties->children->content, "1") == 0);
    CHECK(a->children->type == XML_TEXT_NODE && a->children->next->parent == a);
    CHECK(a->doc == d && strcmp((const char *)d->URL, "u.xml") == 0);
    xmlFreeDoc(d);

    char *s = xmlMemStrdup("abc");
    CHECK(s && strcmp(s, "abc") == 0);
    xmlFree(s);

    CHECK(xmlReadMemory("<a></b>", 7, NULL, NULL, 0) == NULL);
    const xmlError *e = xmlGetLastError();
    CHECK(e && e->domain == XML_FROM_PARSER && e->code == XML_ERR_TAG_NAME_MISMATCH);
    CHECK(e->level == XML_ERR_FATAL && strcmp(e->str1, "WFC-ELEMENT-TYPE-MATCH") == 0);
    CHECK(strcmp(e->message, "pruvo: WFC-ELEMENT-TYPE-MATCH\n") == 0);
    xmlResetLastError();
    CHECK(xmlGetLastError() == NULL);

    CHECK(xmlReadMemory("<a/>", 4, NULL, NULL, XML_PARSE_RECOVER) == NULL);
    CHECK(xmlGetLastError()->code == XML_ERR_ARGUMENT);

    d = xmlParseDoc((const xmlChar *)"<a/>");
    CHECK(d != NULL);
    xmlFreeDoc(d);
    d = pruvoReadMemoryBudget("<a/>", 4, NULL, NULL, 0, 1, 1, 1);
    CHECK(d != NULL);
    xmlFreeDoc(d);
    CHECK(pruvoReadMemoryBudget("<a/>", 4, NULL, NULL, 0, 1, 1, (1u << 24) + 1) == NULL);
    CHECK(xmlGetLastError()->code == XML_ERR_RESOURCE_LIMIT);
    printf("ok\n");
    return 0;
}

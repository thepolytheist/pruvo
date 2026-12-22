/*
 * Decision 0024, item 5: what a rejection and a refusal leave where lxml looks. Built against
 * libxml2 and run with libpruvo_preload preloaded (ffi/tests/c_abi.rs). Prints "ok" or the first
 * check that fails.
 */
#include <stdio.h>
#include <string.h>
#include <libxml/parser.h>
#include <libxml/xmlerror.h>

static int calls;
static int last_code;
static int last_line = -1;
static void on_error(void *data, const xmlError *e) {
    (void)data;
    calls++;
    last_code = e->code;
    last_line = e->line;
}

#define CHECK(c) do { if (!(c)) { printf("failed: %s (line %d)\n", #c, __LINE__); return 1; } } while (0)

/* A registration callback sees each attribute in its element's whole list. */
static int registered, bad_lists;
static void on_node(xmlNodePtr n) {
    if (n->type != XML_ATTRIBUTE_NODE || n->parent == NULL)
        return;
    int seen = 0, found = 0;
    for (xmlAttrPtr a = n->parent->properties; a != NULL; a = a->next) {
        seen++;
        if ((xmlNodePtr)a == n)
            found = 1;
    }
    if (!found || seen != registered + 1)
        bad_lists++;
    registered++;
}

/* A resource loader the file read must not bypass. */
static int loads;
static xmlParserErrors loader(void *data, const char *url, const char *publicId,
                              xmlResourceType type, xmlParserInputFlags flags,
                              xmlParserInputPtr *out) {
    (void)data; (void)url; (void)publicId; (void)type; (void)flags; (void)out;
    loads++;
    return XML_IO_EACCES;
}

int main(void) {
    xmlParserCtxtPtr ctxt = xmlNewParserCtxt();
    CHECK(ctxt != NULL);
    xmlCtxtSetErrorHandler(ctxt, on_error, NULL);

    /* A document the verified parser accepts. */
    const char *good = "<a xmlns:p='u'><p:b/></a>";
    xmlDocPtr d = xmlCtxtReadMemory(ctxt, good, (int)strlen(good), "g.xml", NULL, XML_PARSE_NOENT);
    CHECK(d != NULL);
    CHECK(ctxt->wellFormed == 1);
    CHECK(calls == 0);
    CHECK(d->URL != NULL && strcmp((const char *)d->URL, "g.xml") == 0);
    xmlNodePtr b = xmlDocGetRootElement(d)->children;
    CHECK(b != NULL && b->ns != NULL && strcmp((const char *)b->ns->href, "u") == 0);
    CHECK(ctxt->node == NULL && ctxt->nodeNr == 0);
    xmlFreeDoc(d);

    /* A rejection: Element Type Match. */
    const char *bad = "<a></b>";
    d = xmlCtxtReadMemory(ctxt, bad, (int)strlen(bad), NULL, NULL, 0);
    CHECK(d == NULL);
    CHECK(ctxt->wellFormed == 0);
    CHECK(ctxt->errNo == XML_ERR_TAG_NAME_MISMATCH);
    CHECK(calls == 1 && last_code == XML_ERR_TAG_NAME_MISMATCH);
    const xmlError *e = xmlCtxtGetLastError(ctxt);
    CHECK(e != NULL && e->code == XML_ERR_TAG_NAME_MISMATCH && e->level == XML_ERR_FATAL);
    CHECK(e->message != NULL && strncmp(e->message, "pruvo: ", 7) == 0);
    CHECK(e->str1 != NULL && strcmp(e->str1, "WFC-ELEMENT-TYPE-MATCH") == 0);
    /* The model has no positions: line 0, whole (an int, not a short in an int's place). */
    CHECK(e->line == 0 && last_line == 0);
    const xmlError *g = xmlGetLastError();
    CHECK(g != NULL && g->code == XML_ERR_TAG_NAME_MISMATCH);

    /* The context is reused: a good parse after a bad one is clean. */
    d = xmlCtxtReadMemory(ctxt, good, (int)strlen(good), NULL, NULL, 0);
    CHECK(d != NULL && ctxt->wellFormed == 1 && ctxt->errNo == 0);
    xmlFreeDoc(d);

    /* A refused option. */
    d = xmlCtxtReadMemory(ctxt, good, (int)strlen(good), NULL, NULL, XML_PARSE_RECOVER);
    CHECK(d == NULL && ctxt->errNo == XML_ERR_ARGUMENT && last_code == XML_ERR_ARGUMENT);

    /* XML_PARSE_NOERROR silences the handler but still sets the error. */
    int before = calls;
    d = xmlCtxtReadMemory(ctxt, bad, (int)strlen(bad), NULL, NULL, XML_PARSE_NOERROR);
    CHECK(d == NULL && calls == before && ctxt->errNo == XML_ERR_TAG_NAME_MISMATCH);

    /* A file that cannot be read. */
    d = xmlCtxtReadFile(ctxt, "/nonexistent/pruvo.xml", NULL, 0);
    CHECK(d == NULL && ctxt->errNo == XML_IO_LOAD_ERROR);

    /* A context with a resource loader: the file is not read behind the loader's back. */
    const char *path = "/tmp/pruvo_preload_loader.xml";
    FILE *f = fopen(path, "w");
    CHECK(f != NULL);
    fputs(good, f);
    fclose(f);
    xmlCtxtSetResourceLoader(ctxt, loader, NULL);
    d = xmlCtxtReadFile(ctxt, path, NULL, 0);
    CHECK(d == NULL && ctxt->errNo == XML_ERR_ARGUMENT);
    xmlCtxtSetResourceLoader(ctxt, NULL, NULL);
    d = xmlCtxtReadFile(ctxt, path, NULL, 0);
    CHECK(d != NULL);
    xmlFreeDoc(d);
    remove(path);

    /* With a registration callback set, the attributes are appended without the shortcut. */
    const char *wide = "<a x='1' y='2' z='3' w='4'/>";
    xmlRegisterNodeFunc old = xmlRegisterNodeDefault(on_node);
    d = xmlCtxtReadMemory(ctxt, wide, (int)strlen(wide), NULL, NULL, 0);
    xmlRegisterNodeDefault(old);
    CHECK(d != NULL && registered == 4 && bad_lists == 0);
    xmlFreeDoc(d);

    xmlFreeParserCtxt(ctxt);
    printf("ok\n");
    return 0;
}

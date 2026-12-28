/*
 * Decision 0024, item 5: what a rejection and a refusal leave where lxml looks. Built against
 * libxml2 and run with libpruvo_preload preloaded (formats/xml/ffi/tests/c_abi.rs). Prints "ok" or the first
 * check that fails.
 */
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <libxml/parser.h>
#include <libxml/parserInternals.h>
#include <libxml/valid.h>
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

/* A resource loader, which the file read goes through as libxml2's does. It is given the
 * context when it was set without data, as libxml2 gives it. With a text to supply, it supplies
 * that as the main document, under the name "loader:doc"; with `stopping`, it supplies an input
 * whose read callback stops the parse; otherwise it refuses. */
static int loads;
static void *loader_data;
static const char *supply;
static xmlParserCtxtPtr stopping;
static int loader_reads;
static int stop_and_read(void *ctx, char *buf, int len) {
    (void)ctx;
    loader_reads++;
    xmlStopParser(stopping);
    if (len < 4)
        return -1;
    memcpy(buf, "<a/>", 4);
    return 4;
}
static xmlParserErrors loader(void *data, const char *url, const char *publicId,
                              xmlResourceType type, xmlParserInputFlags flags,
                              xmlParserInputPtr *out) {
    (void)url; (void)publicId; (void)flags;
    loads++;
    loader_data = data;
    if (type != XML_RESOURCE_MAIN_DOCUMENT)
        return XML_IO_EACCES;
    if (stopping != NULL)
        *out = xmlNewInputFromIO("loader:io", stop_and_read, NULL, NULL, 0);
    else if (supply != NULL)
        *out = xmlNewInputFromString("loader:doc", supply, XML_INPUT_BUF_STATIC);
    else
        return XML_IO_EACCES;
    return *out == NULL ? XML_ERR_NO_MEMORY : XML_ERR_OK;
}

/* A global entity loader: substitutes a document, or refuses. */
static int substitute = 1;
static xmlParserInputPtr global_loader(const char *url, const char *id, xmlParserCtxtPtr c) {
    (void)id;
    if (!substitute)
        return NULL;
    (void)c;
    return xmlNewInputFromString(url, "<sub/>", 0);
}

/* An IO source of UTF-16LE "<a/>" followed by spaces past the input limit, then "<b": read
 * only up to the limit, it would convert to a well-formed document under the limit. */
static size_t io_pos;
static const size_t io_len = 16842752 + 64;
static int io_read(void *ctx, char *buf, int len) {
    (void)ctx;
    static const char head[] = {'<', 0, 'a', 0, '/', 0, '>', 0};
    int n = 0;
    while (n < len && io_pos < io_len) {
        size_t i = io_pos++;
        if (i < sizeof head)
            buf[n++] = head[i];
        else if (i >= io_len - 4)
            buf[n++] = (i % 2 == 0) ? (i == io_len - 4 ? '<' : 'b') : 0;
        else
            buf[n++] = (i % 2 == 0) ? ' ' : 0;
    }
    return n;
}
static int io_close(void *ctx) {
    (void)ctx;
    return 0;
}

/* An IO source whose read callback stops the parse. */
static int stop_reads;
static int stop_read(void *ctx, char *buf, int len) {
    static const char doc[] = "<a/>";
    stop_reads++;
    xmlStopParser((xmlParserCtxtPtr)ctx);
    int n = (int)sizeof doc - 1;
    if (len < n)
        return -1;
    memcpy(buf, doc, (size_t)n);
    return n;
}
static int stop_close(void *ctx) {
    (void)ctx;
    return 0;
}

/* A SAX2 start callback that builds nothing. */
static void ns_start_noop(void *ctx, const xmlChar *localname, const xmlChar *prefix,
                          const xmlChar *URI, int nb_namespaces, const xmlChar **namespaces,
                          int nb_attributes, int nb_defaulted, const xmlChar **attributes) {
    (void)ctx; (void)localname; (void)prefix; (void)URI; (void)nb_namespaces;
    (void)namespaces; (void)nb_attributes; (void)nb_defaulted; (void)attributes;
}

/* A SAX1 element handler, which the replay cannot call. */
static int sax1_calls;
static void sax1_start(void *ctx, const xmlChar *name, const xmlChar **atts) {
    (void)ctx; (void)name; (void)atts;
    sax1_calls++;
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

    /* A file that cannot be read: libxml2's loader reports it, as an I/O error. */
    d = xmlCtxtReadFile(ctxt, "/nonexistent/pruvo.xml", NULL, 0);
    CHECK(d == NULL && ctxt->errNo != 0 && xmlCtxtGetLastError(ctxt)->domain == XML_FROM_IO);

    /* A context with a resource loader: the loader decides what the document is, refusing it
     * or supplying other bytes, and the file is not read behind its back. */
    char path[] = "/tmp/pruvo_preload_XXXXXX";
    int fd = mkstemp(path);
    CHECK(fd >= 0);
    FILE *f = fdopen(fd, "w");
    CHECK(f != NULL);
    fputs(good, f);
    fclose(f);
    xmlCtxtSetResourceLoader(ctxt, loader, NULL);
    d = xmlCtxtReadFile(ctxt, path, NULL, 0);
    CHECK(d == NULL && ctxt->errNo == XML_IO_EACCES && loads == 1 && loader_data == ctxt);
    CHECK(xmlCtxtGetLastError(ctxt)->domain == XML_FROM_IO);
    /* A refusal ends the parse: nothing is left to parse. */
    CHECK(ctxt->instate == XML_PARSER_EOF);
    static int marker;
    supply = "<from-loader/>";
    xmlCtxtSetResourceLoader(ctxt, loader, &marker);
    d = xmlCtxtReadFile(ctxt, path, NULL, 0);
    CHECK(d != NULL && loads == 2 && ctxt->errNo == 0 && loader_data == &marker);
    CHECK(strcmp((const char *)xmlDocGetRootElement(d)->name, "from-loader") == 0);
    /* The document's URL is the name of the input the loader supplied, as libxml2's is. */
    CHECK(d->URL != NULL && strcmp((const char *)d->URL, "loader:doc") == 0);
    xmlFreeDoc(d);
    /* An input whose read callback stops the parse is not read again, and no document comes
     * back. */
    stopping = ctxt;
    d = xmlCtxtReadFile(ctxt, path, NULL, 0);
    CHECK(d == NULL && loader_reads == 1 && loads == 3);
    CHECK(ctxt->instate == XML_PARSER_EOF);
    stopping = NULL;
    xmlCtxtSetResourceLoader(ctxt, NULL, NULL);
    d = xmlCtxtReadFile(ctxt, path, NULL, 0);
    CHECK(d != NULL);
    xmlFreeDoc(d);

    /* The global entity loader decides what the document is: it substitutes one, or refuses. */
    xmlExternalEntityLoader orig_loader = xmlGetExternalEntityLoader();
    xmlSetExternalEntityLoader(global_loader);
    d = xmlReadFile(path, NULL, 0);
    CHECK(d != NULL && strcmp((const char *)xmlDocGetRootElement(d)->name, "sub") == 0);
    xmlFreeDoc(d);
    substitute = 0;
    d = xmlReadFile(path, NULL, 0);
    CHECK(d == NULL);
    xmlSetExternalEntityLoader(orig_loader);

    /* The name "-" is standard input. */
    CHECK(freopen(path, "r", stdin) != NULL);
    d = xmlReadFile("-", NULL, 0);
    CHECK(d != NULL && strcmp((const char *)xmlDocGetRootElement(d)->name, "a") == 0);
    xmlFreeDoc(d);
    remove(path);

    /* XML_PARSE_SKIP_IDS: no ID is registered; without it, xml:id is. */
    const char *ided = "<a xml:id='x'/>";
    d = xmlReadMemory(ided, (int)strlen(ided), NULL, NULL, XML_PARSE_SKIP_IDS);
    CHECK(d != NULL && xmlGetID(d, BAD_CAST "x") == NULL);
    xmlFreeDoc(d);
    d = xmlReadMemory(ided, (int)strlen(ided), NULL, NULL, 0);
    CHECK(d != NULL && xmlGetID(d, BAD_CAST "x") != NULL);
    xmlFreeDoc(d);

    /* The limit is on the bytes as given: a read that stops there is refused, not converted. */
    d = xmlCtxtReadIO(ctxt, io_read, io_close, NULL, NULL, "UTF-16LE", 0);
    CHECK(d == NULL && ctxt->errNo == XML_ERR_RESOURCE_LIMIT);
    /* At most one byte past the limit was read from the source. */
    CHECK(io_pos == (size_t)16777216 + 1);

    /* A stop requested by a read callback survives the read. */
    d = xmlCtxtReadIO(ctxt, stop_read, stop_close, ctxt, NULL, NULL, 0);
    CHECK(d == NULL && ctxt->errNo == XML_ERR_USER_STOP);
    /* ...and the callback that stopped it is not called again. */
    CHECK(stop_reads == 1);

    /* SAX1 element handlers are refused, not skipped; libxml2's own SAX1 tree builders are fine. */
    xmlSAXHandler h1;
    memset(&h1, 0, sizeof h1);
    h1.startElement = sax1_start;
    xmlParserCtxtPtr c1 = xmlCreatePushParserCtxt(&h1, NULL, NULL, 0, NULL);
    CHECK(c1 != NULL);
    CHECK(xmlParseChunk(c1, "<a/>", 4, 1) == XML_ERR_ARGUMENT && sax1_calls == 0);
    xmlFreeParserCtxt(c1);
    /* libxml2's SAX1 builders with no SAX2 start callback (xmlSAXVersion(h, 1)): the replay
     * could build no element, so they are refused too. */
    xmlSAXHandler h2;
    memset(&h2, 0, sizeof h2);
    xmlSAXVersion(&h2, 1);
    xmlParserCtxtPtr c2 = xmlCreatePushParserCtxt(&h2, NULL, NULL, 0, NULL);
    CHECK(c2 != NULL);
    CHECK(xmlParseChunk(c2, "<a/>", 4, 1) == XML_ERR_ARGUMENT);
    if (c2->myDoc != NULL)
        xmlFreeDoc(c2->myDoc);
    xmlFreeParserCtxt(c2);
    /* Under XML_PARSE_SAX1, libxml2's SAX1 builders beside a caller's own SAX2 callback: the
     * replay would call only that callback, so the handler is refused. */
    xmlSAXHandler h3;
    memset(&h3, 0, sizeof h3);
    xmlSAXVersion(&h3, 2);
    h3.startElementNs = ns_start_noop;
    xmlParserCtxtPtr c3 = xmlCreatePushParserCtxt(&h3, NULL, NULL, 0, NULL);
    CHECK(c3 != NULL);
    xmlCtxtUseOptions(c3, XML_PARSE_SAX1);
    CHECK(xmlParseChunk(c3, "<a/>", 4, 1) == XML_ERR_ARGUMENT);
    if (c3->myDoc != NULL)
        xmlFreeDoc(c3->myDoc);
    xmlFreeParserCtxt(c3);
    /* Under XML_PARSE_SAX1, half of libxml2's SAX1 builder pair: libxml2 would build no
     * elements, so the handler is refused. */
    xmlSAXHandler h4;
    memset(&h4, 0, sizeof h4);
    xmlSAXVersion(&h4, 2);
    h4.startElement = NULL;
    xmlParserCtxtPtr c4 = xmlCreatePushParserCtxt(&h4, NULL, NULL, 0, NULL);
    CHECK(c4 != NULL);
    xmlCtxtUseOptions(c4, XML_PARSE_SAX1);
    CHECK(xmlParseChunk(c4, "<a/>", 4, 1) == XML_ERR_ARGUMENT);
    if (c4->myDoc != NULL)
        xmlFreeDoc(c4->myDoc);
    xmlFreeParserCtxt(c4);
    /* Under XML_PARSE_SAX1, the other half of the pair: libxml2 would skip the end calls. */
    xmlSAXHandler h5;
    memset(&h5, 0, sizeof h5);
    xmlSAXVersion(&h5, 2);
    h5.endElement = NULL;
    xmlParserCtxtPtr c5 = xmlCreatePushParserCtxt(&h5, NULL, NULL, 0, NULL);
    CHECK(c5 != NULL);
    xmlCtxtUseOptions(c5, XML_PARSE_SAX1);
    CHECK(xmlParseChunk(c5, "<a/>", 4, 1) == XML_ERR_ARGUMENT);
    if (c5->myDoc != NULL)
        xmlFreeDoc(c5->myDoc);
    xmlFreeParserCtxt(c5);
    /* A named UTF-8 is held to: UTF-16 bytes are not read as UTF-16. */
    const char bom16[] = {(char)0xFF, (char)0xFE, '<', 0, 'a', 0, '/', 0, '>', 0};
    d = xmlCtxtReadMemory(ctxt, bom16, (int)sizeof bom16, NULL, "UTF-8", 0);
    CHECK(d == NULL && ctxt->errNo == XML_ERR_INVALID_ENCODING);
    d = xmlReadMemory("<a><b/></a>", 11, NULL, NULL, XML_PARSE_SAX1);
    CHECK(d != NULL && xmlDocGetRootElement(d)->children != NULL);
    xmlFreeDoc(d);

    /* With a registration callback set, the attributes are appended without the shortcut. */
    const char *wide = "<a x='1' y='2' z='3' w='4'/>";
    xmlRegisterNodeFunc old = xmlRegisterNodeDefault(on_node);
    d = xmlCtxtReadMemory(ctxt, wide, (int)strlen(wide), NULL, NULL, 0);
    xmlRegisterNodeDefault(old);
    CHECK(d != NULL && registered == 4 && bad_lists == 0);
    xmlFreeDoc(d);

    /* Forced encodings (item 5): converted, passed unchanged, or refused. */
    const char u16[] = {'<', 0, 'a', 0, '>', 0, (char)0xE9, 0, '<', 0, '/', 0, 'a', 0, '>', 0};
    d = xmlCtxtReadMemory(ctxt, u16, (int)sizeof u16, NULL, "UTF-16LE", 0);
    CHECK(d != NULL);
    xmlChar *t = xmlNodeGetContent(xmlDocGetRootElement(d));
    CHECK(t != NULL && strcmp((const char *)t, "\xc3\xa9") == 0);
    xmlFree(t);
    /* The document records the caller's name, as libxml2 2.15.4's does. */
    CHECK(d->encoding != NULL && strcmp((const char *)d->encoding, "UTF-16LE") == 0);
    xmlFreeDoc(d);
    const char latin[] = "<a>\xe9</a>";
    d = xmlCtxtReadMemory(ctxt, latin, (int)strlen(latin), NULL, "latin1", 0);
    CHECK(d != NULL && d->encoding != NULL && strcmp((const char *)d->encoding, "latin1") == 0);
    xmlFreeDoc(d);
    /* Any of UTF-8's names is recorded as UTF-8, over the declaration's spelling. */
    const char decl8[] = "<?xml version='1.0' encoding='utf-8'?><a/>";
    d = xmlCtxtReadMemory(ctxt, decl8, (int)strlen(decl8), NULL, "utf8", 0);
    CHECK(d != NULL && d->encoding != NULL && strcmp((const char *)d->encoding, "UTF-8") == 0);
    xmlFreeDoc(d);
    d = xmlCtxtReadMemory(ctxt, good, (int)strlen(good), NULL, "Shift_JIS", 0);
    CHECK(d == NULL && ctxt->errNo == XML_ERR_UNSUPPORTED_ENCODING);
    const char decl16[] = {'<', 0, '?', 0, 'x', 0, 'm', 0, 'l', 0, ' ', 0, 'e', 0, 'n', 0, 'c', 0,
                           'o', 0, 'd', 0, 'i', 0, 'n', 0, 'g', 0, '=', 0, '\'', 0, 'x', 0, '\'', 0,
                           '?', 0, '>', 0, '<', 0, 'a', 0, '/', 0, '>', 0};
    d = xmlCtxtReadMemory(ctxt, decl16, (int)sizeof decl16, NULL, "UTF-16LE", 0);
    CHECK(d == NULL && ctxt->errNo == XML_ERR_UNSUPPORTED_ENCODING);

    xmlFreeParserCtxt(ctxt);

    /* The push parser (item 4): a document in pieces, a rejection, and the input limit. */
    xmlParserCtxtPtr p = xmlCreatePushParserCtxt(NULL, NULL, "<a", 2, "p.xml");
    CHECK(p != NULL);
    CHECK(xmlParseChunk(p, "><b/>", 5, 0) == 0);
    CHECK(xmlParseChunk(p, "</a>", 4, 1) == 0);
    CHECK(p->wellFormed == 1 && p->myDoc != NULL);
    CHECK(strcmp((const char *)xmlDocGetRootElement(p->myDoc)->children->name, "b") == 0);
    CHECK(strcmp((const char *)p->myDoc->URL, "p.xml") == 0);
    xmlFreeDoc(p->myDoc);
    p->myDoc = NULL;
    CHECK(xmlCtxtResetPush(p, "<a>", 3, NULL, NULL) == 0);
    CHECK(xmlParseChunk(p, "</b>", 4, 1) == XML_ERR_TAG_NAME_MISMATCH);
    CHECK(p->wellFormed == 0 && p->myDoc == NULL);
    static char big[1 << 20];
    memset(big, ' ', sizeof big);
    CHECK(xmlCtxtResetPush(p, "<a>", 3, NULL, NULL) == 0);
    int r = 0;
    for (int i = 0; i < 17 && r == 0; i++) r = xmlParseChunk(p, big, (int)sizeof big, 0);
    CHECK(r == XML_ERR_RESOURCE_LIMIT && p->errNo == XML_ERR_RESOURCE_LIMIT);
    CHECK(xmlParseChunk(p, "</a>", 4, 1) == XML_ERR_RESOURCE_LIMIT);
    CHECK(xmlCtxtResetPush(p, "<a/>", 4, NULL, NULL) == 0);
    /* Bad arguments are refused before anything changes, as libxml2 does. */
    CHECK(xmlParseChunk(p, NULL, 1, 1) == XML_ERR_ARGUMENT);
    CHECK(xmlParseChunk(p, "x", -1, 1) == XML_ERR_ARGUMENT);
    CHECK(xmlParseChunk(p, NULL, 0, 1) == 0 && p->myDoc != NULL);
    /* After the end: an empty terminating chunk keeps the document; more content is an error. */
    xmlDocPtr kept = p->myDoc;
    CHECK(xmlParseChunk(p, NULL, 0, 1) == 0 && p->myDoc == kept);
    CHECK(xmlParseChunk(p, "<b/>", 4, 1) == XML_ERR_DOCUMENT_END);
    xmlFreeDoc(kept);
    p->myDoc = NULL;
    /* A parse stopped by xmlStopParser keeps its error until a reset. */
    CHECK(xmlCtxtResetPush(p, "<a>", 3, NULL, NULL) == 0);
    xmlStopParser(p);
    CHECK(xmlParseChunk(p, "</a>", 4, 1) == XML_ERR_USER_STOP && p->myDoc == NULL);
    xmlFreeParserCtxt(p);

    printf("ok\n");
    return 0;
}

/*
 * pruvo_xml.h: the functions libpruvo_xml_ffi adds to the libxml2 2.15.4 functions it exports
 * (decision 0023). Include it after <libxml/tree.h> from the pinned libxml2 headers.
 */
#ifndef PRUVO_XML_H
#define PRUVO_XML_H

#include <stdint.h>
#include <libxml/tree.h>

#ifdef __cplusplus
extern "C" {
#endif

/*
 * xmlReadMemory with the expansion budget given explicitly: the deepest nesting of entity
 * references, the number of references expanded, and the characters they produce. Each field is
 * at most 2^24; a larger one is refused with XML_ERR_RESOURCE_LIMIT. XML_PARSE_HUGE has no
 * further effect.
 */
xmlDocPtr pruvoReadMemoryBudget(const char *buffer, int size, const char *URL,
                                const char *encoding, int options, uint64_t max_depth,
                                uint64_t max_count, uint64_t max_size);

#ifdef __cplusplus
}
#endif

#endif /* PRUVO_XML_H */

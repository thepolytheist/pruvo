//! Decision 0023, item 1, and decision 0024, item 3: the `#[repr(C)]` structs and constants of
//! `pruvo_xml_ffi_core::types` are libxml2 2.15.4's.
//!
//! A C program compiled against the pinned headers (`scripts/fetch-libxml2.sh`, into
//! `formats/xml/ffi/libxml2/include`) prints every struct's size, every field's offset and every constant;
//! the test compares each with the Rust side. The field lists are checked complete on the Rust
//! side: each struct is destructured with every listed field and no `..`, so a field added to a
//! Rust struct without a line here does not compile. Skipped, like the W3C suite tests, when the
//! headers have not been fetched (`scripts/fetch-libxml2.sh`), unless `PRUVO_REQUIRE_FFI_DEPS` is
//! set, as in CI, where their absence fails the test.

use std::collections::BTreeMap;
use std::mem::{offset_of, size_of};
use std::path::{Path, PathBuf};
use std::process::Command;

use pruvo_xml_ffi::capi::types::*;

/// For each struct: its C name, then each field as `rust_name => c_name`.
macro_rules! layouts {
    ($($s:ident { $($f:ident => $c:ident),* $(,)? })*) => {
        /// `(key, value)` for every size and offset, keys as the C program prints them.
        fn rust_layout() -> Vec<(String, u64)> {
            let mut v = Vec::new();
            $(
                v.push((format!("size {}", stringify!($s)), size_of::<$s>() as u64));
                $(v.push((
                    format!("off {}.{}", stringify!($s), stringify!($c)),
                    offset_of!($s, $f) as u64,
                ));)*
            )*
            v
        }
        /// The C statements printing the same keys.
        fn c_layout() -> String {
            let mut c = String::new();
            $(
                c.push_str(&format!(
                    "printf(\"size {0} %zu\\n\", sizeof({0}));\n", stringify!($s)));
                $(c.push_str(&format!(
                    "printf(\"off {0}.{1} %zu\\n\", offsetof({0}, {1}));\n",
                    stringify!($s), stringify!($c)));)*
            )*
            c
        }
        /// Never called: does not compile unless every field of each struct is listed above.
        #[allow(dead_code, non_snake_case, clippy::too_many_arguments)]
        fn every_field_is_listed($($s: $s),*) {
            $(let $s { $($f: _),* } = $s;)*
        }
    };
}

layouts! {
    xmlNs { next => next, type_ => type, href => href, prefix => prefix,
            _private => _private, context => context }
    xmlAttr { _private => _private, type_ => type, name => name, children => children,
              last => last, parent => parent, next => next, prev => prev, doc => doc, ns => ns,
              atype => atype, psvi => psvi, id => id }
    xmlNode { _private => _private, type_ => type, name => name, children => children,
              last => last, parent => parent, next => next, prev => prev, doc => doc, ns => ns,
              content => content, properties => properties, nsDef => nsDef, psvi => psvi,
              line => line, extra => extra }
    xmlDoc { _private => _private, type_ => type, name => name, children => children,
             last => last, parent => parent, next => next, prev => prev, doc => doc,
             compression => compression, standalone => standalone, intSubset => intSubset,
             extSubset => extSubset, oldNs => oldNs, version => version, encoding => encoding,
             ids => ids, refs => refs, URL => URL, charset => charset, dict => dict,
             psvi => psvi, parseFlags => parseFlags, properties => properties }
    xmlError { domain => domain, code => code, message => message, level => level,
               file => file, line => line, str1 => str1, str2 => str2, str3 => str3,
               int1 => int1, int2 => int2, ctxt => ctxt, node => node }
    xmlSAXHandler { internalSubset => internalSubset, isStandalone => isStandalone,
            hasInternalSubset => hasInternalSubset, hasExternalSubset => hasExternalSubset,
            resolveEntity => resolveEntity, getEntity => getEntity, entityDecl => entityDecl,
            notationDecl => notationDecl, attributeDecl => attributeDecl,
            elementDecl => elementDecl, unparsedEntityDecl => unparsedEntityDecl,
            setDocumentLocator => setDocumentLocator, startDocument => startDocument,
            endDocument => endDocument, startElement => startElement, endElement => endElement,
            reference => reference, characters => characters,
            ignorableWhitespace => ignorableWhitespace,
            processingInstruction => processingInstruction, comment => comment,
            warning => warning, error => error, fatalError => fatalError,
            getParameterEntity => getParameterEntity, cdataBlock => cdataBlock,
            externalSubset => externalSubset, initialized => initialized, _private => _private,
            startElementNs => startElementNs, endElementNs => endElementNs, serror => serror }
    xmlParserInput { buf => buf, filename => filename, directory => directory, base => base,
            cur => cur, end => end, length => length, line => line, col => col,
            consumed => consumed, free => free, encoding => encoding, version => version,
            flags => flags, id => id, parentConsumed => parentConsumed, entity => entity }
    xmlParserInputBuffer { context => context, readcallback => readcallback,
            closecallback => closecallback, encoder => encoder, buffer => buffer, raw => raw,
            compressed => compressed, error => error, rawconsumed => rawconsumed }
    xmlValidCtxt { userData => userData, error => error, warning => warning, node => node,
            nodeNr => nodeNr, nodeMax => nodeMax, nodeTab => nodeTab, flags => flags, doc => doc,
            valid => valid, vstate => vstate, vstateNr => vstateNr, vstateMax => vstateMax,
            vstateTab => vstateTab, am => am, state => state }
    xmlParserNodeInfoSeq { maximum => maximum, length => length, buffer => buffer }
    xmlParserCtxt { sax => sax, userData => userData, myDoc => myDoc, wellFormed => wellFormed,
            replaceEntities => replaceEntities, version => version, encoding => encoding,
            standalone => standalone, html => html, input => input, inputNr => inputNr,
            inputMax => inputMax, inputTab => inputTab, node => node, nodeNr => nodeNr,
            nodeMax => nodeMax, nodeTab => nodeTab, record_info => record_info,
            node_seq => node_seq, errNo => errNo, hasExternalSubset => hasExternalSubset,
            hasPErefs => hasPErefs, external => external, valid => valid, validate => validate,
            vctxt => vctxt, instate => instate, token => token, directory => directory,
            name => name, nameNr => nameNr, nameMax => nameMax, nameTab => nameTab,
            nbChars => nbChars, checkIndex => checkIndex, keepBlanks => keepBlanks,
            disableSAX => disableSAX, inSubset => inSubset, intSubName => intSubName,
            extSubURI => extSubURI, extSubSystem => extSubSystem, space => space,
            spaceNr => spaceNr, spaceMax => spaceMax, spaceTab => spaceTab, depth => depth,
            entity => entity, charset => charset, nodelen => nodelen, nodemem => nodemem,
            pedantic => pedantic, _private => _private, loadsubset => loadsubset,
            linenumbers => linenumbers, catalogs => catalogs, recovery => recovery,
            progressive => progressive, dict => dict, atts => atts, maxatts => maxatts,
            docdict => docdict, str_xml => str_xml, str_xmlns => str_xmlns,
            str_xml_ns => str_xml_ns, sax2 => sax2, nsNr => nsNr, nsMax => nsMax, nsTab => nsTab,
            attallocs => attallocs, pushTab => pushTab, attsDefault => attsDefault,
            attsSpecial => attsSpecial, nsWellFormed => nsWellFormed, options => options,
            dictNames => dictNames, freeElemsNr => freeElemsNr, freeElems => freeElems,
            freeAttrsNr => freeAttrsNr, freeAttrs => freeAttrs, lastError => lastError,
            parseMode => parseMode, nbentities => nbentities, sizeentities => sizeentities,
            nodeInfo => nodeInfo, nodeInfoNr => nodeInfoNr, nodeInfoMax => nodeInfoMax,
            nodeInfoTab => nodeInfoTab, input_id => input_id, sizeentcopy => sizeentcopy,
            endCheckState => endCheckState, nbErrors => nbErrors, nbWarnings => nbWarnings,
            maxAmpl => maxAmpl, nsdb => nsdb, attrHashMax => attrHashMax, attrHash => attrHash,
            errorHandler => errorHandler, errorCtxt => errorCtxt,
            resourceLoader => resourceLoader, resourceCtxt => resourceCtxt, convImpl => convImpl,
            convCtxt => convCtxt }
}

macro_rules! constants {
    ($($k:ident),* $(,)?) => {
        fn rust_constants() -> Vec<(String, u64)> {
            vec![$((format!("const {}", stringify!($k)), $k as i64 as u64)),*]
        }
        fn c_constants() -> String {
            let mut c = String::new();
            $(c.push_str(&format!(
                "printf(\"const {0} %llu\\n\", (unsigned long long)(long long)({0}));\n",
                stringify!($k)));)*
            c
        }
    };
}

constants! {
    XML_ELEMENT_NODE, XML_ATTRIBUTE_NODE, XML_TEXT_NODE, XML_CDATA_SECTION_NODE,
    XML_ENTITY_REF_NODE, XML_PI_NODE, XML_COMMENT_NODE, XML_DOCUMENT_NODE, XML_DTD_NODE,
    XML_NAMESPACE_DECL, XML_LOCAL_NAMESPACE,
    XML_ERR_NONE, XML_ERR_WARNING, XML_ERR_ERROR, XML_ERR_FATAL,
    XML_FROM_NONE, XML_FROM_PARSER, XML_FROM_NAMESPACE,
    XML_PARSE_RECOVER, XML_PARSE_NOENT, XML_PARSE_DTDLOAD, XML_PARSE_DTDATTR,
    XML_PARSE_DTDVALID, XML_PARSE_NOERROR, XML_PARSE_NOWARNING, XML_PARSE_PEDANTIC,
    XML_PARSE_NOBLANKS, XML_PARSE_SAX1, XML_PARSE_XINCLUDE, XML_PARSE_NONET,
    XML_PARSE_NODICT, XML_PARSE_NSCLEAN, XML_PARSE_NOCDATA, XML_PARSE_NOXINCNODE,
    XML_PARSE_COMPACT, XML_PARSE_OLD10, XML_PARSE_NOBASEFIX, XML_PARSE_HUGE,
    XML_PARSE_OLDSAX, XML_PARSE_IGNORE_ENC, XML_PARSE_BIG_LINES, XML_PARSE_NO_XXE,
    XML_PARSE_UNZIP, XML_PARSE_NO_SYS_CATALOG, XML_PARSE_CATALOG_PI, XML_PARSE_SKIP_IDS,
    XML_ERR_OK, XML_ERR_INTERNAL_ERROR, XML_ERR_NO_MEMORY, XML_ERR_DOCUMENT_EMPTY,
    XML_ERR_DOCUMENT_END, XML_ERR_INVALID_CHAR, XML_ERR_ENTITYREF_SEMICOL_MISSING,
    XML_ERR_UNDECLARED_ENTITY, XML_ERR_UNPARSED_ENTITY, XML_ERR_ENTITY_IS_EXTERNAL,
    XML_ERR_UNSUPPORTED_ENCODING, XML_ERR_LT_IN_ATTRIBUTE, XML_ERR_ATTRIBUTE_REDEFINED,
    XML_ERR_XMLDECL_NOT_FINISHED, XML_ERR_GT_REQUIRED, XML_ERR_TAG_NAME_MISMATCH,
    XML_ERR_TAG_NOT_FINISHED, XML_ERR_INVALID_ENCODING, XML_ERR_ENTITY_PE_INTERNAL,
    XML_ERR_ENTITY_LOOP, XML_ERR_RESOURCE_LIMIT, XML_ERR_ARGUMENT, XML_ERR_SYSTEM,
    XML_ERR_INT_SUBSET_NOT_FINISHED, XML_NS_ERR_XML_NAMESPACE, XML_NS_ERR_UNDEFINED_NAMESPACE,
    XML_NS_ERR_QNAME, XML_NS_ERR_ATTRIBUTE_REDEFINED, XML_NS_ERR_COLON,
    XML_IO_LOAD_ERROR, XML_FROM_IO, XML_SAX2_MAGIC, XML_COMPLETE_ATTRS, XML_INPUT_BUF_STATIC,
    XML_SKIP_IDS, XML_ATTRIBUTE_ID, XML_PARSER_EOF, XML_IO_UNKNOWN, XML_IO_EACCES, XML_IO_EISDIR,
    XML_IO_ENAMETOOLONG, XML_IO_ENOENT, XML_IO_ENOTDIR, XML_IO_NETWORK_ATTEMPT,
    XML_RESOURCE_MAIN_DOCUMENT, XML_INPUT_UNZIP, XML_INPUT_NETWORK,
}

fn headers() -> Option<PathBuf> {
    let inc = Path::new(env!("CARGO_MANIFEST_DIR")).join("libxml2/include");
    inc.join("libxml/tree.h").is_file().then_some(inc)
}

/// Compiles and runs the C side; `key -> value`.
fn c_values(inc: &Path) -> BTreeMap<String, u64> {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("layout");
    std::fs::create_dir_all(&dir).unwrap();
    let src = dir.join("layout.c");
    let exe = dir.join("layout");
    std::fs::write(
        &src,
        format!(
            "#include <stddef.h>\n#include <stdio.h>\n#include <libxml/tree.h>\n\
             #include <libxml/xmlerror.h>\n#include <libxml/parser.h>\n\
             int main(void) {{\n{}{}return 0;\n}}\n",
            c_layout(),
            c_constants()
        ),
    )
    .unwrap();
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".into());
    let st = Command::new(cc)
        .args([
            "-std=c99",
            "-Wall",
            "-Werror",
            "-Wno-deprecated-declarations",
            "-I",
        ])
        .arg(inc)
        .arg("-o")
        .arg(&exe)
        .arg(&src)
        .status()
        .expect("a C compiler (cc, or $CC)");
    assert!(st.success(), "compiling {} failed", src.display());
    let out = Command::new(&exe).output().unwrap();
    assert!(out.status.success());
    String::from_utf8(out.stdout)
        .unwrap()
        .lines()
        .map(|l| {
            let (k, v) = l.rsplit_once(' ').unwrap();
            (k.to_string(), v.parse().unwrap())
        })
        .collect()
}

#[test]
fn structs_and_constants_are_libxml2s() {
    let Some(inc) = headers() else {
        let why = "libxml2 headers not fetched (scripts/fetch-libxml2.sh)";
        assert!(
            std::env::var_os("PRUVO_REQUIRE_FFI_DEPS").is_none(),
            "{why}, and PRUVO_REQUIRE_FFI_DEPS is set"
        );
        eprintln!("{why}; skipped");
        return;
    };
    let c = c_values(&inc);
    let mut wrong = Vec::new();
    let rust: Vec<_> = rust_layout().into_iter().chain(rust_constants()).collect();
    for (k, v) in &rust {
        match c.get(k) {
            Some(cv) if cv == v => {}
            other => wrong.push(format!("{k}: Rust {v}, C {other:?}")),
        }
    }
    assert!(
        wrong.is_empty(),
        "differs from libxml2:\n{}",
        wrong.join("\n")
    );
    assert_eq!(c.len(), rust.len());
}

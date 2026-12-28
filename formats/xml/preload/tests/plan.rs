//! The SAX2 events a document is replayed as (decision 0024, item 3), as libxml2's parser makes
//! the same calls for these documents with `XML_PARSE_NOENT | XML_PARSE_NOCDATA`, but with one
//! `characters` call per merged text.

use pruvo_preload::plan::{Event, Plan, QName, plan};
use pruvo_xml_ffi_core::entry::parse_checked;
use pruvo_xml_ffi_core::tree::{NsRef, build};
use pruvo_xml_spec::expansion::{Budget, DEFAULT_BUDGET};
use pruvo_xml_spec::interp::outcome::OutcomeX;
use std::ffi::CString;

fn plan_of(x: &str, dtdattr: bool, budget: Budget) -> Plan {
    match parse_checked(x.as_bytes(), budget) {
        Ok(OutcomeX::Accepted(d)) => plan(&build(&d, dtdattr).expect("a tree")).expect("a plan"),
        _ => panic!("{x} is not accepted"),
    }
}

fn s(c: &Option<CString>) -> String {
    c.as_ref()
        .map_or("(null)".into(), |c| c.to_string_lossy().into_owned())
}

/// `local|prefix|uri (reference)`.
fn name(n: &QName) -> String {
    let r = match n.ns {
        None => "-".into(),
        Some(NsRef::Xml) => "xml".into(),
        Some(NsRef::Decl { up, index }) => format!("{up}.{index}"),
    };
    format!(
        "{}|{}|{} ({r})",
        n.local.to_string_lossy(),
        s(&n.prefix),
        s(&n.uri)
    )
}

/// One line per event.
fn dump(p: &Plan) -> String {
    let mut out = format!(
        "doc version={} encoding={} standalone={}\n",
        s(&p.version),
        s(&p.encoding),
        p.standalone
    );
    for e in &p.events {
        let line = match e {
            Event::Start(st) => {
                let mut l = format!("start {}", name(&st.name));
                for (pr, h) in &st.decls {
                    l += &format!(" ns={}={}", s(pr), h.to_string_lossy());
                }
                for a in &st.attrs {
                    let mark = if a.specified { "" } else { " (default)" };
                    l += &format!(
                        " @{}=\"{}\"{mark}",
                        name(&a.name),
                        a.value.to_string_lossy()
                    );
                }
                if st.nb_defaulted > 0 {
                    l += &format!(" nb_defaulted={}", st.nb_defaulted);
                }
                l
            }
            Event::End(n) => format!("end {}", name(n)),
            Event::Text(t) => format!("text {:?}", String::from_utf8_lossy(t)),
            Event::Comment(c) => format!("comment {:?}", c.to_string_lossy()),
            Event::Pi(t, d) => format!("pi {} {}", t.to_string_lossy(), s(d)),
        };
        out += &line;
        out.push('\n');
    }
    out
}

fn check(x: &str, dtdattr: bool, want: &str) {
    assert_eq!(dump(&plan_of(x, dtdattr, DEFAULT_BUDGET)), want, "{x}");
}

#[test]
fn a_bare_element() {
    check(
        "<a/>",
        false,
        "doc version=(null) encoding=(null) standalone=-1\n\
         start a|(null)|(null) (-)\n\
         end a|(null)|(null) (-)\n",
    );
}

#[test]
fn declaration_misc_text_and_pis() {
    check(
        "<?xml version='1.0' encoding='UTF-8' standalone='yes'?>\
         <!--c--><?p d?><a>x<![CDATA[<y>]]><?q?></a><?r?>",
        false,
        "doc version=1.0 encoding=UTF-8 standalone=1\n\
         comment \"c\"\n\
         pi p d\n\
         start a|(null)|(null) (-)\n\
         text \"x<y>\"\n\
         pi q (null)\n\
         end a|(null)|(null) (-)\n\
         pi r (null)\n",
    );
}

#[test]
fn names_point_at_their_declarations() {
    check(
        "<a xmlns='u' xmlns:p='v'><p:b p:c='1' d='2'><e xml:lang='en'/></p:b></a>",
        false,
        "doc version=(null) encoding=(null) standalone=-1\n\
         start a|(null)|u (0.0) ns=(null)=u ns=p=v\n\
         start b|p|v (1.1) @c|p|v (1.1)=\"1\" @d|(null)|(null) (-)=\"2\"\n\
         start e|(null)|u (2.0) @lang|xml|http://www.w3.org/XML/1998/namespace (xml)=\"en\"\n\
         end e|(null)|u (2.0)\n\
         end b|p|v (1.1)\n\
         end a|(null)|u (0.0)\n",
    );
}

#[test]
fn defaulted_attributes_come_last_and_are_counted() {
    let x = "<!DOCTYPE a [<!ATTLIST a d CDATA 'x' e CDATA 'y'>]><a e='z' f='w'/>";
    check(
        x,
        true,
        "doc version=(null) encoding=(null) standalone=-1\n\
         start a|(null)|(null) (-) @e|(null)|(null) (-)=\"z\" @f|(null)|(null) (-)=\"w\" \
         @d|(null)|(null) (-)=\"x\" (default) nb_defaulted=1\n\
         end a|(null)|(null) (-)\n",
    );
    check(
        x,
        false,
        "doc version=(null) encoding=(null) standalone=-1\n\
         start a|(null)|(null) (-) @e|(null)|(null) (-)=\"z\" @f|(null)|(null) (-)=\"w\"\n\
         end a|(null)|(null) (-)\n",
    );
}

#[test]
fn entities_are_expanded_into_one_text() {
    check(
        "<!DOCTYPE a [<!ENTITY e 'b&#38;#38;c'>]><a>&e;&lt;</a>",
        false,
        "doc version=(null) encoding=(null) standalone=-1\n\
         start a|(null)|(null) (-)\n\
         text \"b&c<\"\n\
         end a|(null)|(null) (-)\n",
    );
}

/// A deep document plans without recursion, and a name declared at the root is found from the
/// bottom.
#[test]
fn deep_documents_plan_without_recursion() {
    let n = 50_000;
    let x = format!(
        "<p:a xmlns:p='u'>{}{}</p:a>",
        "<p:b>".repeat(n),
        "</p:b>".repeat(n)
    );
    let big = Budget {
        max_depth: 64,
        max_count: 100_000,
        max_size: 10_000_000,
    };
    let p = plan_of(&x, false, big);
    assert_eq!(p.events.len(), 2 * (n + 1));
    match &p.events[n] {
        Event::Start(st) => {
            assert_eq!(st.name.ns, Some(NsRef::Decl { up: n, index: 0 }));
            assert_eq!(s(&st.name.uri), "u");
        }
        e => panic!("{e:?}"),
    }
}

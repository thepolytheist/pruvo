//! Whether a replacement text is a sequence of internal-subset pieces (`rtitems::text_items`)
//! agrees with the spec's checker (`interp::dtd::is_pes_in_internal_subset`), on hand-picked texts,
//! and its pieces tile the text.

use pruvo_parser::rtitems::text_items;
use pruvo_spec::interp::dtd::is_pes_in_internal_subset;

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

#[test]
fn agrees_with_spec() {
    for s in [
        "",
        " ",
        "%e;",
        " %e; %f;\n",
        "<!ENTITY a 'x'>",
        "<!ENTITY a 'x'> %p; <!ELEMENT b ANY>",
        "<!ENTITY a %p;>",
        "<!ENTITY a '%p;'>",
        "<!ENTITY a 'x'",
        "]",
        "]>",
        " ]> ",
        "<!-- c -->",
        "<?pi x?>",
        "<!ATTLIST a b CDATA #IMPLIED>",
        "x",
        "%e",
        "<!ENTITY % p '<!ENTITY a \"]>\">'>",
    ] {
        let v = u(s);
        let spec = is_pes_in_internal_subset(&v);
        let (ok, items, _) = text_items(&v);
        assert_eq!(ok, spec, "text {s:?}");
        if ok {
            let mut at = 0;
            for it in &items {
                assert_eq!(it.start, at, "text {s:?}");
                at = it.end;
            }
            assert_eq!(at, v.len(), "text {s:?}");
        }
    }
}

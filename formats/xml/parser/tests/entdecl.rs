//! WFC Entity Declared over the skeleton (`check::entity_declared_result`: the exemption read off
//! the prolog, `entexempt`, then the walk `entwalk::declared_walk`) agrees with the spec's checker
//! (`interp::entities::is_entity_declared`): on hand-picked documents, and on the W3C suite
//! documents up to 2 KiB after line-end normalization.

mod common;

use pruvo_parser::check::entity_declared_result;
use pruvo_parser::document::rec_document;
use pruvo_spec::interp::entities::is_entity_declared;

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

/// Whether the check agrees with the spec's checker; `None` when `t` is no document.
fn agree(t: &[u32]) -> Option<bool> {
    let (s, _) = rec_document(t);
    let s = s?;
    let (ours, _) = entity_declared_result(t, &s);
    assert_eq!(ours, is_entity_declared(t), "document {t:02X?}");
    Some(ours)
}

#[test]
fn hand_picked() {
    let cases: &[(&str, bool)] = &[
        ("<a/>", true),
        ("<a>&amp;&lt;&gt;&apos;&quot;</a>", true),
        ("<a>&#60;&#x3C;</a>", true),
        ("<a>&e;</a>", false),
        ("<a b='&e;'/>", false),
        ("<a b='&amp;&#60;'/>", true),
        ("<!DOCTYPE a [<!ENTITY e 'x'>]><a>&e;</a>", true),
        ("<!DOCTYPE a [<!ENTITY e 'x'>]><a b='&e;'/>", true),
        ("<!DOCTYPE a [<!ENTITY e 'x'>]><a>&f;</a>", false),
        ("<!DOCTYPE a [<!ENTITY e 'x'>]><a b='&f;' c='&e;'/>", false),
        (
            "<!DOCTYPE a [<!ENTITY e 'x'><!ENTITY f '&e;'>]><a>&e;<b c='&f;'/>&f;</a>",
            true,
        ),
        ("<!DOCTYPE a [<!-- <!ENTITY e 'x'> -->]><a>&e;</a>", false),
        (
            "<!DOCTYPE a [<!ENTITY g \"<!ENTITY e 'x'>\">]><a>&e;</a>",
            false,
        ),
        (
            "<!DOCTYPE a [<!ENTITY g \"<!ENTITY e 'x'>\">]><a>&g;</a>",
            true,
        ),
        (
            "<?xml version='1.0' standalone='yes'?><!DOCTYPE a [<!ENTITY e 'x'>]><a>&e;</a>",
            true,
        ),
        ("<a><b><c>&e;</c></b></a>", false),
        ("<a><![CDATA[&e;]]><!-- &e; --><?p &e;?></a>", true),
        (
            "<!DOCTYPE a [ <!ENTITY  e  'x' > <!ATTLIST a b CDATA '&e;'> ]><a>&e;</a>",
            true,
        ),
        // Exempt: an external identifier, or a parameter-entity reference, and no
        // `standalone='yes'`.
        ("<!DOCTYPE a SYSTEM 'a.dtd'><a>&e;</a>", true),
        (
            "<!DOCTYPE a PUBLIC 'p' 'a.dtd' [<!ENTITY f 'x'>]><a>&e;</a>",
            true,
        ),
        ("<!DOCTYPE a [<!ENTITY % p ''>%p;]><a>&e;</a>", true),
        (
            "<?xml version='1.0'?><!DOCTYPE a SYSTEM 'a.dtd'><a b='&e;'/>",
            true,
        ),
        (
            "<?xml version='1.0' standalone='no'?><!DOCTYPE a [<!ENTITY % p ''> %p; ]><a>&e;</a>",
            true,
        ),
        // Not exempt: `standalone='yes'`, or a parameter entity only declared.
        (
            "<?xml version='1.0' standalone='yes'?><!DOCTYPE a SYSTEM 'a.dtd'><a>&e;</a>",
            false,
        ),
        (
            "<?xml version=\"1.0\" encoding=\"UTF-8\" standalone=\"yes\" ?><!DOCTYPE a [<!ENTITY % p ''>%p;]><a>&e;</a>",
            false,
        ),
        ("<!DOCTYPE a [<!ENTITY % p ''>]><a>&e;</a>", false),
        ("<!DOCTYPE a [<!ENTITY e '%p;'>]><a>&f;</a>", false),
        ("<!DOCTYPE a><a>&e;</a>", false),
        ("<!DOCTYPE a []><a>&e;</a>", false),
        ("<!DOCTYPE a SYSTEM 'a.dtd'><a/>", true),
    ];
    for (s, want) in cases {
        assert_eq!(agree(&u(s)), Some(*want), "document {s:?}");
    }
}

/// Every W3C suite `.xml` document up to 2 KiB that `decl::decode` accepts, after line-end
/// normalization, once the suite has been fetched.
#[test]
fn w3c_suite() {
    let Some(files) = common::suite_files(&["xml"], 2048) else {
        return;
    };
    let mut seen = 0;
    for (_, x) in &files {
        if let (Ok((t, cr)), _) = pruvo_parser::decl::decode(x) {
            let (n, _) = pruvo_parser::normalize::le_norm_in_place(t, cr);
            if agree(&n).is_some() {
                seen += 1;
            }
        }
    }
    assert!(seen > 0, "no suite document");
    eprintln!("Entity Declared check agreed with the checker on {seen} suite documents");
}

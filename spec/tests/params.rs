//! Tests for the binding declaration of a parameter entity among the declarations read so far
//! (decision 0007, ledger 0014): XML 1.0 (Fifth Edition) §4.2 and §4.5.

use pruvo_spec::interp::params::pe_lookup;

fn cps(s: &str) -> Vec<u32> {
    s.chars().map(u32::from).collect()
}

fn lookup(pre: &str, n: &str) -> (bool, Option<String>) {
    let (declared, rt) = pe_lookup(&cps(pre), &cps(n));
    (
        declared,
        rt.map(|r| r.into_iter().map(|c| char::from_u32(c).unwrap()).collect()),
    )
}

#[test]
fn pe_binding() {
    let cases: &[(&str, &str, bool, Option<&str>)] = &[
        ("<!ENTITY % a 'x'>", "a", true, Some("x")),
        ("<!ENTITY % a \"x'y\">", "a", true, Some("x'y")),
        ("  <!ENTITY\t%\n a  'x' >\n", "a", true, Some("x")),
        // The first declaration encountered is binding (§4.2).
        ("<!ENTITY % a 'x'><!ENTITY % a 'y'>", "a", true, Some("x")),
        ("<!ENTITY % a SYSTEM 'f'><!ENTITY % a 'y'>", "a", true, None),
        ("<!ENTITY % b 'x'><!ENTITY % a 'y'>", "a", true, Some("y")),
        ("<?pi x?><!-- c --><!ENTITY % a 'z'>", "a", true, Some("z")),
        // Character references are replaced in the replacement text (§4.5).
        ("<!ENTITY % a '&#60;&#x3E;'>", "a", true, Some("<>")),
        ("<!ENTITY % a '&e;'>", "a", true, Some("&e;")),
        // External, or a value without a replacement text: declared, nothing to include.
        ("<!ENTITY % a SYSTEM 'f'>", "a", true, None),
        ("<!ENTITY % a PUBLIC 'p' 'f'>", "a", true, None),
        ("<!ENTITY % a '%b;'>", "a", true, None),
        ("<!ENTITY % a '&#0;'>", "a", true, None),
        // Not declared: another name, a general entity, inside a comment, or after text that
        // is not whole declarations.
        ("<!ENTITY % a 'x'>", "b", false, None),
        ("<!ENTITY % ab 'x'>", "a", false, None),
        ("<!ENTITY a 'x'>", "a", false, None),
        ("<!-- <!ENTITY % a 'x'> -->", "a", false, None),
        ("junk<!ENTITY % a 'x'>", "a", false, None),
        ("<!ENTITY % a 'x'", "a", false, None),
        ("", "a", false, None),
    ];
    for &(pre, n, declared, rt) in cases {
        assert_eq!(
            lookup(pre, n),
            (declared, rt.map(String::from)),
            "{pre:?} {n:?}"
        );
    }
}

#[test]
fn first_items() {
    use pruvo_spec::interp::params::first_item_of;
    // The shortest first item whose rest is still `wfc_pes_in_internal_subset` (§2.8).
    let cases: &[(&str, Option<usize>)] = &[
        ("", None),
        (" ", Some(1)),
        ("  <!-- c -->", Some(1)),
        ("%p;", Some(3)),
        ("%p;%q;", Some(3)),
        ("<!-- c --> ", Some(10)),
        ("<!ENTITY a 'x'>%p;", Some(15)),
        ("<!ENTITY % a 'x'>", Some(17)),
        ("<?pi x?>", Some(8)),
        // Not `wfc_pes_in_internal_subset`: no split.
        ("<!ENTITY a '%p;'>", None),
        ("<!ENTITY a 'x'", None),
        (" junk", None),
        ("%p", None),
    ];
    for &(t, want) in cases {
        let t2: Vec<u32> = t.chars().map(u32::from).collect();
        assert_eq!(first_item_of(&t2), want, "{t:?}");
    }
}

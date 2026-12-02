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

fn read(sa: bool, x: &str) -> String {
    use pruvo_spec::interp::params::{ReadX, dtd_read_x};
    match dtd_read_x(sa, &cps(x)) {
        ReadX::Ok(o, c) => format!(
            "ok {c} {}",
            o.into_iter()
                .map(|c| char::from_u32(c).unwrap())
                .collect::<String>()
        ),
        ReadX::Fail(rule) => format!("fail {}", rule.id()),
        ReadX::Fuel => "fuel".to_string(),
    }
}

#[test]
fn dtd_read() {
    let cases: &[(bool, &str, &str)] = &[
        (false, "", "ok false "),
        (false, "<!-- c --> ", "ok false <!-- c --> "),
        // An internal parameter entity is replaced by its replacement text, with a space on
        // each side (§4.4.8).
        (
            false,
            "<!ENTITY % a '<!ENTITY b \"x\">'>%a;",
            "ok false <!ENTITY % a '<!ENTITY b \"x\">'> <!ENTITY b \"x\"> ",
        ),
        (
            false,
            "<!ENTITY % a '&#37;b;'><!ENTITY % b '<!-- x -->'>%a;",
            "ok false <!ENTITY % a '&#37;b;'><!ENTITY % b '<!-- x -->'>  <!-- x -->  ",
        ),
        // The first declaration is binding (§4.2).
        (
            false,
            "<!ENTITY % a '<?p 1?>'><!ENTITY % a '<?p 2?>'>%a;",
            "ok false <!ENTITY % a '<?p 1?>'><!ENTITY % a '<?p 2?>'> <?p 1?> ",
        ),
        // A reference that is not read: without standalone='yes', the entity and attribute-list
        // declarations after it are not processed (§5.1); other declarations are.
        (
            false,
            "%a;<!ENTITY b 'x'><!ATTLIST e a CDATA #IMPLIED><!-- c -->",
            "ok true <!-- c -->",
        ),
        (
            false,
            "<!ENTITY % a SYSTEM 'f'>%a;<!ENTITY b 'x'>",
            "ok true <!ENTITY % a SYSTEM 'f'>",
        ),
        // With standalone='yes', processing goes on, and a reference to a parameter entity the
        // internal subset does not declare is WFC Entity Declared (§4.1).
        (
            true,
            "<!ENTITY % a SYSTEM 'f'>%a;<!ENTITY b 'x'>",
            "ok false <!ENTITY % a SYSTEM 'f'><!ENTITY b 'x'>",
        ),
        (true, "%a;", "fail WFC-ENTITY-DECLARED"),
        (
            true,
            "<!ENTITY % a '&#37;b;'><!ENTITY % b '<!-- x -->'>%a;",
            "ok false <!ENTITY % a '&#37;b;'><!ENTITY % b '<!-- x -->'>  <!-- x -->  ",
        ),
        // WFC No Recursion and WFC PE Between Declarations (§4.1, §2.8).
        (false, "<!ENTITY % a '&#37;a;'>%a;", "fail WFC-NO-RECURSION"),
        (
            false,
            "<!ENTITY % a '&#37;b;'><!ENTITY % b '&#37;a;'>%a;",
            "fail WFC-NO-RECURSION",
        ),
        (
            false,
            "<!ENTITY % a '&#60;!ENTITY'>%a;",
            "fail WFC-PE-BETWEEN-DECLARATIONS",
        ),
        // Declared after the reference: not read.
        (false, "%a;<!ENTITY % a '<!-- x -->'>", "ok true "),
        // Not `wfc_pes_in_internal_subset`: reads as nothing.
        (false, "junk", "ok false "),
    ];
    for &(sa, x, want) in cases {
        assert_eq!(read(sa, x), want, "{sa} {x:?}");
    }
}

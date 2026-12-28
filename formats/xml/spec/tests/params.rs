//! Tests for the binding declaration of a parameter entity among the declarations read so far
//! (decision 0007, ledger 0014): XML 1.0 (Fifth Edition) §4.2 and §4.5.

use pruvo_xml_spec::interp::params::pe_lookup;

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
    use pruvo_xml_spec::interp::params::first_item_of;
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
    use pruvo_xml_spec::interp::params::{ReadX, dtd_read_x};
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
        // With standalone='yes', processing goes on, whether the entity is external or not
        // declared: [69] PEReference carries Entity Declared only as a validity constraint
        // (§4.1, ledger 0063).
        (
            true,
            "<!ENTITY % a SYSTEM 'f'>%a;<!ENTITY b 'x'>",
            "ok false <!ENTITY % a SYSTEM 'f'><!ENTITY b 'x'>",
        ),
        (true, "%a;", "ok false "),
        (
            true,
            "%a;<!ENTITY % a '<!-- x -->'>",
            "ok false <!ENTITY % a '<!-- x -->'>",
        ),
        (
            true,
            "%a;<!ENTITY b 'x'><!ATTLIST e a CDATA #IMPLIED>",
            "ok false <!ENTITY b 'x'><!ATTLIST e a CDATA #IMPLIED>",
        ),
        // Declared only inside a parameter entity: read.
        (
            true,
            "<!ENTITY % p '<!ENTITY &#37; q \"<?p?>\">'>%p;%q;",
            "ok false <!ENTITY % p '<!ENTITY &#37; q \"<?p?>\">'> <!ENTITY % q \"<?p?>\">  <?p?> ",
        ),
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
        // Whole declarations with a reference within one: WFC PEs in Internal Subset (ledger 0066);
        // a reference outside an entity value does not match [28b], so PE Between Declarations.
        (
            false,
            "<!ENTITY % a '<!ENTITY e \"&#37;q;\">'>%a;",
            "fail WFC-PES-IN-INTERNAL-SUBSET",
        ),
        (
            false,
            "<!ENTITY % a '<!ELEMENT e &#37;q;>'>%a;",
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

fn read_b(lim: (u64, u64, u64), x: &str) -> String {
    read_b_sa(false, lim, x)
}

fn read_b_sa(sa: bool, lim: (u64, u64, u64), x: &str) -> String {
    use pruvo_xml_spec::interp::params::{ReadBX, dtd_read_bx};
    use pruvo_xml_spec::model::Limit;
    match dtd_read_bx(sa, lim, &cps(x)) {
        ReadBX::Ok(o, cut, (d, c, s)) => format!(
            "ok {cut} {d} {c} {s} {}",
            o.into_iter()
                .map(|c| char::from_u32(c).unwrap())
                .collect::<String>()
        ),
        ReadBX::Fail(rule) => format!("fail {}", rule.id()),
        ReadBX::Limit(Limit::EntityExpansionDepth) => "depth".to_string(),
        ReadBX::Limit(Limit::EntityExpansionCount) => "count".to_string(),
        ReadBX::Limit(Limit::EntityExpansionSize) => "size".to_string(),
        ReadBX::Fuel => "fuel".to_string(),
    }
}

#[test]
fn dtd_read_budget() {
    let big = (u64::MAX, u64::MAX, u64::MAX);
    // Each inclusion counts once, one level deeper than the one containing it, and copies its
    // replacement text (decision 0008).
    let one = "<!ENTITY % a '<!-- x -->'>%a;";
    assert_eq!(
        read_b(big, one),
        "ok false 1 1 10 <!ENTITY % a '<!-- x -->'> <!-- x --> "
    );
    assert_eq!(
        read_b((1, 1, 10), one),
        "ok false 1 1 10 <!ENTITY % a '<!-- x -->'> <!-- x --> "
    );
    assert_eq!(read_b((0, 1, 10), one), "depth");
    assert_eq!(read_b((1, 0, 10), one), "count");
    assert_eq!(read_b((1, 1, 9), one), "size");
    // Nested: `b` includes `a` twice, at depth 2.
    let two = "<!ENTITY % a '<?p?>'><!ENTITY % b '&#37;a;&#37;a;'>%b;";
    assert!(read_b(big, two).starts_with("ok false 2 3 16 "));
    assert_eq!(read_b((1, 3, 16), two), "depth");
    assert_eq!(read_b((2, 2, 16), two), "count");
    assert_eq!(read_b((2, 3, 15), two), "size");
    // The first event decides: a failure before the limit is reached is the outcome, and a
    // limit reached first hides a later failure.
    let fail_late = "<!ENTITY % a '<?p?>'>%a;%a;<!ENTITY % r '&#37;r;'>%r;";
    assert_eq!(read_b(big, fail_late), "fail WFC-NO-RECURSION");
    assert_eq!(read_b((5, 2, 100), fail_late), "count");
    // A reading over a large budget agrees with the reading without one.
    assert_eq!(
        read_b(big, "<!ENTITY % a 'junk'>%a;"),
        "fail WFC-PE-BETWEEN-DECLARATIONS"
    );
    assert_eq!(
        read_b(big, "<!ENTITY % a '<!ENTITY e \"&#37;q;\">'>%a;"),
        "fail WFC-PES-IN-INTERNAL-SUBSET"
    );
    // A reference that is not read costs nothing, even with a zero budget: without
    // standalone='yes' it cuts off later declarations (§5.1); with it, it does not (ledger
    // 0063).
    assert_eq!(read_b_sa(false, (0, 0, 0), "%a;"), "ok true 0 0 0 ");
    assert_eq!(read_b_sa(true, (0, 0, 0), "%a;"), "ok false 0 0 0 ");
    // A doubling chain stops at the limit instead of reading 2^k declarations.
    let mut chain = String::from("<!ENTITY % a0 '<!ENTITY e \"x\">'>");
    for k in 1..40 {
        chain.push_str(&format!(
            "<!ENTITY % a{k} '&#37;a{};&#37;a{};'>",
            k - 1,
            k - 1
        ));
    }
    chain.push_str("%a39;");
    assert_eq!(read_b((100, 20, 1_000_000), &chain), "count");
}

use pruvo_xml_spec::interp::params::{ReadX, dtd_roots_x};

fn text(v: &[u32]) -> String {
    v.iter().map(|&c| char::from_u32(c).unwrap()).collect()
}

/// The `AttlistDecl`s of the DTD as read, each as (the DTD as read before it, the internal
/// subset's own declarations before it, whether it is in the internal subset itself, the
/// declaration); `None` when the reading fails.
fn roots(sa: bool, x: &str) -> Option<Vec<(String, String, bool, String)>> {
    let (r, rs, own) = dtd_roots_x(sa, &cps(x));
    match r {
        ReadX::Ok(o, _) => Some(
            rs.into_iter()
                .map(|(p, w, top, d)| (text(&o[..p]), text(&own[..w]), top, text(&d)))
                .collect(),
        ),
        _ => None,
    }
}

fn root(pre: &str, own: &str, top: bool, d: &str) -> (String, String, bool, String) {
    (pre.into(), own.into(), top, d.into())
}

/// Default values bind where their declaration is read (decision 0009).
#[test]
fn default_roots() {
    let e = "<!ENTITY e 'x'>";
    let a = "<!ATTLIST d a CDATA '&e;'>";
    assert_eq!(
        roots(false, &format!("{e}{a}<!ATTLIST d b CDATA 'y'>")),
        Some(vec![
            root(e, e, true, a),
            root(
                &format!("{e}{a}"),
                &format!("{e}{a}"),
                true,
                "<!ATTLIST d b CDATA 'y'>"
            ),
        ])
    );
    // A declaration in a parameter entity: read with a space on each side, not the subset's own.
    assert_eq!(
        roots(
            false,
            "<!ENTITY % p '<!ATTLIST d a CDATA \"&#38;e;\">'> %p;"
        ),
        Some(vec![root(
            "<!ENTITY % p '<!ATTLIST d a CDATA \"&#38;e;\">'>  ",
            "<!ENTITY % p '<!ATTLIST d a CDATA \"&#38;e;\">'> ",
            false,
            "<!ATTLIST d a CDATA \"&e;\">",
        )])
    );
    // After an unread reference, attribute-list declarations are not processed (§5.1), unless
    // the document is standalone.
    assert_eq!(roots(false, &format!("%u;{a}")), Some(vec![]));
    assert_eq!(
        roots(true, &format!("%u;{a}")),
        Some(vec![root("", "", true, a)])
    );
    assert_eq!(
        roots(false, "<!-- <!ATTLIST d a CDATA 'x'> -->"),
        Some(vec![])
    );
    assert_eq!(roots(false, ""), Some(vec![]));
    // No roots when the reading fails, even for a declaration read before the failure.
    assert_eq!(roots(false, "<!ENTITY % p '&#37;p;'> %p;"), None);
    let (r, rs, _) = dtd_roots_x(
        false,
        &cps("<!ENTITY % p '<!ATTLIST d a CDATA \"x\">&#37;p;'>%p;"),
    );
    assert!(matches!(r, ReadX::Fail(_)) && rs.is_empty());
}

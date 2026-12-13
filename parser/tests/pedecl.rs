//! Taking apart an internal parameter-entity declaration (`pedecl::pe_decl_parts`), on
//! hand-picked declarations.

use pruvo_parser::pedecl::pe_decl_parts;

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

#[test]
fn parts() {
    for (s, want) in [
        ("<!ENTITY % p 'a&#37;b'>", Some(("p", "a%b"))),
        ("<!ENTITY  %\tname \"x\"  >", Some(("name", "x"))),
        ("<!ENTITY % p ''>", Some(("p", ""))),
        ("<!ENTITY % p '&amp;'>", Some(("p", "&amp;"))),
        ("<!ENTITY p 'x'>", None),
        ("<!ENTITY %p 'x'>", None),
        ("<!ENTITY % p SYSTEM 'u'>", None),
        ("<!ENTITY % p 'x'> ", None),
        ("<!ENTITY % p 'x'", None),
        ("<!ENTITY % p '&#0;'>", None),
        ("<!ENTITY % p 'a&'>", None),
        ("<!ELEMENT p ANY>", None),
        ("<!ENTITY % 1p 'x'>", None),
    ] {
        let v = u(&format!("[{s}]"));
        let (got, _) = pe_decl_parts(&v, 1, v.len() - 1);
        let got = got.map(|(a, b, r)| {
            (
                v[a..b]
                    .iter()
                    .map(|&c| char::from_u32(c).unwrap())
                    .collect::<String>(),
                r.iter()
                    .map(|&c| char::from_u32(c).unwrap())
                    .collect::<String>(),
            )
        });
        let want = want.map(|(n, r)| (n.to_string(), r.to_string()));
        assert_eq!(got, want, "declaration {s}");
    }
}

/// The name of any parameter-entity declaration (`pedecl::pe_decl_name`).
#[test]
fn names() {
    use pruvo_parser::pedecl::pe_decl_name;
    for (s, want) in [
        ("<!ENTITY % p 'x'>", Some("p")),
        ("<!ENTITY % ext SYSTEM 'u'>", Some("ext")),
        ("<!ENTITY % pub PUBLIC 'id' 'u' >", Some("pub")),
        ("<!ENTITY % bad '&#0;'>", Some("bad")),
        ("<!ENTITY g 'x'>", None),
        ("<!ENTITY % p SYSTEM 'u' NDATA n>", None),
        ("<!ENTITY % p 'x'> ", None),
        ("<!ATTLIST a b CDATA #IMPLIED>", None),
    ] {
        let v = u(&format!("[{s}]"));
        let (got, _) = pe_decl_name(&v, 1, v.len() - 1);
        let got = got.map(|(a, b)| {
            v[a..b]
                .iter()
                .map(|&c| char::from_u32(c).unwrap())
                .collect::<String>()
        });
        assert_eq!(got.as_deref(), want, "declaration {s}");
    }
}

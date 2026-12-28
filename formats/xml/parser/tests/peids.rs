//! Numbering the parameter-entity names of the declaration tree (`peids::pe_ids`).

use pruvo_parser::dtree::build_tree;
use pruvo_parser::peids::pe_ids;

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

#[test]
fn ids() {
    let x = u(
        "<!ENTITY % a '&#37;b; <!ENTITY &#37; b \"x\">'> %a; <!ENTITY % b SYSTEM 'u'> %b; %c; <!ENTITY g 'y'> <!-- %a; -->",
    );
    let (texts, infos, _, _) = build_tree(&x);
    let (ids, count, _) = pe_ids(&texts, &infos, vstd::prelude::Ghost::assume_new());
    // The names in order of appearance, with their numbers.
    let mut seen: Vec<(String, usize)> = Vec::new();
    for (k, inf) in infos.iter().enumerate() {
        for (q, it) in inf.items.iter().enumerate() {
            if let Some(id) = ids[k][q] {
                let t = &texts[k][it.start..it.end];
                let s: String = t.iter().map(|&c| char::from_u32(c).unwrap()).collect();
                seen.push((s, id));
            }
        }
    }
    let names: Vec<&str> = seen.iter().map(|(s, _)| s.as_str()).collect();
    assert_eq!(
        names,
        vec![
            "<!ENTITY % a '&#37;b; <!ENTITY &#37; b \"x\">'>",
            "%a;",
            "<!ENTITY % b SYSTEM 'u'>",
            "%b;",
            "%c;",
            "%b;",
            "<!ENTITY % b \"x\">"
        ]
    );
    let id = |i: usize| seen[i].1;
    assert_eq!(id(0), id(1));
    assert_eq!(id(2), id(3));
    assert_eq!(id(2), id(5));
    assert_eq!(id(2), id(6));
    assert_ne!(id(0), id(2));
    assert_ne!(id(4), id(0));
    assert_ne!(id(4), id(2));
    assert_eq!(count, 3);
}

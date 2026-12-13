//! The declaration tree (`dtree::build_tree`) on hand-picked internal subsets: the nodes' texts,
//! and the links from each internal parameter-entity declaration to its replacement text.

use pruvo_parser::dtree::build_tree;

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

fn s(v: &[u32]) -> String {
    v.iter().map(|&c| char::from_u32(c).unwrap()).collect()
}

#[test]
fn tree() {
    let x = u(
        "<!ENTITY % a '<!ENTITY &#37; b \"<!ENTITY c &#39;x&#39;>\">'> %a; <!ENTITY % d SYSTEM 'u'> <!ENTITY % e ''>",
    );
    let (texts, infos, _, _) = build_tree(&x);
    let got: Vec<String> = texts.iter().map(|t| s(t)).collect();
    assert_eq!(
        got,
        vec![
            s(&x),
            "<!ENTITY % b \"<!ENTITY c 'x'>\">".to_string(),
            String::new(),
            "<!ENTITY c 'x'>".to_string(),
        ]
    );
    assert_eq!(infos.len(), 4);
    let names: Vec<(usize, String, usize)> = infos
        .iter()
        .enumerate()
        .flat_map(|(k, inf)| {
            let t = &texts[k];
            inf.links
                .iter()
                .flatten()
                .map(move |l| (k, s(&t[l.name_start..l.name_end]), l.node))
                .collect::<Vec<_>>()
        })
        .collect();
    assert_eq!(
        names,
        vec![
            (0, "a".to_string(), 1),
            (0, "e".to_string(), 2),
            (1, "b".to_string(), 3)
        ]
    );
    assert!(infos.iter().all(|i| i.ok));
}

#[test]
fn not_in_grammar() {
    let x = u("<!ENTITY % a '<!ENTITY &#37; b \"x\">'> <!ENTITY c %a;>");
    let (texts, infos, _, _) = build_tree(&x);
    assert_eq!(texts.len(), 1);
    assert!(!infos[0].ok);
    assert!(infos[0].items.is_empty());
}

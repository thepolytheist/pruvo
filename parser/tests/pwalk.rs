//! The tree walk (`pwalk::tree_walk`) on hand-picked document elements with no DTD: the events
//! of the element node they read as, text merged, character and predefined references read.

use pruvo_parser::badnames::Names;
use pruvo_parser::element::rec_element;
use pruvo_parser::getab::GeTab;
use pruvo_parser::pframe::rt_texts;
use pruvo_parser::pstep::Tabs;
use pruvo_parser::pwalk::tree_walk;
use pruvo_spec::interp::build::EventX;
use vstd::prelude::Ghost;

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

fn s(v: &[u32]) -> String {
    v.iter().map(|&c| char::from_u32(c).unwrap()).collect()
}

fn empty_tabs() -> Tabs {
    Tabs {
        o: Vec::new(),
        tg: Vec::new(),
        tge: Vec::new(),
        dg: Vec::new(),
        dge: Vec::new(),
        vals: Vec::new(),
        ord: Vec::new(),
        nl: Names {
            u: Vec::new(),
            v: Vec::new(),
            s: Vec::new(),
        },
        ids: Vec::new(),
        g: GeTab {
            gk: Vec::new(),
            gq: Vec::new(),
            gnm: Ghost::assume_new(),
        },
        rts: Vec::new(),
        // The document's lookups, none made: the walk looks each reference up.
        lks: vec![Vec::new()],
    }
}

/// The events the walk gives for the document element `doc`, written out, or `None`.
fn walk(doc: &str) -> Option<Vec<String>> {
    let t = u(doc);
    let (end, evs, atts, _) = rec_element(&t, 0);
    assert_eq!(end, Some(t.len()), "not an element: {doc}");
    let tb = empty_tabs();
    let (rw, _) = rt_texts(&tb.rts);
    let (w, _, _, _) = tree_walk(
        &t,
        &evs,
        &atts,
        &rw,
        &tb,
        1,
        Ghost::assume_new(),
        Ghost::assume_new(),
        Ghost::assume_new(),
        Ghost::assume_new(),
    );
    let (out, _) = w.out?;
    Some(
        out.iter()
            .map(|e| match e {
                EventX::Start(n, a) => {
                    let atts: Vec<String> = a
                        .iter()
                        .map(|(an, av, sp)| {
                            format!("{}={}{}", s(an), s(av), if *sp { "" } else { "*" })
                        })
                        .collect();
                    format!(
                        "<{}{}>",
                        s(n),
                        atts.iter().map(|x| format!(" {x}")).collect::<String>()
                    )
                }
                EventX::End => "</>".to_string(),
                EventX::Text(x) => format!("T:{}", s(x)),
                EventX::Comment(x) => format!("C:{}", s(x)),
                EventX::Pi(tg, c) => format!("P:{}:{}", s(tg), s(c)),
            })
            .collect(),
    )
}

#[test]
fn empty_element() {
    assert_eq!(walk("<a/>"), Some(vec!["<a>".into(), "</>".into()]));
    assert_eq!(
        walk("<a x='1' y=\"2\"/>"),
        Some(vec!["<a x=1 y=2>".into(), "</>".into()])
    );
}

#[test]
fn leaves_and_text() {
    assert_eq!(
        walk("<a>t&amp;<b/>&#65;&#x42;<!--c--><?p  d e?><![CDATA[<f>]]>g</a>"),
        Some(vec![
            "<a>".into(),
            "T:t&".into(),
            "<b>".into(),
            "</>".into(),
            "T:AB".into(),
            "C:c".into(),
            "P:p:d e".into(),
            "T:<f>g".into(),
            "</>".into(),
        ])
    );
}

#[test]
fn nesting() {
    assert_eq!(
        walk("<a><b>x<c/>y</b><b></b></a>"),
        Some(vec![
            "<a>".into(),
            "<b>".into(),
            "T:x".into(),
            "<c>".into(),
            "</>".into(),
            "T:y".into(),
            "</>".into(),
            "<b>".into(),
            "</>".into(),
            "</>".into(),
        ])
    );
}

#[test]
fn attribute_values() {
    // A referenced tab stays; a literal line end becomes a space (§3.3.3).
    assert_eq!(
        walk("<a x='&lt;&#9;\ny'/>"),
        Some(vec!["<a x=<\t y>".into(), "</>".into()])
    );
}

#[test]
fn nothing_read() {
    // An undeclared entity, a character reference to no legal character.
    assert_eq!(walk("<a>&b;</a>"), None);
    assert_eq!(walk("<a>&#0;</a>"), None);
}

//! The index of a list of names (`nameidx`) finds what the binary search finds, whether the index
//! guesses right, guesses wrong because two names share a place, or is not there.

use pruvo_parser::atts::Att;
use pruvo_parser::badnames::sort_list;
use pruvo_parser::entdecl::find_pos;
use pruvo_parser::nameidx::{find_name, index_of};

#[test]
fn finds_what_the_search_finds() {
    // The names that end alike share a place, since only the last three characters count.
    let mut names: Vec<String> = (0..200).map(|i| format!("e{i}")).collect();
    names.extend((0..20).map(|i| format!("{}same", (b'a' + i) as char)));
    names.extend(["x".into(), "yz".into(), "\u{1F600}".into()]);
    for count in [0, 1, 15, 16, names.len()] {
        let (mut u, mut v) = (Vec::new(), Vec::new());
        for n in &names[..count] {
            let start = u.len();
            u.extend(n.chars().map(|c| c as u32));
            let end = u.len();
            v.push(Att {
                start,
                name_end: end,
                end,
            });
        }
        let (mut nl, _) = sort_list(u, v);
        let (h, _) = index_of(&nl);
        assert_eq!(h.is_empty(), count < 16);
        nl.h = h;
        let missing = ["", "amp", "e200", "zsame", "e"].map(String::from);
        for n in names.iter().chain(&missing) {
            let t: Vec<u32> = n.chars().map(|c| c as u32).collect();
            let want = find_pos(&nl.u, &nl.v, &nl.s, &t, 0, t.len()).0;
            assert_eq!(find_name(&nl, &t, 0, t.len()).0, want, "{n} among {count}");
            assert_eq!(want.is_some(), names[..count].contains(n));
        }
    }
}

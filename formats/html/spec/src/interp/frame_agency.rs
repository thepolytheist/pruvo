//! [`super::frame`] for the adoption agency algorithm, and for the templates that patch the tree.

#[cfg(verus_only)]
use super::frame::*;
#[cfg(verus_only)]
use super::frame_build::*;
#[cfg(verus_only)]
use super::frame_select::*;
#[cfg(verus_only)]
use super::grown_adopt::{after_block, in_list, lemma_replace_broken};
#[cfg(verus_only)]
use crate::adoption::*;
#[cfg(verus_only)]
use crate::builder::*;
#[cfg(verus_only)]
use crate::foreign::*;
#[cfg(verus_only)]
use crate::interp::compose::{hides, only_compose};
#[cfg(verus_only)]
use crate::patch::*;
#[cfg(verus_only)]
use crate::select::*;
#[cfg(verus_only)]
use crate::tokenizer::{State, Tag, Token};
#[cfg(verus_only)]
use crate::tree::*;
#[cfg(verus_only)]
use crate::tree_errors::Kind;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

/// The same for a function that puts operations together: what these do is left out.
macro_rules! mode {
    ($st:ident, $al:ident, $li:ident, $f:ident(b $(, $a:ident: $t:ty)*), hide[$($h:path),*], steady[$($g:path),*], alike[$($k:path),*]) => {
        verus! {
        #[verifier::rlimit(60)]
        #[verifier::spinoff_prover]
        pub broadcast proof fn $st(b: Builder, $($a: $t),*)
            ensures
                steady(b, #[trigger] $f(b, $($a),*)),
        {
            hides!($($h),*);
            only_compose!();
            $(broadcast use $g;)*
        }

        #[verifier::rlimit(60)]
        #[verifier::spinoff_prover]
        proof fn $al(b: Builder, c: Builder, $($a: $t),*)
            requires
                same(b, c),
            ensures
                like($f(b, $($a),*), $f(c, $($a),*)),
        {
            hides!($($h),*);
            only_compose!();
            $(broadcast use $g;)*
            $(broadcast use $k;)*
            assert(like(b, c));
        }

        pub broadcast proof fn $li(b: Builder, c: Builder, $($a: $t),*)
            ensures
                #[trigger] like(b, c) ==> like(#[trigger] $f(b, $($a),*), #[trigger] $f(c, $($a),*)),
        {
            hide($f);
            $st(b, $($a),*);
            $st(c, $($a),*);
            if same(b, c) {
                $al(b, c, $($a),*);
            }
        }
        }
    };
}

/// Only that it makes the tree no smaller.
macro_rules! steady_only {
    ($st:ident, $f:ident(b $(, $a:ident: $t:ty)*), hide[$($h:path),*], steady[$($g:path),*]) => {
        verus! {
        #[verifier::rlimit(60)]
        #[verifier::spinoff_prover]
        pub broadcast proof fn $st(b: Builder, $($a: $t),*)
            ensures
                steady(b, #[trigger] $f(b, $($a),*)),
        {
            hides!($($h),*);
            only_compose!();
            $(broadcast use $g;)*
        }
        }
    };
}

pub(crate) use mode;
pub(crate) use steady_only;

verus! {

pub broadcast group ops_steady {
    st_fail,
    st_switch,
    st_switch_for_now,
    st_switch_tokenizer,
    st_reprocess,
    st_stop,
    st_frameset_not_ok,
    st_acknowledge,
    st_error,
    st_error_if,
    st_unexpected_in_foreign,
    st_unexpected,
    st_push,
    st_expect_current,
    st_push_template_mode,
    st_pop,
    st_pop_template_mode,
    st_insert,
    st_insert_marker,
    st_push_formatting,
    st_forget,
    st_reset_mode,
    st_clear_formatting,
    st_checkpoint,
    st_insert_node,
    st_remove_node,
    st_children_removed,
    st_close,
    st_pop_the,
    st_pop_until,
    st_pop_to,
    st_clear_back_to,
    st_pop_while,
    st_implied_end_tags,
    st_close_element,
    st_close_p,
    st_close_p_in_scope,
    st_close_template,
    st_create_element,
    st_insert_element,
    st_create_html,
    st_insert_html,
    st_insert_bare,
    st_insert_void,
    st_insert_foreign,
    st_insert_character,
    st_insert_misc,
    st_insert_misc_here,
    st_insert_misc_in_document,
    st_insert_text_element,
    st_reopen,
    st_reconstruct,
    sz_remove_between,
    sz_take_children,
    sz_add_attributes,
}

pub broadcast group ops_alike {
    li_fail,
    li_switch,
    li_switch_for_now,
    li_switch_tokenizer,
    li_reprocess,
    li_stop,
    li_frameset_not_ok,
    li_acknowledge,
    li_error,
    li_error_if,
    li_unexpected_in_foreign,
    li_unexpected,
    li_push,
    li_expect_current,
    li_push_template_mode,
    li_pop,
    li_pop_template_mode,
    li_insert,
    li_insert_marker,
    li_push_formatting,
    li_forget,
    li_reset_mode,
    li_clear_formatting,
    li_checkpoint,
    li_insert_node,
    li_remove_node,
    li_children_removed,
    li_close,
    li_pop_the,
    li_pop_until,
    li_pop_to,
    li_clear_back_to,
    li_pop_while,
    li_implied_end_tags,
    li_close_element,
    li_close_p,
    li_close_p_in_scope,
    li_close_template,
    li_create_element,
    li_insert_element,
    li_create_html,
    li_insert_html,
    li_insert_bare,
    li_insert_void,
    li_insert_foreign,
    li_insert_character,
    li_insert_misc,
    li_insert_misc_here,
    li_insert_misc_in_document,
    li_insert_text_element,
    li_reopen,
    li_reconstruct,
}

} // verus!

// The adoption agency algorithm.

verus! {

#[verifier::spinoff_prover]
pub broadcast proof fn st_any_other_end_tag_from(b: Builder, tag: Tag, n: nat)
    ensures
        steady(b, #[trigger] any_other_end_tag_from(b, tag, n)),
    decreases n,
{
    only_compose!();
    broadcast use {ops_steady};
    if 0 < n <= b.open.len() {
        st_any_other_end_tag_from(b, tag, (n - 1) as nat);
    }
}

#[verifier::spinoff_prover]
pub broadcast proof fn li_any_other_end_tag_from(b: Builder, c: Builder, tag: Tag, n: nat)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] any_other_end_tag_from(b, tag, n), #[trigger] any_other_end_tag_from(c, tag, n)),
    decreases n,
{
    only_compose!();
    broadcast use {reads, ops_steady, ops_alike};
    st_any_other_end_tag_from(b, tag, n);
    st_any_other_end_tag_from(c, tag, n);
    if same(b, c) && 0 < n <= b.open.len() {
        li_any_other_end_tag_from(b, c, tag, (n - 1) as nat);
    }
}

} // verus!

mode!(
    st_any_other_end_tag,
    al_any_other_end_tag,
    li_any_other_end_tag,
    any_other_end_tag(b, tag: Tag),
    hide[crate::adoption::any_other_end_tag_from],
    steady[st_any_other_end_tag_from],
    alike[li_any_other_end_tag_from]
);
mode!(
    st_create_again,
    al_create_again,
    li_create_again,
    create_again(b, id: nat),
    hide[],
    steady[st_create_element, st_fail],
    alike[li_create_element, li_fail]
);
mode!(
    st_place_last_node,
    al_place_last_node,
    li_place_last_node,
    place_last_node(b, last_node: nat, common_ancestor: nat),
    hide[],
    steady[st_fail, st_remove_node, st_insert_node],
    alike[re_place_for, li_fail, li_remove_node, li_insert_node]
);

verus! {

proof fn lemma_forget_open(b: Builder, id: nat)
    ensures
        b.forget(id).open == b.open,
        b.forget(id).nodes == b.nodes,
{
}

/// The inner loop: what it keeps besides the builder is the same too.
#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn st_inner_loop(s: Inner, j: nat, counter: nat, fe: nat)
    ensures
        steady(s.b, inner_loop(s, j, counter, fe).b),
    decreases j,
{
    hides!(crate::adoption::create_again);
    only_compose!();
    broadcast use {ops_steady, st_create_again};
    if 0 < j <= s.b.open.len() {
        let i = (j - 1) as nat;
        let node = s.b.open[i as int];
        lemma_forget_open(s.b, node);
        let b = if counter + 1 > 3 {
            s.b.forget(node)
        } else {
            s.b
        };
        match entry_of(b.formatting, b.formatting.len(), node) {
            None => st_inner_loop(Inner { b: b.close(node), ..s }, i, counter + 1, fe),
            Some(k) => {
                let d = turned(b, i, k, s.last_node);
                st_inner_loop(Inner { b: d, last_node: b.nodes.at.len(), bookmark: marked(s, b) }, i, counter + 1, fe);
            },
        }
    }
}

/// The builder after one turn that makes a new element.
spec fn turned(b: Builder, i: nat, k: nat, last: nat) -> Builder {
    let new = b.nodes.at.len();
    let c = create_again(b, b.open[i as int]);
    Builder {
        formatting: c.formatting.update(k as int, Entry::Element(new)),
        open: c.open.update(i as int, new),
        ..c
    }.remove_node(last).insert_node(last, Location { parent: new, before: None })
}

spec fn marked(s: Inner, b: Builder) -> Option<nat> {
    match s.bookmark {
        None => Some(b.nodes.at.len()),
        moved => moved,
    }
}

/// One turn.
spec fn next_inner(s: Inner, j: nat, counter: nat) -> Inner {
    let i = (j - 1) as nat;
    let node = s.b.open[i as int];
    let b = if counter + 1 > 3 {
        s.b.forget(node)
    } else {
        s.b
    };
    match entry_of(b.formatting, b.formatting.len(), node) {
        None => Inner { b: b.close(node), ..s },
        Some(k) => Inner { b: turned(b, i, k, s.last_node), last_node: b.nodes.at.len(), bookmark: marked(s, b) },
    }
}

proof fn lemma_next_inner(s: Inner, j: nat, counter: nat, fe: nat)
    requires
        0 < j <= s.b.open.len(),
        s.b.open[j - 1] != fe,
    ensures
        inner_loop(s, j, counter, fe) == inner_loop(next_inner(s, j, counter), (j - 1) as nat, counter + 1, fe),
{
    hides!(crate::adoption::create_again);
    lemma_forget_open(s.b, s.b.open[j - 1]);
}

/// The new element takes the place of the one that it was made for.
spec fn retopped(c: Builder, i: nat, k: nat, new: nat) -> Builder {
    Builder {
        formatting: c.formatting.update(k as int, Entry::Element(new)),
        open: c.open.update(i as int, new),
        ..c
    }
}

proof fn li_retopped(b: Builder, c: Builder, i: nat, k: nat, new: nat)
    requires
        like(b, c),
    ensures
        like(retopped(b, i, k, new), retopped(c, i, k, new)),
{
}

proof fn li_turned(b: Builder, c: Builder, i: nat, k: nat, last: nat)
    requires
        like(b, c),
        b.nodes.at.len() == c.nodes.at.len(),
        b.open[i as int] == c.open[i as int],
    ensures
        like(turned(b, i, k, last), turned(c, i, k, last)),
{
    hides!(crate::adoption::create_again, retopped, like);
    let new = b.nodes.at.len();
    let id = b.open[i as int];
    li_create_again(b, c, id);
    let (d, e) = (create_again(b, id), create_again(c, id));
    li_retopped(d, e, i, k, new);
    let (d, e) = (retopped(d, i, k, new), retopped(e, i, k, new));
    li_remove_node(d, e, last);
    let (d, e) = (d.remove_node(last), e.remove_node(last));
    let l = Location { parent: new, before: None };
    li_insert_node(d, e, last, l);
    assert(turned(b, i, k, last) == d.insert_node(last, l)) by {
        reveal(retopped);
    }
    assert(turned(c, i, k, last) == e.insert_node(last, l)) by {
        reveal(retopped);
    }
}

#[verifier::rlimit(40)]
proof fn li_next_inner(s: Inner, r: Inner, j: nat, counter: nat)
    requires
        same(s.b, r.b),
        s.last_node == r.last_node,
        s.bookmark == r.bookmark,
        0 < j <= s.b.open.len(),
    ensures
        ({
            let (x, y) = (next_inner(s, j, counter), next_inner(r, j, counter));
            like(x.b, y.b) && x.last_node == y.last_node && x.bookmark == y.bookmark
        }),
{
    hides!(crate::adoption::create_again, turned, crate::builder::Builder::close);
    only_compose!();
    let node = s.b.open[j - 1];
    lemma_forget_open(s.b, node);
    lemma_forget_open(r.b, node);
    sm_forget(s.b, r.b, node);
    let (b, c) = if counter + 1 > 3 {
        (s.b.forget(node), r.b.forget(node))
    } else {
        (s.b, r.b)
    };
    match entry_of(b.formatting, b.formatting.len(), node) {
        None => li_close(b, c, node),
        Some(k) => {
            crate::interp::stack::lemma_entry_of(b.formatting, b.formatting.len(), node);
            li_turned(b, c, (j - 1) as nat, k, s.last_node);
        },
    }
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn li_inner_loop(s: Inner, r: Inner, j: nat, counter: nat, fe: nat)
    requires
        same(s.b, r.b),
        s.last_node == r.last_node,
        s.bookmark == r.bookmark,
    ensures
        ({
            let (x, y) = (inner_loop(s, j, counter, fe), inner_loop(r, j, counter, fe));
            &&& like(x.b, y.b)
            &&& same(x.b, y.b) ==> x.last_node == y.last_node && x.bookmark == y.bookmark
        }) || ({
            let (x, y) = (inner_loop(s, j, counter, fe), inner_loop(r, j, counter, fe));
            x.b.most <= y.b.most && x.b.nodes.size > x.b.most && y.b.nodes.size > x.b.most
        }),
    decreases j,
{
    hides!(crate::adoption::create_again, turned);
    st_inner_loop(s, j, counter, fe);
    st_inner_loop(r, j, counter, fe);
    if 0 < j <= s.b.open.len() && s.b.open[j - 1] != fe {
        let (x, y) = (next_inner(s, j, counter), next_inner(r, j, counter));
        lemma_next_inner(s, j, counter, fe);
        lemma_next_inner(r, j, counter, fe);
        li_next_inner(s, r, j, counter);
        let i = (j - 1) as nat;
        st_inner_loop(x, i, counter + 1, fe);
        st_inner_loop(y, i, counter + 1, fe);
        if same(x.b, y.b) {
            li_inner_loop(x, y, i, counter + 1, fe);
        }
    }
}

proof fn sm_forget(b: Builder, c: Builder, id: nat)
    requires
        same(b, c),
    ensures
        same(b.forget(id), c.forget(id)),
{
}

} // verus!

verus! {

/// `replace_formatting_element`, up to the stack.
#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub broadcast proof fn st_in_list(b: Builder, fe: nat, bookmark: Option<nat>)
    ensures
        steady(b, #[trigger] in_list(b, fe, bookmark)),
{
    hides!(crate::adoption::create_again, crate::builder::entry_of);
    only_compose!();
    broadcast use {ops_steady, st_create_again};
}

/// The list after the element was made again, in `x`.
spec fn listed_anew(x: Builder, new: nat, fe: nat, bookmark: Option<nat>) -> Builder {
    match entry_of(x.formatting, x.formatting.len(), fe) {
        None => x.fail(),
        Some(i) => match bookmark {
            None => Builder { formatting: x.formatting.update(i as int, Entry::Element(new)), ..x },
            Some(m) => match entry_of(x.formatting, x.formatting.len(), m) {
                None => x.fail(),
                Some(k) => Builder { formatting: x.formatting.insert(k as int + 1, Entry::Element(new)), ..x }.forget(fe),
            },
        },
    }
}

proof fn lemma_in_list(b: Builder, fe: nat, bookmark: Option<nat>)
    ensures
        in_list(b, fe, bookmark) == listed_anew(create_again(b, fe), b.nodes.at.len(), fe, bookmark),
{
    hides!(crate::adoption::create_again, crate::builder::entry_of, crate::builder::Builder::forget);
}

proof fn li_listed_anew(x: Builder, y: Builder, new: nat, fe: nat, bookmark: Option<nat>)
    requires
        like(x, y),
    ensures
        like(listed_anew(x, new, fe, bookmark), listed_anew(y, new, fe, bookmark)),
{
    hides!(crate::builder::entry_of);
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub broadcast proof fn li_in_list(b: Builder, c: Builder, fe: nat, bookmark: Option<nat>)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] in_list(b, fe, bookmark), #[trigger] in_list(c, fe, bookmark)),
{
    hides!(crate::adoption::create_again, crate::interp::grown_adopt::in_list, listed_anew);
    st_in_list(b, fe, bookmark);
    st_in_list(c, fe, bookmark);
    if same(b, c) {
        li_create_again(b, c, fe);
        lemma_in_list(b, fe, bookmark);
        lemma_in_list(c, fe, bookmark);
        li_listed_anew(create_again(b, fe), create_again(c, fe), b.nodes.at.len(), fe, bookmark);
    }
}

/// The rest of it, once the element has left the stack.
spec fn in_block(h: Builder, new: nat, block: nat) -> Builder {
    match open_at(h.open, h.open.len(), block) {
        None => h.fail(),
        Some(i) => Builder {
            open: h.open.insert(i as int + 1, new),
            nodes: h.nodes.take_children(block, new),
            ..h.children_removed(block, 0, h.nodes.children(block).len())
        }.insert_node(new, Location { parent: block, before: None }),
    }
}

proof fn st_in_block(h: Builder, new: nat, block: nat)
    ensures
        steady(h, in_block(h, new, block)),
{
    broadcast use {st_children_removed, st_insert_node, sz_take_children};
}

proof fn li_in_block(h: Builder, r: Builder, new: nat, block: nat)
    requires
        like(h, r),
    ensures
        like(in_block(h, new, block), in_block(r, new, block)),
{
    st_in_block(h, new, block);
    st_in_block(r, new, block);
    if same(h, r) {
        sm_children_removed(h, r, block, 0, h.nodes.children(block).len());
        if let Some(i) = open_at(h.open, h.open.len(), block) {
            let c = Builder {
                open: h.open.insert(i as int + 1, new),
                nodes: h.nodes.take_children(block, new),
                ..h.children_removed(block, 0, h.nodes.children(block).len())
            };
            let d = Builder {
                open: r.open.insert(i as int + 1, new),
                nodes: r.nodes.take_children(block, new),
                ..r.children_removed(block, 0, r.nodes.children(block).len())
            };
            assert(like(c, d));
            li_insert_node(c, d, new, Location { parent: block, before: None });
        }
    }
}

pub broadcast proof fn st_replace_formatting_element(b: Builder, fe: nat, block: nat, bookmark: Option<nat>)
    ensures
        steady(b, #[trigger] replace_formatting_element(b, fe, block, bookmark)),
{
    hides!(crate::adoption::replace_formatting_element, crate::builder::Builder::close, crate::interp::grown_adopt::in_list);
    lemma_replace_broken(b, fe, block, bookmark);
    st_in_list(b, fe, bookmark);
    let f = in_list(b, fe, bookmark);
    st_close(f, fe);
    st_in_block(f.close(fe), b.nodes.at.len(), block);
}

pub broadcast proof fn li_replace_formatting_element(b: Builder, c: Builder, fe: nat, block: nat, bookmark: Option<nat>)
    ensures
        #[trigger] like(b, c) ==> like(
            #[trigger] replace_formatting_element(b, fe, block, bookmark),
            #[trigger] replace_formatting_element(c, fe, block, bookmark),
        ),
{
    hides!(crate::adoption::replace_formatting_element, crate::builder::Builder::close, crate::interp::grown_adopt::in_list);
    st_replace_formatting_element(b, fe, block, bookmark);
    st_replace_formatting_element(c, fe, block, bookmark);
    if same(b, c) {
        lemma_replace_broken(b, fe, block, bookmark);
        lemma_replace_broken(c, fe, block, bookmark);
        li_in_list(b, c, fe, bookmark);
        let (f, g) = (in_list(b, fe, bookmark), in_list(c, fe, bookmark));
        li_close(f, g, fe);
        li_in_block(f.close(fe), g.close(fe), b.nodes.at.len(), block);
    }
}

} // verus!

verus! {

/// One turn of the outer loop, from the furthest block on.
spec fn outer_turn(b: Builder, i: nat, j: nat, fe: nat) -> Builder {
    let block = b.open[j as int];
    let s = inner_loop(Inner { b, last_node: block, bookmark: None }, j, 0, fe);
    replace_formatting_element(place_last_node(s.b, s.last_node, b.open[i - 1]), fe, block, s.bookmark)
}

proof fn st_outer_turn(b: Builder, i: nat, j: nat, fe: nat)
    ensures
        steady(b, outer_turn(b, i, j, fe)),
{
    hides!(crate::adoption::inner_loop, crate::adoption::place_last_node, crate::adoption::replace_formatting_element);
    broadcast use {st_place_last_node, st_replace_formatting_element};
    st_inner_loop(Inner { b, last_node: b.open[j as int], bookmark: None }, j, 0, fe);
}

proof fn li_outer_turn(b: Builder, c: Builder, i: nat, j: nat, fe: nat)
    requires
        same(b, c),
    ensures
        like(outer_turn(b, i, j, fe), outer_turn(c, i, j, fe)),
{
    hides!(crate::adoption::inner_loop, crate::adoption::place_last_node, crate::adoption::replace_formatting_element);
    broadcast use {st_place_last_node, st_replace_formatting_element, li_place_last_node, li_replace_formatting_element};
    let block = b.open[j as int];
    li_inner_loop(Inner { b, last_node: block, bookmark: None }, Inner { b: c, last_node: block, bookmark: None }, j, 0, fe);
}

#[verifier::spinoff_prover]
pub broadcast proof fn st_outer_loop(b: Builder, tag: Tag, n: nat)
    ensures
        steady(b, #[trigger] outer_loop(b, tag, n)),
    decreases n,
{
    hides!(crate::adoption::inner_loop, crate::adoption::place_last_node, crate::adoption::replace_formatting_element, crate::adoption::any_other_end_tag);
    only_compose!();
    broadcast use {ops_steady, st_any_other_end_tag};
    if n > 0 {
        if let Some(fe) = b.formatting_named(b.formatting.len(), tag.name) {
            if let Some(i) = open_at(b.open, b.open.len(), fe) {
                let d = b.error_if(i + 1 != b.open.len(), Kind::ElementNotClosed);
                if let Some(j) = furthest_block(d, i + 1) {
                    st_outer_turn(d, i, j, fe);
                    st_outer_loop(outer_turn(d, i, j, fe), tag, (n - 1) as nat);
                }
            }
        }
    }
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub broadcast proof fn li_outer_loop(b: Builder, c: Builder, tag: Tag, n: nat)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] outer_loop(b, tag, n), #[trigger] outer_loop(c, tag, n)),
    decreases n,
{
    hides!(crate::adoption::inner_loop, crate::adoption::place_last_node, crate::adoption::replace_formatting_element, crate::adoption::any_other_end_tag);
    only_compose!();
    broadcast use {reads, ops_steady, ops_alike, st_any_other_end_tag, li_any_other_end_tag};
    st_outer_loop(b, tag, n);
    st_outer_loop(c, tag, n);
    if n > 0 && same(b, c) {
        if let Some(fe) = b.formatting_named(b.formatting.len(), tag.name) {
            if let Some(i) = open_at(b.open, b.open.len(), fe) {
                let e = i + 1 != b.open.len();
                let (x, y) = (b.error_if(e, Kind::ElementNotClosed), c.error_if(e, Kind::ElementNotClosed));
                sm_error_if(b, c, e, Kind::ElementNotClosed);
                if let Some(j) = furthest_block(x, i + 1) {
                    li_outer_turn(x, y, i, j, fe);
                    li_outer_loop(outer_turn(x, i, j, fe), outer_turn(y, i, j, fe), tag, (n - 1) as nat);
                }
            }
        }
    }
}

proof fn sm_error_if(b: Builder, c: Builder, e: bool, kind: Kind)
    requires
        same(b, c),
    ensures
        same(b.error_if(e, kind), c.error_if(e, kind)),
{
}

} // verus!

mode!(
    st_adoption_agency,
    al_adoption_agency,
    li_adoption_agency,
    adoption_agency(b, tag: Tag),
    hide[crate::adoption::outer_loop],
    steady[st_pop, st_outer_loop],
    alike[re_current_is, li_pop, li_outer_loop]
);

// Patching.

verus! {

pub broadcast proof fn st_clear_range(b: Builder, p: nat, start: nat, end: Option<nat>)
    ensures
        steady(b, #[trigger] clear_range(b, p, start, end)),
{
    broadcast use {st_children_removed, sz_remove_between};
}

pub broadcast proof fn st_prepare_patch(b: Builder, template: nat, scope: nat, name: Seq<u32>)
    ensures
        (#[trigger] prepare_patch(b, template, scope, name)) matches Some(d) ==> steady(b, d),
{
    hides!(crate::patch::clear_range);
    only_compose!();
    broadcast use {ops_steady, st_clear_range};
}

/// Patching copies nothing.
#[verifier::rlimit(100)]
#[verifier::spinoff_prover]
pub broadcast proof fn sm_prepare_patch(b: Builder, c: Builder, template: nat, scope: nat, name: Seq<u32>)
    ensures
        #[trigger] same(b, c) ==> match (#[trigger] prepare_patch(b, template, scope, name), #[trigger] prepare_patch(c, template, scope, name)) {
            (Some(d), Some(e)) => same(d, e) && like(d, e),
            (None, None) => true,
            _ => false,
        },
{
    hides!(
        crate::patch::clear_range,
        crate::patch::patch_target,
        crate::patch::marker_end,
        crate::patch::refuses_patch,
        crate::patch::context_namespace,
        crate::tree::Nodes::first_marker,
        crate::builder::Builder::pop_template_mode,
        crate::builder::Builder::push_template_mode,
        crate::builder::Builder::switch,
    );
    if same(b, c) {
        if let Some(start) = b.nodes.first_marker(b.nodes.children(scope), b.nodes.at.len(), name) {
            if let Some(target) = b.nodes.parent(start) {
                re_patch_target(b, c, target);
                let end = marker_end(b.nodes, start);
                sm_clear_range(b, c, target, start, end);
                let namespace = context_namespace(patch_target(b, target));
                let mode = if namespace == Namespace::Html {
                    Mode::InTemplate
                } else {
                    Mode::InBody
                };
                let (x, y) = if end == Some(start) {
                    (b, c)
                } else {
                    (clear_range(b, target, start, end), clear_range(c, target, start, end))
                };
                let p = b.patches.push(Patch { template, target, start, end, namespace });
                sm_patching(Builder { patches: p, ..x }, Builder { patches: p, ..y }, mode);
            }
        }
    }
}

proof fn sm_patching(b: Builder, c: Builder, m: Mode)
    requires
        same(b, c),
    ensures
        same(b.pop_template_mode().push_template_mode(m).switch(m), c.pop_template_mode().push_template_mode(m).switch(m)),
{
}

proof fn sm_clear_range(b: Builder, c: Builder, p: nat, start: nat, end: Option<nat>)
    requires
        same(b, c),
    ensures
        same(clear_range(b, p, start, end), clear_range(c, p, start, end)),
{
    broadcast use sm_children_removed;
}

} // verus!

mode!(
    st_end_patch,
    al_end_patch,
    li_end_patch,
    end_patch(b),
    hide[],
    steady[],
    alike[re_last_open, re_patch]
);

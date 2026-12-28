//! Where WFC Entity Declared applies (decision 0018, step 5): a prolog is exempt
//! (`entities::prolog_exempt`) when it has an external identifier or a parameter-entity reference
//! in its document type declaration and no `standalone='yes'`. Read off the skeleton: the XML
//! declaration's `SDDecl`, the white space after the document type's name, and the subset's items.

#[cfg(verus_only)]
use crate::decls::ws_to;
#[cfg(verus_only)]
use crate::entnames::isw_piece;
#[cfg(verus_only)]
use crate::entnames::lemma_isw_iff;
use crate::entnames::no_peref;
use crate::lex::is_name_char;
use crate::lex::run_end;
#[cfg(verus_only)]
use crate::lex::{longest_run, one_end};
#[cfg(verus_only)]
use crate::seq::lemma_cat_at;
use crate::skeleton::Skeleton;
#[cfg(verus_only)]
use crate::skeleton::{Item, item_ok, items_tile, misc_kind, skel_subset, skeleton_ok, sub_x};
use crate::xmldecl::rec_kv;
#[cfg(verus_only)]
use crate::xmldecl::{
    close_q, ed_rest, lemma_close_q_at, lemma_kv_head, lemma_sd_close_head, lemma_xml_words,
    sd_close, val,
};
#[cfg(verus_only)]
use pruvo_xml_spec::common::{p_s, space};
#[cfg(verus_only)]
use pruvo_xml_spec::document::p_document;
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::p_doctypedecl;
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::{p_decl_sep, p_int_subset, p_markupdecl};
#[cfg(verus_only)]
use pruvo_xml_spec::element::p_element;
#[cfg(verus_only)]
use pruvo_xml_spec::encoding::p_encoding_decl;
#[cfg(verus_only)]
use pruvo_xml_spec::entities::{declared_names, element_in, wfc_entity_declared};
#[cfg(verus_only)]
use pruvo_xml_spec::entities::{
    doctypedecl_external, prolog_declaring, prolog_exempt, prolog_with,
};
#[cfg(verus_only)]
use pruvo_xml_spec::entities::{
    doctypedecl_internal, doctypedecl_with, empty_when_empty, exactly, int_subset_without_pe,
    sd_decl_yes, subset_part, xml_decl_standalone,
};
#[cfg(verus_only)]
use pruvo_xml_spec::entity_decl::p_external_id;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::doc_split_raw;
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
use pruvo_xml_spec::interp::common::is_space;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::grammar::lemma_delimited;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::prolog_layout::{kv, quoted};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::split::lemma_doc_split_unique;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::split::{
    after_name_c, bg_c, dt_oe, dt_parts, lemma_after_name, lemma_doctype_unique, lemma_dt_name,
    lemma_dt_oe, lemma_sp_parts,
};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::split::{
    lemma_dt_parts, lemma_elem_start, lemma_prolog_parts_unique, lemma_prolog_unique, prolog_parts,
};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unique::{
    anything, lemma_external_id_det, lemma_firsts_basic, lemma_runs,
};
#[cfg(verus_only)]
use pruvo_xml_spec::names::name_start_char;
#[cfg(verus_only)]
use pruvo_xml_spec::names::{name_char, p_name_grammar};
#[cfg(verus_only)]
use pruvo_xml_spec::outcome::split_at;
#[cfg(verus_only)]
use pruvo_xml_spec::prolog::{p_eq, p_sd_decl, p_version_info, p_xml_decl, yes_no};
#[cfg(verus_only)]
use pruvo_xml_spec::prolog::{p_misc, p_prolog};
use vstd::prelude::*;

verus! {

// --- `standalone='yes'` -------------------------------------------------------------------------------

/// The quoted value of an [32] `SDDecl`, with `v` between the quotes.
pub open spec fn sd_val(v: Lang) -> Lang {
    alt(cat(lit(str("'")), cat(v, lit(str("'")))), cat(lit(str("\"")), cat(v, lit(str("\"")))))
}

/// A quoted `yes` or `no`: `yes` exactly when its three characters before the closing quote are
/// `yes`.
proof fn lemma_val_yes(u: Seq<u32>)
    requires
        sd_val(yes_no())(u),
    ensures
        u.len() >= 4,
        sd_val(lit(str("yes")))(u) == (u.len() >= 4 && u[u.len() - 4] == 0x79 && u[u.len() - 3] == 0x65 && u[u.len() - 2] == 0x73),
{
    reveal_strlit("'");
    reveal_strlit("\"");
    reveal_strlit("yes");
    reveal_strlit("no");
    assert(str("'") =~= seq![0x27u32]);
    assert(str("\"") =~= seq![0x22u32]);
    assert(str("yes") =~= seq![0x79u32, 0x65, 0x73]);
    assert(str("no") =~= seq![0x6Eu32, 0x6F]);
    lemma_delimited(str("'"), yes_no(), str("'"), u);
    lemma_delimited(str("\""), yes_no(), str("\""), u);
    lemma_delimited(str("'"), lit(str("yes")), str("'"), u);
    lemma_delimited(str("\""), lit(str("yes")), str("\""), u);
    let m = u.subrange(1, u.len() - 1);
    assert(u.subrange(0, 1)[0] == u[0]);
    assert(u.subrange(u.len() - 1, u.len() as int)[0] == u[u.len() - 1]);
    if m == str("yes") {
        assert(m[0] == u[1] && m[1] == u[2] && m[2] == u[3]);
    } else if m == str("no") {
        assert(u.len() == 4);
        assert(u[0] == 0x27 || u[0] == 0x22);
    }
    if u.len() >= 4 && u[u.len() - 4] == 0x79 && u[u.len() - 3] == 0x65 && u[u.len() - 2] == 0x73 {
        if m == str("no") {
            assert(u[0] == u[u.len() - 4]);
        } else {
            assert(m.len() == 3);
            assert(m =~= seq![0x79u32, 0x65, 0x73]);
        }
    }
}

/// An [32] `SDDecl` has the value `yes` exactly when its three characters before the closing quote
/// are `yes`.
pub proof fn lemma_sd_yes(w: Seq<u32>)
    requires
        p_sd_decl()(w),
    ensures
        sd_decl_yes()(w) == (w.len() >= 4 && w[w.len() - 4] == 0x79 && w[w.len() - 3] == 0x65 && w[w.len() - 2] == 0x73),
{
    let n = w.len() as int;
    assert(w.subrange(0, n) =~= w);
    let kw = lit(str("standalone"));
    let vy = sd_val(lit(str("yes")));
    let vn = sd_val(yes_no());
    assert(p_sd_decl() == cat(p_s(), cat(kw, cat(p_eq(), vn))));
    assert(sd_decl_yes() == cat(p_s(), cat(kw, cat(p_eq(), vy))));
    let a = lemma_mid(p_s(), cat(kw, cat(p_eq(), vn)), w, 0, n);
    let b = lemma_mid(kw, cat(p_eq(), vn), w, a, n);
    let c = lemma_mid(p_eq(), vn, w, b, n);
    let u = w.subrange(c, n);
    lemma_val_yes(u);
    assert(u.len() == n - c);
    if u.len() >= 4 {
        assert(u[u.len() - 4] == w[n - 4] && u[u.len() - 3] == w[n - 3] && u[u.len() - 2] == w[n - 2]);
    }
    if sd_decl_yes()(w) {
        let a2 = lemma_mid(p_s(), cat(kw, cat(p_eq(), vy)), w, 0, n);
        let b2 = lemma_mid(kw, cat(p_eq(), vy), w, a2, n);
        let c2 = lemma_mid(p_eq(), vy, w, b2, n);
        let u2 = w.subrange(c2, n);
        assert(sd_val(yes_no())(u2)) by {
            reveal_strlit("yes");
            assert(crate::seq::sub_lang(lit(str("yes")), yes_no()));
            assert(crate::seq::sub_lang(lit(str("'")), lit(str("'"))));
            assert(crate::seq::sub_lang(lit(str("\"")), lit(str("\""))));
            crate::seq::lemma_cat_sub(lit(str("yes")), yes_no(), lit(str("'")), lit(str("'")));
            crate::seq::lemma_cat_sub(lit(str("yes")), yes_no(), lit(str("\"")), lit(str("\"")));
            crate::seq::lemma_cat_sub(lit(str("'")), lit(str("'")), cat(lit(str("yes")), lit(str("'"))), cat(yes_no(), lit(str("'"))));
            crate::seq::lemma_cat_sub(lit(str("\"")), lit(str("\"")), cat(lit(str("yes")), lit(str("\""))), cat(yes_no(), lit(str("\""))));
        }
        lemma_val_yes(u2);
        if u2.len() >= 4 {
            assert(u2[u2.len() - 4] == w[n - 4] && u2[u2.len() - 3] == w[n - 3] && u2[u2.len() - 2] == w[n - 2]);
        }
    }
    if u.len() >= 4 && u[u.len() - 4] == 0x79 && u[u.len() - 3] == 0x65 && u[u.len() - 2] == 0x73 {
        lemma_cat_at(p_eq(), vy, w, b, c, n);
        lemma_cat_at(kw, cat(p_eq(), vy), w, a, b, n);
        lemma_cat_at(p_s(), cat(kw, cat(p_eq(), vy)), w, 0, a, n);
    }
}

/// An [32] `SDDecl` with the value `yes` is an `SDDecl`.
proof fn lemma_sd_yes_sub()
    ensures
        crate::seq::sub_lang(sd_decl_yes(), p_sd_decl()),
{
    reveal_strlit("yes");
    let kw = lit(str("standalone"));
    assert(crate::seq::sub_lang(lit(str("yes")), yes_no()));
    assert(crate::seq::sub_lang(lit(str("'")), lit(str("'"))));
    assert(crate::seq::sub_lang(lit(str("\"")), lit(str("\""))));
    crate::seq::lemma_cat_sub(lit(str("yes")), yes_no(), lit(str("'")), lit(str("'")));
    crate::seq::lemma_cat_sub(lit(str("yes")), yes_no(), lit(str("\"")), lit(str("\"")));
    crate::seq::lemma_cat_sub(lit(str("'")), lit(str("'")), cat(lit(str("yes")), lit(str("'"))), cat(yes_no(), lit(str("'"))));
    crate::seq::lemma_cat_sub(lit(str("\"")), lit(str("\"")), cat(lit(str("yes")), lit(str("\""))), cat(yes_no(), lit(str("\""))));
    assert(crate::seq::sub_lang(sd_val(lit(str("yes"))), sd_val(yes_no())));
    assert(crate::seq::sub_lang(p_eq(), p_eq()));
    assert(crate::seq::sub_lang(kw, kw));
    assert(crate::seq::sub_lang(p_s(), p_s()));
    crate::seq::lemma_cat_sub(p_eq(), p_eq(), sd_val(lit(str("yes"))), sd_val(yes_no()));
    crate::seq::lemma_cat_sub(kw, kw, cat(p_eq(), sd_val(lit(str("yes")))), cat(p_eq(), sd_val(yes_no())));
    crate::seq::lemma_cat_sub(p_s(), p_s(), cat(kw, cat(p_eq(), sd_val(lit(str("yes"))))), cat(kw, cat(p_eq(), sd_val(yes_no()))));
}

/// After the white space from `k` (to `a`), an `EncodingDecl` starts with `e`, an `SDDecl` with `s`
/// and the close with `?`: so whether `ed_rest` from `k` has its `EncodingDecl` is decided at `a`.
proof fn lemma_enc_at(t: Seq<u32>, k: int, a: int, k2: int, e: int)
    requires
        ws_to(t, k, a),
        k <= k2 <= e <= t.len(),
        opt(p_encoding_decl())(t.subrange(k, k2)),
        sd_close()(t.subrange(k2, e)),
    ensures
        (k2 > k) == (a > k && a < t.len() && t[a] == 0x65),
        k2 > k ==> p_encoding_decl()(t.subrange(k, k2)),
{
    lemma_xml_words();
    if k2 > k {
        lemma_kv_head(str("encoding"), 1, t, k, a, k2);
    } else {
        lemma_sd_close_head(t, k, a, e);
    }
}

/// After the white space from `k` (to `a`), an `SDDecl` starts with `s`, and the close with `?`.
proof fn lemma_sd_at(t: Seq<u32>, k: int, a: int, k3: int, e: int)
    requires
        ws_to(t, k, a),
        k <= k3 <= e <= t.len(),
        opt(p_sd_decl())(t.subrange(k, k3)),
        close_q()(t.subrange(k3, e)),
    ensures
        (k3 > k) == (a > k && a < t.len() && t[a] == 0x73),
{
    lemma_xml_words();
    if k3 > k {
        lemma_kv_head(str("standalone"), 2, t, k, a, k3);
    } else {
        lemma_close_q_at(t, k, a, e);
    }
}

/// The parts of the XML declaration `t[0..e]`: `VersionInfo` to `k1`, `EncodingDecl?` to `k2`,
/// `SDDecl?` to `k3`, then `S? '?>'`.
#[verifier::spinoff_prover]
proof fn lemma_xd_parts(t: Seq<u32>, e: int) -> (k: (int, int, int))
    requires
        0 < e <= t.len(),
        p_xml_decl()(t.subrange(0, e)),
    ensures
        5 <= k.0 <= k.1 <= k.2 <= e,
        p_version_info()(t.subrange(5, k.0)),
        opt(p_encoding_decl())(t.subrange(k.0, k.1)),
        sd_close()(t.subrange(k.1, e)),
        opt(p_sd_decl())(t.subrange(k.1, k.2)),
        close_q()(t.subrange(k.2, e)),
{
    hide(p_version_info);
    hide(p_encoding_decl);
    hide(p_sd_decl);
    hide(close_q);
    lemma_xml_words();
    crate::seq::lemma_cat_lit(str("<?xml"), cat(p_version_info(), ed_rest()), t, 0, e);
    let k1 = lemma_mid(p_version_info(), ed_rest(), t, 5, e);
    let k2 = lemma_mid(opt(p_encoding_decl()), sd_close(), t, k1, e);
    let k3 = lemma_mid(opt(p_sd_decl()), close_q(), t, k2, e);
    (k1, k2, k3)
}

/// `S? '?>'` as `xml_decl_standalone` writes it.
pub open spec fn xs_tail() -> Lang {
    cat(opt(p_s()), lit(str("?>")))
}

/// The parts of an XML declaration with `standalone='yes'` at `t[0..e]`: `VersionInfo` to `m.0`,
/// `EncodingDecl?` to `m.1`, the `SDDecl` to `m.2`, then `S? '?>'`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_xs_split(t: Seq<u32>, e: int) -> (m: (int, int, int))
    requires
        0 < e <= t.len(),
        xml_decl_standalone()(t.subrange(0, e)),
    ensures
        5 <= m.0 <= m.1 <= m.2 <= e,
        p_version_info()(t.subrange(5, m.0)),
        opt(p_encoding_decl())(t.subrange(m.0, m.1)),
        sd_decl_yes()(t.subrange(m.1, m.2)),
        p_sd_decl()(t.subrange(m.1, m.2)),
        close_q()(t.subrange(m.2, e)),
        sd_close()(t.subrange(m.1, e)),
{
    hide(p_version_info);
    hide(p_encoding_decl);
    hide(p_sd_decl);
    hide(sd_decl_yes);
    reveal_strlit("?>");
    lemma_xml_words();
    lemma_sd_yes_sub();
    assert(xs_tail() == close_q());
    let st4 = cat(sd_decl_yes(), xs_tail());
    let st3 = cat(opt(p_encoding_decl()), st4);
    let st2 = cat(p_version_info(), st3);
    crate::seq::lemma_cat_lit(str("<?xml"), st2, t, 0, e);
    let m1 = lemma_mid(p_version_info(), st3, t, 5, e);
    let m2 = lemma_mid(opt(p_encoding_decl()), st4, t, m1, e);
    let m3 = lemma_mid(sd_decl_yes(), xs_tail(), t, m2, e);
    assert(opt(p_sd_decl())(t.subrange(m2, m3)));
    lemma_cat_at(opt(p_sd_decl()), close_q(), t, m2, m3, e);
    (m1, m2, m3)
}

/// An XML declaration with `standalone='yes'` from its parts.
#[verifier::spinoff_prover]
proof fn lemma_xs_build(t: Seq<u32>, e: int, j1: int, j2: int, j3: int)
    requires
        5 <= j1 <= j2 <= j3 <= e <= t.len(),
        t.subrange(0, 5) == str("<?xml"),
        p_version_info()(t.subrange(5, j1)),
        opt(p_encoding_decl())(t.subrange(j1, j2)),
        sd_decl_yes()(t.subrange(j2, j3)),
        close_q()(t.subrange(j3, e)),
    ensures
        xml_decl_standalone()(t.subrange(0, e)),
{
    hide(p_version_info);
    hide(p_encoding_decl);
    hide(sd_decl_yes);
    reveal_strlit("?>");
    lemma_xml_words();
    assert(xs_tail() == close_q());
    let st4 = cat(sd_decl_yes(), xs_tail());
    let st3 = cat(opt(p_encoding_decl()), st4);
    let st2 = cat(p_version_info(), st3);
    lemma_cat_at(sd_decl_yes(), xs_tail(), t, j2, j3, e);
    lemma_cat_at(opt(p_encoding_decl()), st4, t, j1, j2, e);
    lemma_cat_at(p_version_info(), st3, t, 5, j1, e);
    lemma_cat_at(lit(str("<?xml")), st2, t, 0, 5, e);
}

/// An XML declaration starts with `<?xml`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_xd_open(t: Seq<u32>, e: int)
    requires
        0 < e <= t.len(),
        p_xml_decl()(t.subrange(0, e)),
    ensures
        5 <= e,
        t.subrange(0, 5) == str("<?xml"),
{
    hide(p_version_info);
    lemma_xml_words();
    crate::seq::lemma_cat_lit(str("<?xml"), cat(p_version_info(), ed_rest()), t, 0, e);
}

/// The parts `k` of the XML declaration `t[0..e]`, as `lemma_xd_parts` gives them.
pub open spec fn xparts(t: Seq<u32>, e: int, k: (int, int, int)) -> bool {
    &&& 5 <= k.0 <= k.1 <= k.2 <= e <= t.len()
    &&& t.subrange(0, 5) == str("<?xml")
    &&& p_version_info()(t.subrange(5, k.0))
    &&& opt(p_encoding_decl())(t.subrange(k.0, k.1))
    &&& sd_close()(t.subrange(k.1, e))
    &&& opt(p_sd_decl())(t.subrange(k.1, k.2))
    &&& close_q()(t.subrange(k.2, e))
}

/// Whether the character at `a`, after white space from `j`, starts a keyword `c`.
pub open spec fn kw_at(t: Seq<u32>, j: int, a: int, c: u32) -> bool {
    a > j && a < t.len() && t[a] == c
}

/// The version ends at `k.0`, and the `EncodingDecl?` at `k.1`.
proof fn lemma_xs_v(t: Seq<u32>, e: int, k: (int, int, int), r: Option<usize>)
    requires
        xparts(t, e, k),
        one_end(p_version_info(), t, 5, r),
    ensures
        r == Some(k.0 as usize),
{
}

/// With white space from `k.0` to `a`, the `EncodingDecl` is there exactly when `a` starts it.
proof fn lemma_xs_e(t: Seq<u32>, e: int, k: (int, int, int), a: int, r: Option<usize>)
    requires
        xparts(t, e, k),
        ws_to(t, k.0, a),
        kw_at(t, k.0, a, 0x65) ==> one_end(p_encoding_decl(), t, k.0, r),
    ensures
        kw_at(t, k.0, a, 0x65) ==> r == Some(k.1 as usize),
        !kw_at(t, k.0, a, 0x65) ==> k.1 == k.0,
{
    lemma_enc_at(t, k.0, a, k.1, e);
}

/// An `SDDecl` is not empty.
proof fn lemma_sd_nonempty(t: Seq<u32>, j: int, a: int)
    requires
        ws_to(t, j, a),
    ensures
        !p_sd_decl()(t.subrange(j, j)),
{
    if p_sd_decl()(t.subrange(j, j)) {
        lemma_xml_words();
        lemma_kv_head(str("standalone"), 2, t, j, a, j);
    }
}

/// Whether the declaration says `standalone='yes'`, from what `xml_standalone` reads.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_xs_decide(t: Seq<u32>, e: int, k: (int, int, int), a1: int, a2: int, r: Option<usize>)
    requires
        xparts(t, e, k),
        ws_to(t, k.0, a1),
        one_end(p_version_info(), t, 5, Some(k.0 as usize)),
        k.1 > k.0 ==> one_end(p_encoding_decl(), t, k.0, Some(k.1 as usize)),
        ws_to(t, k.1, a2),
        kw_at(t, k.1, a2, 0x73) ==> one_end(p_sd_decl(), t, k.1, r),
    ensures
        kw_at(t, k.1, a2, 0x73) ==> r == Some(k.2 as usize) && k.2 >= k.1 + 4,
        xml_decl_standalone()(t.subrange(0, e)) == (kw_at(t, k.1, a2, 0x73) && t[k.2 - 4] == 0x79
            && t[k.2 - 3] == 0x65 && t[k.2 - 2] == 0x73),
{
    hide(p_version_info);
    hide(p_encoding_decl);
    hide(p_sd_decl);
    hide(sd_decl_yes);
    hide(xml_decl_standalone);
    hide(close_q);
    hide(sd_close);
    lemma_sd_at(t, k.1, a2, k.2, e);
    lemma_sd_yes_sub();
    let w = t.subrange(k.1, k.2);
    if kw_at(t, k.1, a2, 0x73) {
        reveal(p_sd_decl);
        lemma_sd_yes(w);
        lemma_val_len(w);
        assert(w[w.len() - 4] == t[k.2 - 4] && w[w.len() - 3] == t[k.2 - 3] && w[w.len() - 2] == t[k.2 - 2]);
        if t[k.2 - 4] == 0x79 && t[k.2 - 3] == 0x65 && t[k.2 - 2] == 0x73 {
            lemma_xs_build(t, e, k.0, k.1, k.2);
        }
    }
    if xml_decl_standalone()(t.subrange(0, e)) {
        let m = lemma_xs_split(t, e);
        assert(m.0 == k.0);
        lemma_xs_m1(t, e, k, m, a1);
        lemma_sd_nonempty(t, k.1, a2);
        assert(m.2 > k.1);
        lemma_sd_at(t, k.1, a2, m.2, e);
        assert(m.2 == k.2);
    }
}

/// The `EncodingDecl?` of a split read the same as `k`'s.
proof fn lemma_xs_m1(t: Seq<u32>, e: int, k: (int, int, int), m: (int, int, int), a: int)
    requires
        xparts(t, e, k),
        ws_to(t, k.0, a),
        k.1 > k.0 ==> one_end(p_encoding_decl(), t, k.0, Some(k.1 as usize)),
        m.0 == k.0,
        m.0 <= m.1 <= e,
        opt(p_encoding_decl())(t.subrange(m.0, m.1)),
        sd_close()(t.subrange(m.1, e)),
    ensures
        m.1 == k.1,
{
    lemma_enc_at(t, k.0, a, k.1, e);
    lemma_enc_at(t, k.0, a, m.1, e);
}

/// An [32] `SDDecl` is at least 4 long.
proof fn lemma_val_len(w: Seq<u32>)
    requires
        p_sd_decl()(w),
    ensures
        w.len() >= 4,
{
    let n = w.len() as int;
    assert(w.subrange(0, n) =~= w);
    let kw = lit(str("standalone"));
    let vn = sd_val(yes_no());
    assert(p_sd_decl() == cat(p_s(), cat(kw, cat(p_eq(), vn))));
    let a = lemma_mid(p_s(), cat(kw, cat(p_eq(), vn)), w, 0, n);
    let b = lemma_mid(kw, cat(p_eq(), vn), w, a, n);
    let c = lemma_mid(p_eq(), vn, w, b, n);
    lemma_val_yes(w.subrange(c, n));
}

/// Whether the XML declaration `t[0..e]` says `standalone='yes'`: its `SDDecl`, read as
/// `rec_xml_decl` reads it, has the value `yes`. At most `20 * |t| + 120` steps.
#[allow(unused_variables)]
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
pub fn xml_standalone(t: &[u32], e: usize) -> (r: (bool, Ghost<nat>))
    requires
        0 < e <= t@.len(),
        p_xml_decl()(t@.subrange(0, e as int)),
    ensures
        r.0 == xml_decl_standalone()(t@.subrange(0, e as int)),
        r.1@ <= 20 * t@.len() + 120,
{
    hide(p_version_info);
    hide(p_encoding_decl);
    hide(p_sd_decl);
    hide(sd_decl_yes);
    hide(xml_decl_standalone);
    hide(p_xml_decl);
    hide(sd_close);
    hide(close_q);
    let ver: [u32; 7] = [0x76, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E];
    let en: [u32; 8] = [0x65, 0x6E, 0x63, 0x6F, 0x64, 0x69, 0x6E, 0x67];
    let sa: [u32; 10] = [0x73, 0x74, 0x61, 0x6E, 0x64, 0x61, 0x6C, 0x6F, 0x6E, 0x65];
    let ghost k = lemma_xd_parts(t@, e as int);
    proof {
        lemma_xd_open(t@, e as int);
        reveal(xparts);
        assert(xparts(t@, e as int, k));
        lemma_xml_words();
        assert(ver@ =~= str("version"));
        assert(en@ =~= str("encoding"));
        assert(sa@ =~= str("standalone"));
    }
    let (rv, Ghost(c1)) = rec_kv(t, 5, ver.as_slice(), 0);
    proof {
        lemma_xs_v(t@, e as int, k, rv);
    }
    let j1 = match rv {
        Some(j) => j,
        None => return (false, Ghost(0)),
    };
    let (a1, Ghost(c2)) = run_end(t, j1, &is_space, Ghost(space()));
    let ghost mut c3: nat = 0;
    let j2 = if a1 > j1 && a1 < t.len() && t[a1] == 0x65 {
        let (re, Ghost(cc)) = rec_kv(t, j1, en.as_slice(), 1);
        proof {
            lemma_xs_e(t@, e as int, k, a1 as int, re);
        }
        proof {
            c3 = cc;
        }
        match re {
            Some(j) => j,
            None => return (false, Ghost(0)),
        }
    } else {
        proof {
            lemma_xs_e(t@, e as int, k, a1 as int, None);
        }
        j1
    };
    let (a2, Ghost(c4)) = run_end(t, j2, &is_space, Ghost(space()));
    if a2 > j2 && a2 < t.len() && t[a2] == 0x73 {
        let (rs, Ghost(c5)) = rec_kv(t, j2, sa.as_slice(), 2);
        proof {
            lemma_xs_decide(t@, e as int, k, a1 as int, a2 as int, rs);
        }
        let j3 = match rs {
            Some(j) => j,
            None => return (false, Ghost(0)),
        };
        let good = t[j3 - 4] == 0x79 && t[j3 - 3] == 0x65 && t[j3 - 2] == 0x73;
        proof {
            assert(c1 + c2 + c3 + c4 + c5 <= 20 * t@.len() + 119) by (nonlinear_arith)
                requires
                    c1 <= 6 * (j1 - 5) + 20,
                    c2 <= 2 * (a1 - j1) + 1,
                    c3 <= 6 * (j2 - j1) + 20,
                    c4 <= 2 * (a2 - j2) + 1,
                    c5 <= 6 * (j3 - j2) + 20,
                    5 <= j1 <= j2 <= j3 <= t@.len(),
                    a1 <= t@.len(), a2 <= t@.len(),
            ;
        }
        return (good, Ghost(c1 + c2 + c3 + c4 + c5 + 1));
    }
    proof {
        lemma_xs_decide(t@, e as int, k, a1 as int, a2 as int, None);
    }
    (false, Ghost(c1 + c2 + c3 + c4 + 1))
}


// --- The document type declaration -------------------------------------------------------------------

/// The form of [28] `doctypedecl` that `entities::doctypedecl_external` takes away: no external
/// identifier, and an internal subset, if any, without parameter-entity references.
pub open spec fn dt_g() -> Lang {
    cat(
        lit(str("<!DOCTYPE")),
        cat(
            p_s(),
            cat(
                p_name_grammar(),
                cat(
                    opt(p_s()),
                    cat(opt(cat(lit(str("[")), cat(int_subset_without_pe(), cat(lit(str("]")), opt(p_s()))))), lit(str(">"))),
                ),
            ),
        ),
    )
}

/// `(markupdecl | S)*` is an `intSubset`.
proof fn lemma_isw_sub()
    ensures
        crate::seq::sub_lang(int_subset_without_pe(), p_int_subset()),
{
    assert(crate::seq::sub_lang(isw_piece(), alt(p_markupdecl(), p_decl_sep())));
    assert forall|w: Seq<u32>| #[trigger] int_subset_without_pe()(w) implies p_int_subset()(w) by {
        crate::seq::lemma_star_sub(isw_piece(), alt(p_markupdecl(), p_decl_sep()), w);
    }
}

/// A declaration in the form `dt_g` has no external identifier, and its internal subset none
/// of parameter-entity references.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_dt_g_parts(t: Seq<u32>, b: int, c: int, x: Seq<u32>, p: (int, int, int, int, int))
    requires
        0 <= b <= c <= t.len(),
        doctypedecl_with(x)(t.subrange(b, c)),
        dt_parts(x, t, b, c, p),
        dt_g()(t.subrange(b, c)),
    ensures
        p.2 == p.1,
        int_subset_without_pe()(x),
{
    hide(p_int_subset);
    hide(int_subset_without_pe);
    reveal_strlit("<!DOCTYPE");
    reveal_strlit(">");
    let kw = lit(str("<!DOCTYPE"));
    let gt = lit(str(">"));
    let cl = cat(lit(str("]")), opt(p_s()));
    let inner = cat(lit(str("[")), cat(int_subset_without_pe(), cl));
    let r5 = cat(opt(inner), gt);
    let r4 = cat(opt(p_s()), r5);
    let r3 = cat(p_name_grammar(), r4);
    let r2 = cat(p_s(), r3);
    let a0 = lemma_mid(kw, r2, t, b, c);
    assert(t.subrange(b, a0).len() == 9);
    let q0 = lemma_mid(p_s(), r3, t, a0, c);
    let q1 = lemma_mid(p_name_grammar(), r4, t, q0, c);
    let q3 = lemma_mid(opt(p_s()), r5, t, q1, c);
    let q4 = lemma_mid(opt(inner), gt, t, q3, c);
    assert(t.subrange(q4, c).len() == 1);
    assert(t.subrange(q4, c)[0] == t[q4]);
    lemma_firsts_basic();
    assert(t.subrange(a0, q0).len() > 0);
    lemma_isw_sub();
    let mut y: Seq<u32> = Seq::empty();
    if q4 > q3 {
        let m = lemma_mid(lit(str("[")), cat(int_subset_without_pe(), cl), t, q3, q4);
        let yy = lemma_mid(int_subset_without_pe(), cl, t, m, q4);
        y = t.subrange(m, yy);
        assert(exactly(y, p_int_subset())(t.subrange(m, yy)));
        lemma_cat_at(exactly(y, p_int_subset()), cl, t, m, yy, q4);
        lemma_cat_at(lit(str("[")), cat(exactly(y, p_int_subset()), cl), t, q3, m, q4);
    } else {
        assert(t.subrange(q3, q4).len() == 0);
    }
    assert(subset_part(y, p_int_subset())(t.subrange(q3, q4)));
    assert(int_subset_without_pe()(y)) by {
        reveal(int_subset_without_pe);
        if q4 <= q3 {
            assert(y.len() == 0);
        }
    }
    let pp = (q0, q1, q1, q3, q4);
    assert(t.subrange(q1, q1).len() == 0);
    assert(dt_oe()(t.subrange(q1, q1)));
    assert(dt_parts(y, t, b, c, pp));
    lemma_dt_name(t, b, x, y, p, pp, c, c);
    lemma_dt_oe(t, b, x, y, p, pp, c, c);
    let sp = subset_part(y, p_int_subset());
    let w5 = cat(sp, gt);
    let w4 = cat(opt(p_s()), w5);
    let w3 = cat(dt_oe(), w4);
    let w2 = cat(p_name_grammar(), w3);
    let w1 = cat(p_s(), w2);
    lemma_cat_at(sp, gt, t, q3, q4, c);
    lemma_cat_at(opt(p_s()), w5, t, q1, q3, c);
    lemma_cat_at(dt_oe(), w4, t, q1, q1, c);
    lemma_cat_at(p_name_grammar(), w3, t, q0, q1, c);
    lemma_cat_at(p_s(), w2, t, a0, q0, c);
    lemma_cat_at(kw, w1, t, b, a0, c);
    assert(doctypedecl_with(y)(t.subrange(b, c)));
    lemma_doctype_unique(t, b, c, c, x, y);
}

/// A declaration with no external identifier, and an internal subset without parameter-entity
/// references, is in the form `dt_g` and `entities::doctypedecl_internal`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_dt_g_build(t: Seq<u32>, b: int, c: int, x: Seq<u32>, p: (int, int, int, int, int))
    requires
        0 <= b <= c <= t.len(),
        doctypedecl_with(x)(t.subrange(b, c)),
        dt_parts(x, t, b, c, p),
        p.2 == p.1,
        int_subset_without_pe()(x),
    ensures
        dt_g()(t.subrange(b, c)),
        doctypedecl_internal(x)(t.subrange(b, c)),
{
    hide(p_int_subset);
    hide(int_subset_without_pe);
    reveal_strlit("<!DOCTYPE");
    reveal_strlit(">");
    reveal_strlit("[");
    reveal_strlit("]");
    let kw = lit(str("<!DOCTYPE"));
    let gt = lit(str(">"));
    let cl = cat(lit(str("]")), opt(p_s()));
    let isw = int_subset_without_pe();
    let inner = cat(lit(str("[")), cat(isw, cl));
    let spw = subset_part(x, isw);
    let a0 = lemma_mid(kw, cat(p_s(), cat(p_name_grammar(), cat(dt_oe(), cat(opt(p_s()), cat(subset_part(x, p_int_subset()), gt))))), t, b, c);
    assert(t.subrange(b, a0).len() == 9);
    let y = lemma_sp_parts(x, t, p.3, p.4);
    if p.3 < p.4 {
        let ex = exactly(x, isw);
        assert(t.subrange(p.3, p.3 + 1) =~= seq![0x5Bu32]);
        assert(str("[") =~= seq![0x5Bu32]);
        assert(t.subrange(y, y + 1) =~= seq![0x5Du32]);
        assert(str("]") =~= seq![0x5Du32]);
        lemma_cat_at(lit(str("]")), opt(p_s()), t, y, y + 1, p.4);
        lemma_cat_at(isw, cl, t, p.3 + 1, y, p.4);
        lemma_cat_at(ex, cl, t, p.3 + 1, y, p.4);
        lemma_cat_at(lit(str("[")), cat(isw, cl), t, p.3, p.3 + 1, p.4);
        lemma_cat_at(lit(str("[")), cat(ex, cl), t, p.3, p.3 + 1, p.4);
    } else {
        assert(t.subrange(p.3, p.4).len() == 0);
    }
    assert(opt(inner)(t.subrange(p.3, p.4)));
    assert(spw(t.subrange(p.3, p.4)));
    assert(t.subrange(p.4, c) =~= seq![0x3Eu32]);
    assert(str(">") =~= seq![0x3Eu32]);
    let g4 = cat(opt(inner), gt);
    let g3 = cat(opt(p_s()), g4);
    let g2 = cat(p_name_grammar(), g3);
    let g1 = cat(p_s(), g2);
    lemma_cat_at(opt(inner), gt, t, p.3, p.4, c);
    lemma_cat_at(opt(p_s()), g4, t, p.1, p.3, c);
    lemma_cat_at(p_name_grammar(), g3, t, p.0, p.1, c);
    lemma_cat_at(p_s(), g2, t, a0, p.0, c);
    lemma_cat_at(kw, g1, t, b, a0, c);
    let i4 = cat(spw, gt);
    let i3 = cat(opt(p_s()), i4);
    let i2 = cat(p_name_grammar(), i3);
    let i1 = cat(p_s(), i2);
    lemma_cat_at(spw, gt, t, p.3, p.4, c);
    lemma_cat_at(opt(p_s()), i4, t, p.1, p.3, c);
    lemma_cat_at(p_name_grammar(), i3, t, p.0, p.1, c);
    lemma_cat_at(p_s(), i2, t, a0, p.0, c);
    lemma_cat_at(kw, i1, t, b, a0, c);
}

/// A [28] `doctypedecl` is in the form `dt_g` exactly when it has no external identifier and its
/// internal subset no parameter-entity references; it is then in the form `doctypedecl_internal`.
pub proof fn lemma_dt_g(t: Seq<u32>, b: int, c: int, x: Seq<u32>, p: (int, int, int, int, int))
    requires
        0 <= b <= c <= t.len(),
        doctypedecl_with(x)(t.subrange(b, c)),
        dt_parts(x, t, b, c, p),
    ensures
        dt_g()(t.subrange(b, c)) == (p.2 == p.1 && int_subset_without_pe()(x)),
        p.2 == p.1 && int_subset_without_pe()(x) ==> doctypedecl_internal(x)(t.subrange(b, c)),
{
    if dt_g()(t.subrange(b, c)) {
        lemma_dt_g_parts(t, b, c, x, p);
    }
    if p.2 == p.1 && int_subset_without_pe()(x) {
        lemma_dt_g_build(t, b, c, x, p);
    }
}

/// A longest run ends where the class first fails.
proof fn lemma_run_eq(c: spec_fn(u32) -> bool, t: Seq<u32>, i: int, j: int, k: int)
    requires
        longest_run(c, t, i, j),
        i <= k < t.len(),
        forall|y: int| i <= y < k ==> c(#[trigger] t[y]),
        !c(t[k]),
    ensures
        j == k,
{
    if j < k {
        assert(c(t[j]));
    } else if j > k {
        assert(c(t[k]));
    }
}

/// The characters of a string in a language of runs.
proof fn lemma_run_chars(l: Lang, c: spec_fn(u32) -> bool, t: Seq<u32>, i: int, j: int)
    requires
        0 <= i <= j <= t.len(),
        pruvo_xml_spec::interp::unique::run_of(l, c),
        l(t.subrange(i, j)),
    ensures
        forall|y: int| i <= y < j ==> c(#[trigger] t[y]),
{
    let w = t.subrange(i, j);
    assert forall|y: int| i <= y < j implies c(#[trigger] t[y]) by {
        assert(w[y - i] == t[y]);
    }
}

/// The characters that follow a name, white space or white space after a name are not name
/// characters, or not white space.
proof fn lemma_dt_chars(c: u32)
    ensures
        after_name_c()(c) ==> !name_char()(c),
        pruvo_xml_spec::names::name_start_char()(c) ==> !space()(c),
        bg_c()(c) ==> !space()(c),
        (c == 0x53 || c == 0x50) ==> !space()(c),
{
}

/// After `<!DOCTYPE`, white space to `q0`, name characters to `q1` and white space to `a`: the
/// name ends at `q1`, and the declaration has an external identifier exactly when `S` or `P` is at
/// `a`.
#[verifier::spinoff_prover]
pub proof fn lemma_ext_at(t: Seq<u32>, b: int, c: int, x: Seq<u32>, p: (int, int, int, int, int), q0: int, q1: int, a: int)
    requires
        dt_parts(x, t, b, c, p),
        longest_run(space(), t, b + 9, q0),
        longest_run(name_char(), t, q0, q1),
        longest_run(space(), t, q1, a),
    ensures
        q1 == p.1,
        (p.2 > p.1) == (a < t.len() && (t[a] == 0x53 || t[a] == 0x50)),
{
    lemma_after_name(x, t, b, c, p);
    lemma_runs();
    lemma_firsts_basic();
    let wn = t.subrange(p.0, p.1);
    assert(wn[0] == t[p.0]);
    lemma_run_chars(p_s(), space(), t, b + 9, p.0);
    lemma_run_chars(p_name_grammar(), name_char(), t, p.0, p.1);
    lemma_dt_chars(t[p.0]);
    lemma_dt_chars(t[p.1]);
    lemma_run_eq(space(), t, b + 9, q0, p.0);
    lemma_run_eq(name_char(), t, p.0, q1, p.1);
    if p.2 > p.1 {
        let k = lemma_mid(p_s(), p_external_id(), t, p.1, p.2);
        let we = t.subrange(k, p.2);
        lemma_external_id_det(anything());
        assert(we[0] == t[k]);
        lemma_run_chars(p_s(), space(), t, p.1, k);
        lemma_dt_chars(t[k]);
        lemma_run_eq(space(), t, p.1, a, k);
    } else {
        lemma_run_chars(opt(p_s()), space(), t, p.2, p.3);
        lemma_dt_chars(t[p.3]);
        lemma_run_eq(space(), t, p.1, a, p.3);
    }
}


// --- The prolog ------------------------------------------------------------------------------------

/// The ends of the prolog's parts as the skeleton `s` records them: the XML declaration, the
/// `Misc` before the document type declaration, and that declaration (empty when there is none).
pub open spec fn skel_pp(s: Skeleton) -> (int, int, int) {
    match s.doctype {
        Some(d) => (s.xml_end as int, d.start as int, d.end as int),
        None => (s.xml_end as int, s.body.el_start as int, s.body.el_start as int),
    }
}

/// The XML declaration says `standalone='yes'`.
pub open spec fn skel_sa(t: Seq<u32>, s: Skeleton) -> bool {
    s.xml_end > 0 && xml_decl_standalone()(t.subrange(0, s.xml_end as int))
}

/// There is no document type declaration, or it is in the form `dt_g`.
pub open spec fn skel_dg(t: Seq<u32>, s: Skeleton) -> bool {
    match s.doctype {
        Some(d) => dt_g()(t.subrange(d.start as int, d.end as int)),
        None => true,
    }
}

/// Items of kinds of [27] `Misc` are a `Misc*`.
proof fn lemma_misc_star(t: Seq<u32>, v: Seq<Item>, i: int, j: int)
    requires
        items_tile(t, v, i, j, misc_kind()),
        0 <= i <= t.len(),
    ensures
        i <= j <= t.len(),
        star(p_misc())(t.subrange(i, j)),
    decreases v.len(),
{
    if v.len() == 0 {
        assert(t.subrange(i, j).len() == 0);
    } else {
        let e = v[0].end as int;
        let w = v.subrange(1, v.len() as int);
        assert(item_ok(t, v[0]) && misc_kind()(v[0].kind));
        assert(items_tile(t, w, e, j, misc_kind())) by {
            if w.len() > 0 {
                assert(w[0] == v[1]);
                assert(v[0].end == v[1].start);
                assert(w.last() == v.last());
            } else {
                assert(v.last() == v[0]);
            }
            assert forall|q: int| 0 <= q < w.len() implies item_ok(t, #[trigger] w[q]) && misc_kind()(w[q].kind) by {
                assert(w[q] == v[q + 1]);
            }
            assert forall|q: int| 0 <= q < w.len() - 1 implies #[trigger] w[q].end == w[q + 1].start by {
                assert(w[q] == v[q + 1]);
                assert(w[q + 1] == v[q + 2]);
                assert(v[q + 1].end == v[q + 2].start);
            }
        }
        lemma_misc_star(t, w, e, j);
        let u = t.subrange(i, j);
        assert(p_misc()(t.subrange(i, e)));
        assert(u.subrange(0, e - i) =~= t.subrange(i, e));
        assert(u.subrange(e - i, u.len() as int) =~= t.subrange(e, j));
    }
}

/// The skeleton's prolog parts are the spec's (`interp::split::prolog_parts`), and the document
/// element starts with `<` and a name.
pub proof fn lemma_skel_parts(t: Seq<u32>, s: Skeleton)
    requires
        skeleton_ok(t, s),
    ensures
        prolog_parts(sub_x(t, skel_subset(s)), t, s.body.el_start as int, skel_pp(s)),
        prolog_with(sub_x(t, skel_subset(s)))(t.subrange(0, s.body.el_start as int)),
        s.body.el_start + 1 < t.len(),
        t[s.body.el_start as int] == 0x3C && name_start_char()(t[s.body.el_start + 1]),
        s.body.el_start <= s.body.el_end,
        p_element()(t.subrange(s.body.el_start as int, s.body.el_end as int)),
        star(p_misc())(t.subrange(s.body.el_end as int, t.len() as int)),
        p_document()(t),
{
    let i = s.body.el_start as int;
    let x = sub_x(t, skel_subset(s));
    assert(split_at(t, x, i, s.body.el_end as int));
    lemma_elem_start(t, i, s.body.el_end as int);
    if s.xml_end == 0 {
        assert(t.subrange(0, 0).len() == 0);
    }
    match s.doctype {
        Some(d) => {
            lemma_misc_star(t, s.misc1@, s.xml_end as int, d.start as int);
            lemma_misc_star(t, s.misc2@, d.end as int, i);
        },
        None => {
            lemma_misc_star(t, s.misc1@, s.xml_end as int, i);
        },
    }
}

/// `standalone='yes'` declarations are XML declarations.
pub proof fn lemma_xs_xd(w: Seq<u32>)
    requires
        xml_decl_standalone()(w),
    ensures
        p_xml_decl()(w),
{
    hide(p_version_info);
    hide(p_encoding_decl);
    hide(p_sd_decl);
    hide(sd_decl_yes);
    hide(xml_decl_standalone);
    hide(close_q);
    hide(sd_close);
    let n = w.len() as int;
    assert(w.subrange(0, n) =~= w);
    lemma_xml_words();
    reveal(xml_decl_standalone);
    let a = lemma_mid(lit(str("<?xml")), cat(p_version_info(), cat(opt(p_encoding_decl()), cat(sd_decl_yes(), xs_tail()))), w, 0, n);
    reveal_strlit("<?xml");
    assert(w.subrange(0, a).len() == 5);
    let m = lemma_xs_split(w, n);
    lemma_cat_at(opt(p_encoding_decl()), sd_close(), w, m.0, m.1, n);
    lemma_cat_at(p_version_info(), ed_rest(), w, 5, m.0, n);
    lemma_cat_at(lit(str("<?xml")), cat(p_version_info(), ed_rest()), w, 0, 5, n);
}

/// A `doctypedecl_internal` is a `doctypedecl_with` the same subset.
pub proof fn lemma_dti_dtw(x: Seq<u32>, u: Seq<u32>)
    requires
        doctypedecl_internal(x)(u),
    ensures
        doctypedecl_with(x)(u),
{
    hide(p_int_subset);
    hide(int_subset_without_pe);
    let n = u.len() as int;
    assert(u.subrange(0, n) =~= u);
    let kw = lit(str("<!DOCTYPE"));
    let gt = lit(str(">"));
    let cl = cat(lit(str("]")), opt(p_s()));
    let spi = subset_part(x, int_subset_without_pe());
    let spw = subset_part(x, p_int_subset());
    let a0 = lemma_mid(kw, cat(p_s(), cat(p_name_grammar(), cat(opt(p_s()), cat(spi, gt)))), u, 0, n);
    let q0 = lemma_mid(p_s(), cat(p_name_grammar(), cat(opt(p_s()), cat(spi, gt))), u, a0, n);
    let q1 = lemma_mid(p_name_grammar(), cat(opt(p_s()), cat(spi, gt)), u, q0, n);
    let q3 = lemma_mid(opt(p_s()), cat(spi, gt), u, q1, n);
    let q4 = lemma_mid(spi, gt, u, q3, n);
    lemma_isw_sub();
    assert(crate::seq::sub_lang(exactly(x, int_subset_without_pe()), exactly(x, p_int_subset())));
    assert(crate::seq::sub_lang(cl, cl));
    assert(crate::seq::sub_lang(lit(str("[")), lit(str("["))));
    crate::seq::lemma_cat_sub(exactly(x, int_subset_without_pe()), exactly(x, p_int_subset()), cl, cl);
    crate::seq::lemma_cat_sub(
        lit(str("[")),
        lit(str("[")),
        cat(exactly(x, int_subset_without_pe()), cl),
        cat(exactly(x, p_int_subset()), cl),
    );
    assert(spw(u.subrange(q3, q4)));
    assert(u.subrange(q1, q1).len() == 0);
    assert(dt_oe()(u.subrange(q1, q1)));
    let w5 = cat(spw, gt);
    let w4 = cat(opt(p_s()), w5);
    let w3 = cat(dt_oe(), w4);
    let w2 = cat(p_name_grammar(), w3);
    let w1 = cat(p_s(), w2);
    lemma_cat_at(spw, gt, u, q3, q4, n);
    lemma_cat_at(opt(p_s()), w5, u, q1, q3, n);
    lemma_cat_at(dt_oe(), w4, u, q1, q1, n);
    lemma_cat_at(p_name_grammar(), w3, u, q0, q1, n);
    lemma_cat_at(p_s(), w2, u, a0, q0, n);
    lemma_cat_at(kw, w1, u, 0, a0, n);
}

/// The prologs where the constraint applies have the internal subset they name.
pub proof fn lemma_declaring_with(x: Seq<u32>)
    ensures
        crate::seq::sub_lang(prolog_declaring(x), prolog_with(x)),
{
    let m = star(p_misc());
    let ox = opt(p_xml_decl());
    let tw = alt(cat(doctypedecl_with(x), m), empty_when_empty(x));
    let ti = alt(cat(doctypedecl_internal(x), m), empty_when_empty(x));
    assert forall|u: Seq<u32>| #[trigger] doctypedecl_internal(x)(u) implies doctypedecl_with(x)(u) by {
        lemma_dti_dtw(x, u);
    }
    assert(crate::seq::sub_lang(m, m));
    crate::seq::lemma_cat_sub(doctypedecl_internal(x), doctypedecl_with(x), m, m);
    assert(crate::seq::sub_lang(ti, tw));
    assert(crate::seq::sub_lang(tw, tw));
    crate::seq::lemma_cat_sub(m, m, ti, tw);
    crate::seq::lemma_cat_sub(m, m, tw, tw);
    assert(crate::seq::sub_lang(ox, ox));
    crate::seq::lemma_cat_sub(ox, ox, cat(m, ti), cat(m, tw));
    assert forall|u: Seq<u32>| #[trigger] xml_decl_standalone()(u) implies ox(u) by {
        lemma_xs_xd(u);
    }
    crate::seq::lemma_cat_sub(xml_decl_standalone(), ox, cat(m, tw), cat(m, tw));
}

/// The prologs where the constraint does not apply are [22] prologs.
pub proof fn lemma_exempt_prolog()
    ensures
        crate::seq::sub_lang(prolog_exempt(), p_prolog()),
{
    let m = star(p_misc());
    let mx = minus(p_xml_decl(), xml_decl_standalone());
    let ox = opt(p_xml_decl());
    assert(crate::seq::sub_lang(opt(mx), ox));
    assert forall|u: Seq<u32>| #[trigger] doctypedecl_external()(u) implies p_doctypedecl()(u) by {}
    assert(crate::seq::sub_lang(m, m));
    crate::seq::lemma_cat_sub(doctypedecl_external(), p_doctypedecl(), m, m);
    let od = opt(cat(p_doctypedecl(), m));
    assert(crate::seq::sub_lang(cat(doctypedecl_external(), m), od));
    crate::seq::lemma_cat_sub(m, m, cat(doctypedecl_external(), m), od);
    crate::seq::lemma_cat_sub(opt(mx), ox, cat(m, cat(doctypedecl_external(), m)), cat(m, od));
}

/// A prolog in `prolog_exempt` is exempt as the skeleton reads it.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_exempt_skel(t: Seq<u32>, s: Skeleton)
    requires
        skeleton_ok(t, s),
        prolog_exempt()(t.subrange(0, s.body.el_start as int)),
    ensures
        !skel_sa(t, s),
        !skel_dg(t, s),
{
    let i = s.body.el_start as int;
    let x = sub_x(t, skel_subset(s));
    lemma_skel_parts(t, s);
    let m = star(p_misc());
    let mx = minus(p_xml_decl(), xml_decl_standalone());
    let dte = doctypedecl_external();
    let e0 = lemma_mid(opt(mx), cat(m, cat(dte, m)), t, 0, i);
    let e1 = lemma_mid(m, cat(dte, m), t, e0, i);
    let e2 = lemma_mid(dte, m, t, e1, i);
    let y = crate::check::lemma_dt_x(t.subrange(e1, e2));
    let pd = lemma_dt_parts(y, t, e1, e2);
    let tw = alt(cat(doctypedecl_with(y), m), empty_when_empty(y));
    lemma_cat_at(doctypedecl_with(y), m, t, e1, e2, i);
    lemma_cat_at(m, tw, t, e0, e1, i);
    lemma_cat_at(opt(p_xml_decl()), cat(m, tw), t, 0, e0, i);
    lemma_prolog_unique(t, x, i, y, i);
    assert(prolog_parts(x, t, i, (e0, e1, e2)));
    lemma_prolog_parts_unique(x, t, i, (e0, e1, e2), skel_pp(s));
}

/// The whole prolog decision: exempt as the skeleton reads it exactly when in `prolog_exempt`,
/// and otherwise in `prolog_declaring` with the skeleton's internal subset.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_prolog_decide(t: Seq<u32>, s: Skeleton)
    requires
        skeleton_ok(t, s),
    ensures
        prolog_exempt()(t.subrange(0, s.body.el_start as int)) == (!skel_sa(t, s) && !skel_dg(t, s)),
        !(!skel_sa(t, s) && !skel_dg(t, s)) ==> prolog_declaring(sub_x(t, skel_subset(s)))(
            t.subrange(0, s.body.el_start as int),
        ),
{
    let i = s.body.el_start as int;
    let x = sub_x(t, skel_subset(s));
    lemma_skel_parts(t, s);
    if prolog_exempt()(t.subrange(0, i)) {
        lemma_exempt_skel(t, s);
    }
    let pp = skel_pp(s);
    let m = star(p_misc());
    let mx = minus(p_xml_decl(), xml_decl_standalone());
    let dte = doctypedecl_external();
    let tw = alt(cat(doctypedecl_with(x), m), empty_when_empty(x));
    let ti = alt(cat(doctypedecl_internal(x), m), empty_when_empty(x));
    if pp.2 > pp.1 {
        lemma_cat_at(doctypedecl_with(x), m, t, pp.1, pp.2, i);
    } else {
        assert(t.subrange(i, i).len() == 0);
    }
    assert(tw(t.subrange(pp.1, i)));
    lemma_cat_at(m, tw, t, pp.0, pp.1, i);
    if !skel_sa(t, s) && !skel_dg(t, s) {
        // Exempt: build `prolog_exempt`.
        crate::check::lemma_dt_with_doctype(x, t.subrange(pp.1, pp.2));
        assert(dte(t.subrange(pp.1, pp.2)));
        lemma_cat_at(dte, m, t, pp.1, pp.2, i);
        lemma_cat_at(m, cat(dte, m), t, pp.0, pp.1, i);
        assert(opt(mx)(t.subrange(0, pp.0)));
        lemma_cat_at(opt(mx), cat(m, cat(dte, m)), t, 0, pp.0, i);
    } else if skel_sa(t, s) {
        lemma_cat_at(xml_decl_standalone(), cat(m, tw), t, 0, pp.0, i);
    } else {
        // No `standalone='yes'`, and no declaration or one in the form `dt_g`.
        if pp.2 > pp.1 {
            let pd = lemma_dt_parts(x, t, pp.1, pp.2);
            lemma_dt_g(t, pp.1, pp.2, x, pd);
            lemma_cat_at(doctypedecl_internal(x), m, t, pp.1, pp.2, i);
        }
        assert(ti(t.subrange(pp.1, i)));
        lemma_cat_at(m, ti, t, pp.0, pp.1, i);
        lemma_cat_at(opt(p_xml_decl()), cat(m, ti), t, 0, pp.0, i);
    }
}


// --- The decision ----------------------------------------------------------------------------------

/// Whether WFC Entity Declared does not apply to the document whose skeleton is `s`: no
/// `standalone='yes'`, and a document type declaration with an external identifier or a
/// parameter-entity reference in its internal subset. At most `30 * |t| + 130` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub fn prolog_exempt_skel(t: &[u32], s: &Skeleton) -> (r: (bool, Ghost<nat>))
    requires
        skeleton_ok(t@, *s),
    ensures
        r.0 == (!skel_sa(t@, *s) && !skel_dg(t@, *s)),
        r.1@ <= 30 * t@.len() + 130,
{
    let (sa, Ghost(c0)) = if s.xml_end > 0 {
        xml_standalone(t, s.xml_end)
    } else {
        (false, Ghost(0nat))
    };
    if sa {
        return (false, Ghost(c0 + 1));
    }
    match &s.doctype {
        None => (false, Ghost(c0 + 1)),
        Some(d) => {
            let ghost x = sub_x(t@, d.subset);
            let ghost p = lemma_dt_parts(x, t@, d.start as int, d.end as int);
            let (q0, Ghost(c1)) = run_end(t, d.start + 9, &is_space, Ghost(space()));
            let (q1, Ghost(c2)) = run_end(t, q0, &is_name_char, Ghost(name_char()));
            let (a, Ghost(c3)) = run_end(t, q1, &is_space, Ghost(space()));
            proof {
                lemma_ext_at(t@, d.start as int, d.end as int, x, p, q0 as int, q1 as int, a as int);
                lemma_dt_g(t@, d.start as int, d.end as int, x, p);
                assert(c1 + c2 + c3 <= 2 * t@.len() + 3);
            }
            if a < t.len() && (t[a] == 0x53 || t[a] == 0x50) {
                return (true, Ghost(c0 + c1 + c2 + c3 + 1));
            }
            match &d.subset {
                None => {
                    proof {
                        assert(x.len() == 0);
                        assert(int_subset_without_pe()(x));
                    }
                    (false, Ghost(c0 + c1 + c2 + c3 + 1))
                },
                Some(sub) => {
                    let (np, Ghost(c4)) = no_peref(t, sub.items.as_slice(), sub.start, sub.end);
                    proof {
                        lemma_isw_iff(t@, sub.items@, sub.start as int, sub.end as int);
                    }
                    (!np, Ghost(c0 + c1 + c2 + c3 + c4 + 1))
                },
            }
        },
    }
}

/// WFC Entity Declared on the document whose skeleton is `s`: it holds exactly when the document
/// is exempt, or its document element's references name entities its internal subset declares
/// or predefined ones.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_wfc_ed(t: Seq<u32>, s: Skeleton)
    requires
        skeleton_ok(t, s),
    ensures
        wfc_entity_declared()(t) == ((!skel_sa(t, s) && !skel_dg(t, s)) || element_in(declared_names(sub_x(t, skel_subset(s))))(
            t.subrange(s.body.el_start as int, s.body.el_end as int),
        )),
{
    let n = t.len() as int;
    let i = s.body.el_start as int;
    let j = s.body.el_end as int;
    let x = sub_x(t, skel_subset(s));
    let m = star(p_misc());
    let el = element_in(declared_names(x));
    lemma_skel_parts(t, s);
    lemma_prolog_decide(t, s);
    assert(t.subrange(0, n) =~= t);
    assert(split_at(t, x, i, j));
    if !skel_sa(t, s) && !skel_dg(t, s) {
        lemma_cat_at(p_element(), m, t, i, j, n);
        lemma_cat_at(prolog_exempt(), cat(p_element(), m), t, 0, i, n);
    } else {
        if el(t.subrange(i, j)) {
            lemma_cat_at(el, m, t, i, j, n);
            lemma_cat_at(prolog_declaring(x), cat(el, m), t, 0, i, n);
            assert(cat(prolog_declaring(x), cat(element_in(declared_names(x)), m))(t));
        }
        if wfc_entity_declared()(t) {
            if cat(prolog_exempt(), cat(p_element(), m))(t) {
                let q = lemma_mid(prolog_exempt(), cat(p_element(), m), t, 0, n);
                let r = lemma_mid(p_element(), m, t, q, n);
                lemma_exempt_prolog();
                let x2 = crate::check::lemma_prolog_x(t.subrange(0, q));
                assert(doc_split_raw(t, x2, q, r));
                lemma_doc_split_unique(t, x, i, j, x2, q, r);
                assert(false);
            } else {
                let x2 = choose|x2: Seq<u32>| #[trigger] cat(prolog_declaring(x2), cat(element_in(declared_names(x2)), m))(t);
                let el2 = element_in(declared_names(x2));
                let q = lemma_mid(prolog_declaring(x2), cat(el2, m), t, 0, n);
                let r = lemma_mid(el2, m, t, q, n);
                lemma_declaring_with(x2);
                crate::entwalk::lemma_ein_sub(declared_names(x2), declared_names(x2));
                crate::entwalk::lemma_ein_element_in(declared_names(x2));
                assert(p_element()(t.subrange(q, r)));
                assert(doc_split_raw(t, x2, q, r));
                lemma_doc_split_unique(t, x, i, j, x2, q, r);
            }
        }
    }
}

} // verus!

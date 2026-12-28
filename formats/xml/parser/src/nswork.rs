//! The namespace stages' work (T4b): the namespace constraints' pass (`nsx::wk`), namespace
//! processing's (`nsproc::pk`) and their setup (`nsx::setup_cost`) are within a constant times the
//! tree's weight (`interp::wsim::esum`, which counts each start event's element type, decision 0022)
//! times one more than a logarithm `g` of the tables' sizes.
//!
//! Every per-attribute term costs `(clog + 1)` times its name or value, and a few steps; so a start
//! event costs a constant times `(g + 1)` times its weight, and the events add up.

#[cfg(verus_only)]
use crate::sortnames::clog;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::content::Event as TEvent;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::wsim::{esum, waf, wdf};
#[cfg(verus_only)]
use pruvo_xml_spec::tree::RawAttribute;
use vstd::prelude::*;

verus! {

/// `r · a <= (g + 1) · c · a` for a rate `r <= c (g + 1)`.
proof fn lemma_rate(r: int, a: int, c: int, g: int)
    requires
        0 <= r <= c * (g + 1),
        0 <= a,
        0 <= g,
    ensures
        r * a <= c * ((g + 1) * a),
{
    assert(r * a <= c * ((g + 1) * a)) by (nonlinear_arith)
        requires
            0 <= r <= c * (g + 1),
            0 <= a,
    ;
}

/// The attributes' names, each with one (`nsuniq::ksz`), are within their weight (`nsptab::avsz`).
pub proof fn lemma_ksz_le(a: Seq<RawAttribute>, k: int)
    requires
        0 <= k <= a.len(),
    ensures
        crate::nsuniq::ksz(a, k) <= crate::nsptab::avsz(a, k),
        k <= crate::nsuniq::ksz(a, k),
    decreases k,
{
    if k > 0 {
        lemma_ksz_le(a, k - 1);
    }
}

/// Declarations' checks (`nstag::decl_cost`) are within `50 (g + 1)` per unit of weight.
pub proof fn lemma_decl_le(m: nat, mu: nat, a: Seq<RawAttribute>, k: int, g: nat)
    requires
        0 <= k <= a.len(),
        clog(m) <= g,
        clog(mu) <= g,
    ensures
        crate::nstag::decl_cost(m, mu, a, k) <= 50 * ((g + 1) * crate::nsptab::avsz(a, k)),
    decreases k,
{
    if k > 0 {
        lemma_decl_le(m, mu, a, k - 1, g);
        let x = a[k - 1];
        let nl = x.name.len() as int;
        let vl = x.value.len() as int;
        let gi = g as int;
        let w = nl + vl + 1;
        lemma_rate((clog(m) + 1) as int, nl + 4, 1, gi);
        lemma_rate((clog(mu) + 1) as int, vl + 4, 1, gi);
        assert((gi + 1) * (nl + 4) + (gi + 1) * (vl + 4) + 4 * vl + 31 <= 50 * ((gi + 1) * w)) by (nonlinear_arith)
            requires
                w == nl + vl + 1,
                nl >= 0,
                vl >= 0,
                gi >= 0,
        ;
        let a0 = crate::nsptab::avsz(a, k - 1) as int;
        assert(50 * ((gi + 1) * a0) + 50 * ((gi + 1) * w) == 50 * ((gi + 1) * (a0 + w))) by (nonlinear_arith);
    }
}

/// Prefix Declared on the attributes' names (`nsstart::dsum`) is within `30 (g + 1)` per name.
pub proof fn lemma_dsum_le(m: nat, a: Seq<RawAttribute>, k: int, g: nat)
    requires
        0 <= k <= a.len(),
        clog(m) <= g,
    ensures
        crate::nsstart::dsum(m, a, k) <= 30 * ((g + 1) * crate::nsuniq::ksz(a, k)),
    decreases k,
{
    if k > 0 {
        lemma_dsum_le(m, a, k - 1, g);
        let nl = a[k - 1].name.len() as int;
        let gi = g as int;
        lemma_rate((clog(m) + 1) as int, nl + 4, 1, gi);
        assert((gi + 1) * (nl + 4) + nl + 21 <= 30 * ((gi + 1) * (nl + 1))) by (nonlinear_arith)
            requires
                nl >= 0,
                gi >= 0,
        ;
        let a0 = crate::nsuniq::ksz(a, k - 1) as int;
        assert(30 * ((gi + 1) * a0) + 30 * ((gi + 1) * (nl + 1)) == 30 * ((gi + 1) * (a0 + nl + 1))) by (nonlinear_arith);
    }
}

/// The attributes' keys (`nsuniq::key_cost`) are within `20 (g + 1)` per name.
pub proof fn lemma_key_le(m: nat, a: Seq<RawAttribute>, k: int, g: nat)
    requires
        0 <= k <= a.len(),
        clog(m) <= g,
    ensures
        crate::nsuniq::key_cost(m, a, k) <= 20 * ((g + 1) * crate::nsuniq::ksz(a, k)),
    decreases k,
{
    if k > 0 {
        lemma_key_le(m, a, k - 1, g);
        let nl = a[k - 1].name.len() as int;
        let gi = g as int;
        lemma_rate((clog(m) + 1) as int, nl + 4, 1, gi);
        assert((gi + 1) * (nl + 4) + 4 * nl + 12 <= 20 * ((gi + 1) * (nl + 1))) by (nonlinear_arith)
            requires
                nl >= 0,
                gi >= 0,
        ;
        let a0 = crate::nsuniq::ksz(a, k - 1) as int;
        assert(20 * ((gi + 1) * a0) + 20 * ((gi + 1) * (nl + 1)) == 20 * ((gi + 1) * (a0 + nl + 1))) by (nonlinear_arith);
    }
}

/// Namespace processing's names (`nsproc::acost`) are within `400 (g + 1)` per name.
pub proof fn lemma_acost_le(m: nat, a: Seq<RawAttribute>, k: int, g: nat)
    requires
        0 <= k <= a.len(),
        clog(m) <= g,
    ensures
        crate::nsproc::acost(m, a, k) <= 400 * ((g + 1) * crate::nsuniq::ksz(a, k)),
    decreases k,
{
    if k > 0 {
        lemma_acost_le(m, a, k - 1, g);
        let nl = a[k - 1].name.len() as int;
        let gi = g as int;
        lemma_rate((clog(m) + 1) as int, nl + 4, 1, gi);
        assert((gi + 1) * (nl + 4) + 9 * nl + 380 <= 400 * ((gi + 1) * (nl + 1))) by (nonlinear_arith)
            requires
                nl >= 0,
                gi >= 0,
        ;
        let a0 = crate::nsuniq::ksz(a, k - 1) as int;
        assert(400 * ((gi + 1) * a0) + 400 * ((gi + 1) * (nl + 1)) == 400 * ((gi + 1) * (a0 + nl + 1))) by (nonlinear_arith);
    }
}

/// A start event's weight: its element type's length after the first character, one, and its
/// attributes'.
pub open spec fn sw(n: Seq<u32>, a: Seq<RawAttribute>) -> nat {
    pruvo_xml_spec::interp::wsim::nl(n) + 1 + crate::nsptab::avsz(a, a.len() as int)
}

/// **A start tag's namespace constraints** (`nsstart::tag_cost`, with the attributes' count and
/// eight steps) are within `800 (g + 1)` times its weight.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_tag_le(m: nat, mu: nat, n: Seq<u32>, a: Seq<RawAttribute>, g: nat)
    requires
        clog(m) <= g,
        clog(mu) <= g,
        clog(a.len() as nat) <= g,
    ensures
        8 + crate::nsstart::tag_cost(m, mu, n, a) + a.len() <= 800 * ((g + 1) * sw(n, a)),
{
    let k = a.len() as int;
    let av = crate::nsptab::avsz(a, k) as int;
    let ks = crate::nsuniq::ksz(a, k) as int;
    let gi = g as int;
    let ln = n.len() as int;
    let w = sw(n, a) as int;
    lemma_ksz_le(a, k);
    lemma_decl_le(m, mu, a, k, g);
    lemma_dsum_le(m, a, k, g);
    lemma_key_le(m, a, k, g);
    assert(ln + 1 <= 2 * w);
    lemma_rate((clog(m) + 1) as int, ln + 4, 1, gi);
    let sb = crate::sortnames::sort_bound((ks + 2 * k) as nat, k as nat) as int;
    assert(sb == 20 * (ks + 2 * k + k) * (clog(k as nat) + 1) + 24 * k + 1);
    lemma_rate((clog(k as nat) + 1) as int, ks + 3 * k, 1, gi);
    assert(20 * (ks + 2 * k + k) * (clog(k as nat) + 1) == 20 * ((clog(k as nat) + 1) * (ks + 3 * k))) by (nonlinear_arith);
    assert(50 * ((gi + 1) * av) + 30 * ((gi + 1) * ks) + 20 * ((gi + 1) * ks) + 20 * ((gi + 1) * (ks + 3 * k)) + (gi + 1) * (ln + 4)
        <= 200 * ((gi + 1) * w)) by (nonlinear_arith)
        requires
            0 <= k <= ks <= av,
            0 <= ln,
            ln + 1 <= 2 * w,
            av + 1 <= w,
            gi >= 0,
    ;
    assert(90 * k + ln + 20 + 24 * k + 1 + ks + 4 * k + 12 + 8 + k <= 200 * w) by (nonlinear_arith)
        requires
            0 <= k <= ks <= av,
            0 <= ln,
            ln + 1 <= 2 * w,
            av + 1 <= w,
    ;
    assert(200 * w <= 200 * ((gi + 1) * w)) by (nonlinear_arith)
        requires
            w >= 0,
            gi >= 0,
    ;
}

/// **A start event's namespace processing** (`nsproc::pk`'s term) is within `1000 (g + 1)` times
/// its weight.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_ptag_le(m: nat, mu: nat, n: Seq<u32>, a: Seq<RawAttribute>, g: nat)
    requires
        clog(m) <= g,
        clog(mu) <= g,
    ensures
        8 + crate::nstag::decl_cost(m, mu, a, a.len() as int) + crate::nsproc::nm_cost(m, n) + crate::nsproc::acost(m, a, a.len() as int) + 5
            * a.len() + 8 <= 1000 * ((g + 1) * sw(n, a)),
{
    let k = a.len() as int;
    let av = crate::nsptab::avsz(a, k) as int;
    let ks = crate::nsuniq::ksz(a, k) as int;
    let gi = g as int;
    let ln = n.len() as int;
    let w = sw(n, a) as int;
    lemma_ksz_le(a, k);
    lemma_decl_le(m, mu, a, k, g);
    lemma_acost_le(m, a, k, g);
    assert(ln + 1 <= 2 * w);
    lemma_rate((clog(m) + 1) as int, ln + 4, 1, gi);
    assert(50 * ((gi + 1) * av) + 400 * ((gi + 1) * ks) + (gi + 1) * (ln + 4) <= 500 * ((gi + 1) * w)) by (nonlinear_arith)
        requires
            0 <= k <= ks <= av,
            0 <= ln,
            ln + 1 <= 2 * w,
            av + 1 <= w,
            gi >= 0,
    ;
    assert(9 * ln + 80 + 5 * k + 16 <= 500 * ((gi + 1) * w)) by (nonlinear_arith)
        requires
            0 <= k <= av,
            0 <= ln,
            ln + 1 <= 2 * w,
            av + 1 <= w,
            gi >= 0,
    ;
}


/// A start event's weight is its spec weight (`wsim::wa` and `wsim::wd`).
pub proof fn lemma_sw(n: Seq<u32>, a: Seq<RawAttribute>)
    ensures
        sw(n, a) == pruvo_xml_spec::interp::wsim::wa(TEvent::Start(n, a)) + pruvo_xml_spec::interp::wsim::wd(TEvent::Start(n, a)),
{
    crate::sizes::lemma_avsz(a, a.len() as int);
}

/// Every start event among `e[..i]` has at most `2^g` attributes.
pub open spec fn atts_log_ok(e: Seq<TEvent>, i: int, g: nat) -> bool {
    forall|j: int|
        0 <= j < i ==> match #[trigger] e[j] {
            TEvent::Start(_, a) => clog(a.len() as nat) <= g,
            _ => true,
        }
}

/// **The namespace constraints' pass** (`nsx::wk`) over `e[..i]` is within `800 (g + 1)` times the
/// events' weight.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_wk_le(m: nat, mu: nat, e: Seq<TEvent>, i: int, g: nat)
    requires
        0 <= i <= e.len(),
        clog(m) <= g,
        clog(mu) <= g,
        atts_log_ok(e, i, g),
    ensures
        crate::nsx::wk(m, mu, e, i) <= 800 * ((g + 1) * (esum(waf(), e.subrange(0, i)) + esum(wdf(), e.subrange(0, i)))),
    decreases i,
{
    let gi = g as int;
    if i == 0 {
        assert(e.subrange(0, 0) =~= Seq::<TEvent>::empty());
    } else {
        lemma_wk_le(m, mu, e, i - 1, g);
        let ev = e[i - 1];
        let p = e.subrange(0, i - 1);
        assert(e.subrange(0, i) =~= p + seq![ev]);
        pruvo_xml_spec::interp::wsim::lemma_esum_cat(waf(), p, seq![ev]);
        pruvo_xml_spec::interp::wsim::lemma_esum_cat(wdf(), p, seq![ev]);
        pruvo_xml_spec::interp::wsim::lemma_esum_one(waf(), ev);
        pruvo_xml_spec::interp::wsim::lemma_esum_one(wdf(), ev);
        let w0 = esum(waf(), p) + esum(wdf(), p);
        let w1 = pruvo_xml_spec::interp::wsim::wa(ev) + pruvo_xml_spec::interp::wsim::wd(ev);
        match ev {
            TEvent::Start(n, a) => {
                assert(clog(a.len() as nat) <= g);
                lemma_tag_le(m, mu, n, a, g);
                lemma_sw(n, a);
            },
            _ => {
                assert(w1 == 1);
                assert(8 <= 800 * ((gi + 1) * 1)) by (nonlinear_arith)
                    requires
                        gi >= 0,
                ;
            },
        }
        assert(800 * ((gi + 1) * w0) + 800 * ((gi + 1) * w1) == 800 * ((gi + 1) * (w0 + w1))) by (nonlinear_arith);
    }
}

/// **Namespace processing** (`nsproc::pk`) over `e[..i]` is within `1000 (g + 1)` times the events'
/// weight.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_pk_le(m: nat, mu: nat, e: Seq<TEvent>, i: int, g: nat)
    requires
        0 <= i <= e.len(),
        clog(m) <= g,
        clog(mu) <= g,
    ensures
        crate::nsproc::pk(m, mu, e, i) <= 1000 * ((g + 1) * (esum(waf(), e.subrange(0, i)) + esum(wdf(), e.subrange(0, i)))),
    decreases i,
{
    let gi = g as int;
    if i == 0 {
        assert(e.subrange(0, 0) =~= Seq::<TEvent>::empty());
    } else {
        lemma_pk_le(m, mu, e, i - 1, g);
        let ev = e[i - 1];
        let p = e.subrange(0, i - 1);
        assert(e.subrange(0, i) =~= p + seq![ev]);
        pruvo_xml_spec::interp::wsim::lemma_esum_cat(waf(), p, seq![ev]);
        pruvo_xml_spec::interp::wsim::lemma_esum_cat(wdf(), p, seq![ev]);
        pruvo_xml_spec::interp::wsim::lemma_esum_one(waf(), ev);
        pruvo_xml_spec::interp::wsim::lemma_esum_one(wdf(), ev);
        let w0 = esum(waf(), p) + esum(wdf(), p);
        let w1 = pruvo_xml_spec::interp::wsim::wa(ev) + pruvo_xml_spec::interp::wsim::wd(ev);
        match ev {
            TEvent::Start(n, a) => {
                lemma_ptag_le(m, mu, n, a, g);
                lemma_sw(n, a);
            },
            _ => {
                assert(w1 == 1);
                assert(8 <= 1000 * ((gi + 1) * 1)) by (nonlinear_arith)
                    requires
                        gi >= 0,
                ;
            },
        }
        assert(1000 * ((gi + 1) * w0) + 1000 * ((gi + 1) * w1) == 1000 * ((gi + 1) * (w0 + w1))) by (nonlinear_arith);
    }
}

/// **The setup** (`nsx::setup_cost`) of `w` is within `400 (w + 40) (clog(w + 40) + 1)`.
pub proof fn lemma_setup_le(w: nat)
    ensures
        crate::nsx::setup_cost(w) <= 400 * ((w + 40) * (clog(w + 40) + 1)),
{
    let n = (w + 40) as int;
    let c = clog((w + 40) as nat) as int;
    assert(crate::sortnames::sort_bound((3 * n) as nat, n as nat) == 20 * (3 * n + n) * (c + 1) + 24 * n + 1);
    assert(2 * (20 * (3 * n + n) * (c + 1) + 24 * n + 1) + 140 * n + 500 <= 400 * (n * (c + 1))) by (nonlinear_arith)
        requires
            n >= 40,
            c >= 0,
    ;
}


/// Each start event among `e[..i]` has at most `vsz(e, i)` attributes.
pub proof fn lemma_vsz_atts(e: Seq<TEvent>, i: int)
    requires
        0 <= i <= e.len(),
    ensures
        forall|j: int|
            0 <= j < i ==> match #[trigger] e[j] {
                TEvent::Start(_, a) => a.len() <= crate::nsptab::vsz(e, i),
                _ => true,
            },
    decreases i,
{
    if i > 0 {
        lemma_vsz_atts(e, i - 1);
        match e[i - 1] {
            TEvent::Start(_, a) => {
                lemma_ksz_le(a, a.len() as int);
            },
            _ => {},
        }
    }
}

/// The namespace stages' share of `docresult::tail_cost`: the constraints' setup and pass, and,
/// when it ran, the model's.
pub open spec fn ns_cost(t: Seq<u32>, d: crate::docresult::Tail) -> int {
    let w = crate::nsptab::vsz(d.evs, d.evs.len() as int);
    (crate::nsx::setup_cost(w) + crate::nsx::wk(d.m1, d.mu1, d.evs, d.evs.len() as int) + 1 + if d.model {
        crate::docmodelx::model_cost(t.len()) + crate::nsx::setup_cost(w) + crate::nsproc::pk(d.m2, d.mu2, d.evs, d.evs.len() as int) + 50
            * d.rs + 3
    } else {
        0
    }) as int
}

/// **The namespace stages are within the tree's weight bound**: on a document the cascade passes,
/// with `W = 3 (|t| + max_size)`, the namespace stages' share is within
/// `3000 (W + |t| + rs + 41) (clog(W + 41) + 1)`.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
pub proof fn lemma_ns_le(s0: Seq<u32>, b: pruvo_xml_spec::expansion::Budget, d: crate::docresult::Tail)
    requires
        crate::cascade::upto_limits(s0, b) is None,
        crate::docresult::tail_ok(pruvo_xml_spec::normalize::le_norm(s0), s0, d),
        d.ran,
    ensures
        ({
            let t = pruvo_xml_spec::normalize::le_norm(s0);
            let wb = 3 * t.len() + 3 * b.max_size;
            ns_cost(t, d) <= 3000 * ((wb + t.len() + d.rs + 41) * (clog((wb + 41) as nat) + 1))
        }),
{
    hide(crate::nsx::setup_cost);
    hide(crate::nsx::wk);
    hide(crate::nsproc::pk);
    hide(crate::cascade::upto_limits);
    hide(pruvo_xml_spec::tree::doc_tree);
    hide(esum);
    let t = pruvo_xml_spec::normalize::le_norm(s0);
    let wb = 3 * t.len() + 3 * b.max_size;
    let ev = d.evs;
    let n = ev.len() as int;
    let e = choose|e: pruvo_xml_spec::tree::RawElement| #[trigger] pruvo_xml_spec::tree::doc_tree(s0, e) && d.evs == pruvo_xml_spec::interp::content::ser_node(
        pruvo_xml_spec::tree::RawNode::Element(e),
    );
    crate::sizes::lemma_ev_weight(s0, b, e, ev);
    let we = esum(waf(), ev) + esum(wdf(), ev);
    let w = crate::nsptab::vsz(ev, n);
    assert(ev.subrange(0, n) =~= ev);
    assert(w <= we && we <= wb);
    let g = clog((wb + 41) as nat);
    crate::sortnames::lemma_clog_mono(d.m1, (wb + 41) as nat);
    crate::sortnames::lemma_clog_mono(d.mu1, (wb + 41) as nat);
    crate::sortnames::lemma_clog_mono((w + 40) as nat, (wb + 41) as nat);
    lemma_vsz_atts(ev, n);
    assert forall|j: int| 0 <= j < n implies match #[trigger] ev[j] {
        TEvent::Start(_, a) => clog(a.len() as nat) <= g,
        _ => true,
    } by {
        match ev[j] {
            TEvent::Start(_, a) => {
                crate::sortnames::lemma_clog_mono(a.len() as nat, (wb + 41) as nat);
            },
            _ => {},
        }
    }
    lemma_wk_le(d.m1, d.mu1, ev, n, g);
    lemma_setup_le(w);
    let gi = g as int;
    let tl = t.len() as int;
    let wbi = wb as int;
    let rs = d.rs as int;
    let wei = we as int;
    let wi = w as int;
    let c40 = clog((w + 40) as nat) as int;
    assert(400 * ((wi + 40) * (c40 + 1)) <= 400 * ((wbi + 41) * (gi + 1))) by (nonlinear_arith)
        requires
            0 <= wi <= wbi,
            0 <= c40 <= gi,
    ;
    assert(800 * ((gi + 1) * wei) <= 800 * ((wbi + 41) * (gi + 1))) by (nonlinear_arith)
        requires
            0 <= wei <= wbi,
            gi >= 0,
    ;
    if d.model {
        crate::sortnames::lemma_clog_mono(d.m2, (wb + 41) as nat);
        crate::sortnames::lemma_clog_mono(d.mu2, (wb + 41) as nat);
        lemma_pk_le(d.m2, d.mu2, ev, n, g);
        assert(1000 * ((gi + 1) * wei) <= 1000 * ((wbi + 41) * (gi + 1))) by (nonlinear_arith)
            requires
                0 <= wei <= wbi,
                gi >= 0,
        ;
    }
    assert(2600 * ((wbi + 41) * (gi + 1)) + 180 * tl + 120 + 50 * rs + 4 <= 3000 * ((wbi + tl + rs + 41) * (gi + 1))) by (nonlinear_arith)
        requires
            wbi >= 0,
            tl >= 0,
            rs >= 0,
            gi >= 0,
    ;
}

} // verus!

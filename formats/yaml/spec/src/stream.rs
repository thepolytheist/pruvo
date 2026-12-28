//! YAML 1.2.2 chapter 9, Document Stream Productions: [202] to [211].

#[cfg(verus_only)]
use crate::block::*;
#[cfg(verus_only)]
use crate::chars::*;
#[cfg(verus_only)]
use crate::structures::*;
#[cfg(verus_only)]
use crate::tree::*;
#[cfg(verus_only)]
use pruvo_core::context::*;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

// --- §9.1 Documents -------------------------------------------------------------------------------

/// [202] `l-document-prefix`: `c-byte-order-mark? l-comment*`.
pub open spec fn p_l_document_prefix() -> P {
    g_cat(g_opt(skip(|c: u32| is_c_byte_order_mark(c))), g_star(p_l_comment()))
}

/// [203] `c-directives-end`: `"---"`.
pub open spec fn p_c_directives_end() -> P {
    g_lit(str("---"))
}

/// [204] `c-document-end`: `"..."`.
pub open spec fn p_c_document_end() -> P {
    g_lit(str("..."))
}

/// [205] `l-document-suffix`: `c-document-end s-l-comments`.
pub open spec fn p_l_document_suffix() -> P {
    g_cat(p_c_document_end(), p_s_l_comments())
}

/// [206] `c-forbidden`: `<start-of-line> ( c-directives-end | c-document-end ) ( b-char | s-white |
/// <end-of-input> )`.
pub open spec fn p_c_forbidden() -> P {
    cat3(
        start_of_line(),
        g_alt(p_c_directives_end(), p_c_document_end()),
        alt3(skip(|c: u32| is_b_char(c)), skip(|c: u32| is_s_white(c)), g_end()),
    )
}

/// [207] `l-bare-document`: `s-l+block-node(-1,BLOCK-IN)`, "excluding c-forbidden content": the document
/// sees no text from the first line that is `c-forbidden` on.
pub open spec fn p_l_bare_document() -> P {
    g_until(
        |t: Seq<u32>, i: int| matches_from(p_c_forbidden(), t, i),
        p_s_l_block_node()(-1, Ctx::BlockIn),
    )
}

/// [208] `l-explicit-document`: `c-directives-end ( l-bare-document | ( e-node s-l-comments ) )`.
pub open spec fn p_l_explicit_document() -> P {
    g_cat(p_c_directives_end(), g_alt(p_l_bare_document(), e_node_comments()))
}

/// [209] `l-directive-document`: `l-directive+ l-explicit-document`.
pub open spec fn p_l_directive_document() -> P {
    g_cat(g_plus(p_l_directive()), p_l_explicit_document())
}

// --- §9.2 Streams ---------------------------------------------------------------------------------

/// [210] `l-any-document`: `l-directive-document | l-explicit-document | l-bare-document`.
pub open spec fn p_l_any_document() -> P {
    document(alt3(p_l_directive_document(), p_l_explicit_document(), p_l_bare_document()))
}

/// [211] `l-yaml-stream`: `l-document-prefix* l-any-document? ( ( l-document-suffix+ l-document-prefix*
/// l-any-document? ) | c-byte-order-mark | l-comment | l-explicit-document )*`.
pub open spec fn p_l_yaml_stream() -> P {
    cat3(
        g_star(p_l_document_prefix()),
        g_opt(p_l_any_document()),
        g_star(
            alt4(
                cat3(
                    g_plus(p_l_document_suffix()),
                    g_star(p_l_document_prefix()),
                    g_opt(p_l_any_document()),
                ),
                skip(|c: u32| is_c_byte_order_mark(c)),
                p_l_comment(),
                document(p_l_explicit_document()),
            ),
        ),
    )
}

/// `ds` are the documents that the text `t` writes, by some reading of it.
pub open spec fn writes(t: Seq<u32>, ds: Seq<Document>) -> bool {
    p_l_yaml_stream()(t, 0, t.len() as int, documents(ds))
}

} // verus!

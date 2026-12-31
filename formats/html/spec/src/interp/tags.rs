//! What each list of names in the tree builder's spec means, for the proofs of [`super::stack`] and
//! [`super::whole`]. Written out by a program from the lists; Verus checks every line.

#[cfg(verus_only)]
use crate::tree::names;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

/// The elements that the proofs tell apart.
pub enum Class {
    Html,
    Head,
    Template,
    Frameset,
    /// `td` or `th`.
    Cell,
    Table,
    Noscript,
    /// An element whose end tag is implied.
    Implied,
    Other,
}

/// The class of the HTML elements with the name `x`.
pub closed spec fn class(x: Seq<u32>) -> Class {
    if x == str("html") {
        Class::Html
    } else if x == str("head") {
        Class::Head
    } else if x == str("template") {
        Class::Template
    } else if x == str("frameset") {
        Class::Frameset
    } else if x == str("td") || x == str("th") {
        Class::Cell
    } else if x == str("table") {
        Class::Table
    } else if x == str("noscript") {
        Class::Noscript
    } else if x == str("dd") || x == str("dt") || x == str("li") || x == str("optgroup") || x == str("option") || x == str("p") || x == str("rb") || x == str("rp") || x == str("rt") || x == str("rtc") {
        Class::Implied
    } else {
        Class::Other
    }
}

proof fn lemma_classes_differ()
    ensures
        class(str("html")) is Html,
        class(str("head")) is Head,
        class(str("template")) is Template,
        class(str("frameset")) is Frameset,
        class(str("td")) is Cell,
        class(str("th")) is Cell,
        class(str("table")) is Table,
        class(str("noscript")) is Noscript,
        class(str("dd")) is Implied,
        class(str("dt")) is Implied,
        class(str("li")) is Implied,
        class(str("optgroup")) is Implied,
        class(str("option")) is Implied,
        class(str("p")) is Implied,
        class(str("rb")) is Implied,
        class(str("rp")) is Implied,
        class(str("rt")) is Implied,
        class(str("rtc")) is Implied,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    assert(str("head")[1] != str("html")[1]);
    assert(str("frameset")[0] != str("template")[0]);
    assert(str("frameset")[0] != str("noscript")[0]);
    assert(str("frameset")[0] != str("optgroup")[0]);
    assert(str("td")[1] != str("th")[1]);
    assert(str("noscript")[0] != str("template")[0]);
    assert(str("noscript")[0] != str("optgroup")[0]);
    assert(str("dd")[0] != str("td")[0]);
    assert(str("dd")[0] != str("th")[0]);
    assert(str("dd")[1] != str("dt")[1]);
    assert(str("dd")[0] != str("li")[0]);
    assert(str("dd")[0] != str("rb")[0]);
    assert(str("dd")[0] != str("rp")[0]);
    assert(str("dd")[0] != str("rt")[0]);
    assert(str("dt")[0] != str("td")[0]);
    assert(str("dt")[0] != str("th")[0]);
    assert(str("dt")[0] != str("li")[0]);
    assert(str("dt")[0] != str("rb")[0]);
    assert(str("dt")[0] != str("rp")[0]);
    assert(str("dt")[0] != str("rt")[0]);
    assert(str("li")[0] != str("td")[0]);
    assert(str("li")[0] != str("th")[0]);
    assert(str("li")[0] != str("rb")[0]);
    assert(str("li")[0] != str("rp")[0]);
    assert(str("li")[0] != str("rt")[0]);
    assert(str("optgroup")[0] != str("template")[0]);
    assert(str("rb")[0] != str("td")[0]);
    assert(str("rb")[0] != str("th")[0]);
    assert(str("rb")[1] != str("rp")[1]);
    assert(str("rb")[1] != str("rt")[1]);
    assert(str("rp")[0] != str("td")[0]);
    assert(str("rp")[0] != str("th")[0]);
    assert(str("rp")[1] != str("rt")[1]);
    assert(str("rt")[0] != str("td")[0]);
    assert(str("rt")[0] != str("th")[0]);
}

proof fn lemma_name_0()
    ensures
        class(str("a")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("a");
    assert(str("a").len() == 1);
    assert(str("a")[0] != str("p")[0]);
}

proof fn lemma_name_1()
    ensures
        class(str("address")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("address");
    assert(str("address").len() == 7);
}

proof fn lemma_name_2()
    ensures
        class(str("annotation-xml")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("annotation-xml");
    assert(str("annotation-xml").len() == 14);
}

proof fn lemma_name_3()
    ensures
        class(str("applet")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("applet");
    assert(str("applet").len() == 6);
    assert(str("applet")[0] != str("option")[0]);
}

proof fn lemma_name_4()
    ensures
        class(str("area")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("area");
    assert(str("area").len() == 4);
    assert(str("area")[0] != str("html")[0]);
    assert(str("area")[0] != str("head")[0]);
}

proof fn lemma_name_5()
    ensures
        class(str("article")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("article");
    assert(str("article").len() == 7);
}

proof fn lemma_name_6()
    ensures
        class(str("aside")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("aside");
    assert(str("aside").len() == 5);
    assert(str("aside")[0] != str("table")[0]);
}

proof fn lemma_name_7()
    ensures
        class(str("b")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("b");
    assert(str("b").len() == 1);
    assert(str("b")[0] != str("p")[0]);
}

proof fn lemma_name_8()
    ensures
        class(str("base")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("base");
    assert(str("base").len() == 4);
    assert(str("base")[0] != str("html")[0]);
    assert(str("base")[0] != str("head")[0]);
}

proof fn lemma_name_9()
    ensures
        class(str("basefont")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("basefont");
    assert(str("basefont").len() == 8);
    assert(str("basefont")[0] != str("template")[0]);
    assert(str("basefont")[0] != str("frameset")[0]);
    assert(str("basefont")[0] != str("noscript")[0]);
    assert(str("basefont")[0] != str("optgroup")[0]);
}

proof fn lemma_name_10()
    ensures
        class(str("bgsound")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("bgsound");
    assert(str("bgsound").len() == 7);
}

proof fn lemma_name_11()
    ensures
        class(str("big")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("big");
    assert(str("big").len() == 3);
    assert(str("big")[0] != str("rtc")[0]);
}

proof fn lemma_name_12()
    ensures
        class(str("blockquote")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("blockquote");
    assert(str("blockquote").len() == 10);
}

proof fn lemma_name_13()
    ensures
        class(str("body")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("body");
    assert(str("body").len() == 4);
    assert(str("body")[0] != str("html")[0]);
    assert(str("body")[0] != str("head")[0]);
}

proof fn lemma_name_14()
    ensures
        class(str("br")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("br");
    assert(str("br").len() == 2);
    assert(str("br")[0] != str("td")[0]);
    assert(str("br")[0] != str("th")[0]);
    assert(str("br")[0] != str("dd")[0]);
    assert(str("br")[0] != str("dt")[0]);
    assert(str("br")[0] != str("li")[0]);
    assert(str("br")[0] != str("rb")[0]);
    assert(str("br")[0] != str("rp")[0]);
    assert(str("br")[0] != str("rt")[0]);
}

proof fn lemma_name_15()
    ensures
        class(str("button")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("button");
    assert(str("button").len() == 6);
    assert(str("button")[0] != str("option")[0]);
}

proof fn lemma_name_16()
    ensures
        class(str("caption")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("caption");
    assert(str("caption").len() == 7);
}

proof fn lemma_name_17()
    ensures
        class(str("center")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("center");
    assert(str("center").len() == 6);
    assert(str("center")[0] != str("option")[0]);
}

proof fn lemma_name_18()
    ensures
        class(str("code")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("code");
    assert(str("code").len() == 4);
    assert(str("code")[0] != str("html")[0]);
    assert(str("code")[0] != str("head")[0]);
}

proof fn lemma_name_19()
    ensures
        class(str("col")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("col");
    assert(str("col").len() == 3);
    assert(str("col")[0] != str("rtc")[0]);
}

proof fn lemma_name_20()
    ensures
        class(str("colgroup")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("colgroup");
    assert(str("colgroup").len() == 8);
    assert(str("colgroup")[0] != str("template")[0]);
    assert(str("colgroup")[0] != str("frameset")[0]);
    assert(str("colgroup")[0] != str("noscript")[0]);
    assert(str("colgroup")[0] != str("optgroup")[0]);
}

proof fn lemma_name_21()
    ensures
        class(str("color")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("color");
    assert(str("color").len() == 5);
    assert(str("color")[0] != str("table")[0]);
}

proof fn lemma_name_22()
    ensures
        class(str("desc")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("desc");
    assert(str("desc").len() == 4);
    assert(str("desc")[0] != str("html")[0]);
    assert(str("desc")[0] != str("head")[0]);
}

proof fn lemma_name_23()
    ensures
        class(str("details")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("details");
    assert(str("details").len() == 7);
}

proof fn lemma_name_24()
    ensures
        class(str("dialog")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("dialog");
    assert(str("dialog").len() == 6);
    assert(str("dialog")[0] != str("option")[0]);
}

proof fn lemma_name_25()
    ensures
        class(str("dir")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("dir");
    assert(str("dir").len() == 3);
    assert(str("dir")[0] != str("rtc")[0]);
}

proof fn lemma_name_26()
    ensures
        class(str("div")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("div");
    assert(str("div").len() == 3);
    assert(str("div")[0] != str("rtc")[0]);
}

proof fn lemma_name_27()
    ensures
        class(str("dl")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("dl");
    assert(str("dl").len() == 2);
    assert(str("dl")[0] != str("td")[0]);
    assert(str("dl")[0] != str("th")[0]);
    assert(str("dl")[1] != str("dd")[1]);
    assert(str("dl")[1] != str("dt")[1]);
    assert(str("dl")[0] != str("li")[0]);
    assert(str("dl")[0] != str("rb")[0]);
    assert(str("dl")[0] != str("rp")[0]);
    assert(str("dl")[0] != str("rt")[0]);
}

proof fn lemma_name_28()
    ensures
        class(str("em")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("em");
    assert(str("em").len() == 2);
    assert(str("em")[0] != str("td")[0]);
    assert(str("em")[0] != str("th")[0]);
    assert(str("em")[0] != str("dd")[0]);
    assert(str("em")[0] != str("dt")[0]);
    assert(str("em")[0] != str("li")[0]);
    assert(str("em")[0] != str("rb")[0]);
    assert(str("em")[0] != str("rp")[0]);
    assert(str("em")[0] != str("rt")[0]);
}

proof fn lemma_name_29()
    ensures
        class(str("embed")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("embed");
    assert(str("embed").len() == 5);
    assert(str("embed")[0] != str("table")[0]);
}

proof fn lemma_name_30()
    ensures
        class(str("face")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("face");
    assert(str("face").len() == 4);
    assert(str("face")[0] != str("html")[0]);
    assert(str("face")[0] != str("head")[0]);
}

proof fn lemma_name_31()
    ensures
        class(str("fieldset")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("fieldset");
    assert(str("fieldset").len() == 8);
    assert(str("fieldset")[0] != str("template")[0]);
    assert(str("fieldset")[1] != str("frameset")[1]);
    assert(str("fieldset")[0] != str("noscript")[0]);
    assert(str("fieldset")[0] != str("optgroup")[0]);
}

proof fn lemma_name_32()
    ensures
        class(str("figcaption")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("figcaption");
    assert(str("figcaption").len() == 10);
}

proof fn lemma_name_33()
    ensures
        class(str("figure")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("figure");
    assert(str("figure").len() == 6);
    assert(str("figure")[0] != str("option")[0]);
}

proof fn lemma_name_34()
    ensures
        class(str("font")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("font");
    assert(str("font").len() == 4);
    assert(str("font")[0] != str("html")[0]);
    assert(str("font")[0] != str("head")[0]);
}

proof fn lemma_name_35()
    ensures
        class(str("footer")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("footer");
    assert(str("footer").len() == 6);
    assert(str("footer")[0] != str("option")[0]);
}

proof fn lemma_name_36()
    ensures
        class(str("foreignObject")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("foreignObject");
    assert(str("foreignObject").len() == 13);
}

proof fn lemma_name_37()
    ensures
        class(str("form")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("form");
    assert(str("form").len() == 4);
    assert(str("form")[0] != str("html")[0]);
    assert(str("form")[0] != str("head")[0]);
}

proof fn lemma_name_38()
    ensures
        class(str("frame")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("frame");
    assert(str("frame").len() == 5);
    assert(str("frame")[0] != str("table")[0]);
}

proof fn lemma_name_39()
    ensures
        class(str("h1")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("h1");
    assert(str("h1").len() == 2);
    assert(str("h1")[0] != str("td")[0]);
    assert(str("h1")[0] != str("th")[0]);
    assert(str("h1")[0] != str("dd")[0]);
    assert(str("h1")[0] != str("dt")[0]);
    assert(str("h1")[0] != str("li")[0]);
    assert(str("h1")[0] != str("rb")[0]);
    assert(str("h1")[0] != str("rp")[0]);
    assert(str("h1")[0] != str("rt")[0]);
}

proof fn lemma_name_40()
    ensures
        class(str("h2")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("h2");
    assert(str("h2").len() == 2);
    assert(str("h2")[0] != str("td")[0]);
    assert(str("h2")[0] != str("th")[0]);
    assert(str("h2")[0] != str("dd")[0]);
    assert(str("h2")[0] != str("dt")[0]);
    assert(str("h2")[0] != str("li")[0]);
    assert(str("h2")[0] != str("rb")[0]);
    assert(str("h2")[0] != str("rp")[0]);
    assert(str("h2")[0] != str("rt")[0]);
}

proof fn lemma_name_41()
    ensures
        class(str("h3")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("h3");
    assert(str("h3").len() == 2);
    assert(str("h3")[0] != str("td")[0]);
    assert(str("h3")[0] != str("th")[0]);
    assert(str("h3")[0] != str("dd")[0]);
    assert(str("h3")[0] != str("dt")[0]);
    assert(str("h3")[0] != str("li")[0]);
    assert(str("h3")[0] != str("rb")[0]);
    assert(str("h3")[0] != str("rp")[0]);
    assert(str("h3")[0] != str("rt")[0]);
}

proof fn lemma_name_42()
    ensures
        class(str("h4")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("h4");
    assert(str("h4").len() == 2);
    assert(str("h4")[0] != str("td")[0]);
    assert(str("h4")[0] != str("th")[0]);
    assert(str("h4")[0] != str("dd")[0]);
    assert(str("h4")[0] != str("dt")[0]);
    assert(str("h4")[0] != str("li")[0]);
    assert(str("h4")[0] != str("rb")[0]);
    assert(str("h4")[0] != str("rp")[0]);
    assert(str("h4")[0] != str("rt")[0]);
}

proof fn lemma_name_43()
    ensures
        class(str("h5")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("h5");
    assert(str("h5").len() == 2);
    assert(str("h5")[0] != str("td")[0]);
    assert(str("h5")[0] != str("th")[0]);
    assert(str("h5")[0] != str("dd")[0]);
    assert(str("h5")[0] != str("dt")[0]);
    assert(str("h5")[0] != str("li")[0]);
    assert(str("h5")[0] != str("rb")[0]);
    assert(str("h5")[0] != str("rp")[0]);
    assert(str("h5")[0] != str("rt")[0]);
}

proof fn lemma_name_44()
    ensures
        class(str("h6")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("h6");
    assert(str("h6").len() == 2);
    assert(str("h6")[0] != str("td")[0]);
    assert(str("h6")[0] != str("th")[0]);
    assert(str("h6")[0] != str("dd")[0]);
    assert(str("h6")[0] != str("dt")[0]);
    assert(str("h6")[0] != str("li")[0]);
    assert(str("h6")[0] != str("rb")[0]);
    assert(str("h6")[0] != str("rp")[0]);
    assert(str("h6")[0] != str("rt")[0]);
}

proof fn lemma_name_45()
    ensures
        class(str("header")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("header");
    assert(str("header").len() == 6);
    assert(str("header")[0] != str("option")[0]);
}

proof fn lemma_name_46()
    ensures
        class(str("hgroup")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("hgroup");
    assert(str("hgroup").len() == 6);
    assert(str("hgroup")[0] != str("option")[0]);
}

proof fn lemma_name_47()
    ensures
        class(str("hr")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("hr");
    assert(str("hr").len() == 2);
    assert(str("hr")[0] != str("td")[0]);
    assert(str("hr")[0] != str("th")[0]);
    assert(str("hr")[0] != str("dd")[0]);
    assert(str("hr")[0] != str("dt")[0]);
    assert(str("hr")[0] != str("li")[0]);
    assert(str("hr")[0] != str("rb")[0]);
    assert(str("hr")[0] != str("rp")[0]);
    assert(str("hr")[0] != str("rt")[0]);
}

proof fn lemma_name_48()
    ensures
        class(str("i")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("i");
    assert(str("i").len() == 1);
    assert(str("i")[0] != str("p")[0]);
}

proof fn lemma_name_49()
    ensures
        class(str("iframe")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("iframe");
    assert(str("iframe").len() == 6);
    assert(str("iframe")[0] != str("option")[0]);
}

proof fn lemma_name_50()
    ensures
        class(str("image")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("image");
    assert(str("image").len() == 5);
    assert(str("image")[0] != str("table")[0]);
}

proof fn lemma_name_51()
    ensures
        class(str("img")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("img");
    assert(str("img").len() == 3);
    assert(str("img")[0] != str("rtc")[0]);
}

proof fn lemma_name_52()
    ensures
        class(str("input")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("input");
    assert(str("input").len() == 5);
    assert(str("input")[0] != str("table")[0]);
}

proof fn lemma_name_53()
    ensures
        class(str("keygen")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("keygen");
    assert(str("keygen").len() == 6);
    assert(str("keygen")[0] != str("option")[0]);
}

proof fn lemma_name_54()
    ensures
        class(str("link")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("link");
    assert(str("link").len() == 4);
    assert(str("link")[0] != str("html")[0]);
    assert(str("link")[0] != str("head")[0]);
}

proof fn lemma_name_55()
    ensures
        class(str("listing")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("listing");
    assert(str("listing").len() == 7);
}

proof fn lemma_name_56()
    ensures
        class(str("main")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("main");
    assert(str("main").len() == 4);
    assert(str("main")[0] != str("html")[0]);
    assert(str("main")[0] != str("head")[0]);
}

proof fn lemma_name_57()
    ensures
        class(str("malignmark")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("malignmark");
    assert(str("malignmark").len() == 10);
}

proof fn lemma_name_58()
    ensures
        class(str("marquee")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("marquee");
    assert(str("marquee").len() == 7);
}

proof fn lemma_name_59()
    ensures
        class(str("math")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("math");
    assert(str("math").len() == 4);
    assert(str("math")[0] != str("html")[0]);
    assert(str("math")[0] != str("head")[0]);
}

proof fn lemma_name_60()
    ensures
        class(str("menu")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("menu");
    assert(str("menu").len() == 4);
    assert(str("menu")[0] != str("html")[0]);
    assert(str("menu")[0] != str("head")[0]);
}

proof fn lemma_name_61()
    ensures
        class(str("meta")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("meta");
    assert(str("meta").len() == 4);
    assert(str("meta")[0] != str("html")[0]);
    assert(str("meta")[0] != str("head")[0]);
}

proof fn lemma_name_62()
    ensures
        class(str("mglyph")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("mglyph");
    assert(str("mglyph").len() == 6);
    assert(str("mglyph")[0] != str("option")[0]);
}

proof fn lemma_name_63()
    ensures
        class(str("mi")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("mi");
    assert(str("mi").len() == 2);
    assert(str("mi")[0] != str("td")[0]);
    assert(str("mi")[0] != str("th")[0]);
    assert(str("mi")[0] != str("dd")[0]);
    assert(str("mi")[0] != str("dt")[0]);
    assert(str("mi")[0] != str("li")[0]);
    assert(str("mi")[0] != str("rb")[0]);
    assert(str("mi")[0] != str("rp")[0]);
    assert(str("mi")[0] != str("rt")[0]);
}

proof fn lemma_name_64()
    ensures
        class(str("mn")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("mn");
    assert(str("mn").len() == 2);
    assert(str("mn")[0] != str("td")[0]);
    assert(str("mn")[0] != str("th")[0]);
    assert(str("mn")[0] != str("dd")[0]);
    assert(str("mn")[0] != str("dt")[0]);
    assert(str("mn")[0] != str("li")[0]);
    assert(str("mn")[0] != str("rb")[0]);
    assert(str("mn")[0] != str("rp")[0]);
    assert(str("mn")[0] != str("rt")[0]);
}

proof fn lemma_name_65()
    ensures
        class(str("mo")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("mo");
    assert(str("mo").len() == 2);
    assert(str("mo")[0] != str("td")[0]);
    assert(str("mo")[0] != str("th")[0]);
    assert(str("mo")[0] != str("dd")[0]);
    assert(str("mo")[0] != str("dt")[0]);
    assert(str("mo")[0] != str("li")[0]);
    assert(str("mo")[0] != str("rb")[0]);
    assert(str("mo")[0] != str("rp")[0]);
    assert(str("mo")[0] != str("rt")[0]);
}

proof fn lemma_name_66()
    ensures
        class(str("ms")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("ms");
    assert(str("ms").len() == 2);
    assert(str("ms")[0] != str("td")[0]);
    assert(str("ms")[0] != str("th")[0]);
    assert(str("ms")[0] != str("dd")[0]);
    assert(str("ms")[0] != str("dt")[0]);
    assert(str("ms")[0] != str("li")[0]);
    assert(str("ms")[0] != str("rb")[0]);
    assert(str("ms")[0] != str("rp")[0]);
    assert(str("ms")[0] != str("rt")[0]);
}

proof fn lemma_name_67()
    ensures
        class(str("mtext")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("mtext");
    assert(str("mtext").len() == 5);
    assert(str("mtext")[0] != str("table")[0]);
}

proof fn lemma_name_68()
    ensures
        class(str("nav")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("nav");
    assert(str("nav").len() == 3);
    assert(str("nav")[0] != str("rtc")[0]);
}

proof fn lemma_name_69()
    ensures
        class(str("nobr")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("nobr");
    assert(str("nobr").len() == 4);
    assert(str("nobr")[0] != str("html")[0]);
    assert(str("nobr")[0] != str("head")[0]);
}

proof fn lemma_name_70()
    ensures
        class(str("noembed")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("noembed");
    assert(str("noembed").len() == 7);
}

proof fn lemma_name_71()
    ensures
        class(str("noframes")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("noframes");
    assert(str("noframes").len() == 8);
    assert(str("noframes")[0] != str("template")[0]);
    assert(str("noframes")[0] != str("frameset")[0]);
    assert(str("noframes")[2] != str("noscript")[2]);
    assert(str("noframes")[0] != str("optgroup")[0]);
}

proof fn lemma_name_72()
    ensures
        class(str("object")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("object");
    assert(str("object").len() == 6);
    assert(str("object")[1] != str("option")[1]);
}

proof fn lemma_name_73()
    ensures
        class(str("ol")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("ol");
    assert(str("ol").len() == 2);
    assert(str("ol")[0] != str("td")[0]);
    assert(str("ol")[0] != str("th")[0]);
    assert(str("ol")[0] != str("dd")[0]);
    assert(str("ol")[0] != str("dt")[0]);
    assert(str("ol")[0] != str("li")[0]);
    assert(str("ol")[0] != str("rb")[0]);
    assert(str("ol")[0] != str("rp")[0]);
    assert(str("ol")[0] != str("rt")[0]);
}

proof fn lemma_name_74()
    ensures
        class(str("param")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("param");
    assert(str("param").len() == 5);
    assert(str("param")[0] != str("table")[0]);
}

proof fn lemma_name_75()
    ensures
        class(str("plaintext")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("plaintext");
    assert(str("plaintext").len() == 9);
}

proof fn lemma_name_76()
    ensures
        class(str("pre")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("pre");
    assert(str("pre").len() == 3);
    assert(str("pre")[0] != str("rtc")[0]);
}

proof fn lemma_name_77()
    ensures
        class(str("ruby")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("ruby");
    assert(str("ruby").len() == 4);
    assert(str("ruby")[0] != str("html")[0]);
    assert(str("ruby")[0] != str("head")[0]);
}

proof fn lemma_name_78()
    ensures
        class(str("s")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("s");
    assert(str("s").len() == 1);
    assert(str("s")[0] != str("p")[0]);
}

proof fn lemma_name_79()
    ensures
        class(str("script")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("script");
    assert(str("script").len() == 6);
    assert(str("script")[0] != str("option")[0]);
}

proof fn lemma_name_80()
    ensures
        class(str("search")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("search");
    assert(str("search").len() == 6);
    assert(str("search")[0] != str("option")[0]);
}

proof fn lemma_name_81()
    ensures
        class(str("section")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("section");
    assert(str("section").len() == 7);
}

proof fn lemma_name_82()
    ensures
        class(str("select")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("select");
    assert(str("select").len() == 6);
    assert(str("select")[0] != str("option")[0]);
}

proof fn lemma_name_83()
    ensures
        class(str("selectedcontent")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("selectedcontent");
    assert(str("selectedcontent").len() == 15);
}

proof fn lemma_name_84()
    ensures
        class(str("size")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("size");
    assert(str("size").len() == 4);
    assert(str("size")[0] != str("html")[0]);
    assert(str("size")[0] != str("head")[0]);
}

proof fn lemma_name_85()
    ensures
        class(str("small")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("small");
    assert(str("small").len() == 5);
    assert(str("small")[0] != str("table")[0]);
}

proof fn lemma_name_86()
    ensures
        class(str("source")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("source");
    assert(str("source").len() == 6);
    assert(str("source")[0] != str("option")[0]);
}

proof fn lemma_name_87()
    ensures
        class(str("span")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("span");
    assert(str("span").len() == 4);
    assert(str("span")[0] != str("html")[0]);
    assert(str("span")[0] != str("head")[0]);
}

proof fn lemma_name_88()
    ensures
        class(str("strike")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("strike");
    assert(str("strike").len() == 6);
    assert(str("strike")[0] != str("option")[0]);
}

proof fn lemma_name_89()
    ensures
        class(str("strong")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("strong");
    assert(str("strong").len() == 6);
    assert(str("strong")[0] != str("option")[0]);
}

proof fn lemma_name_90()
    ensures
        class(str("style")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("style");
    assert(str("style").len() == 5);
    assert(str("style")[0] != str("table")[0]);
}

proof fn lemma_name_91()
    ensures
        class(str("sub")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("sub");
    assert(str("sub").len() == 3);
    assert(str("sub")[0] != str("rtc")[0]);
}

proof fn lemma_name_92()
    ensures
        class(str("summary")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("summary");
    assert(str("summary").len() == 7);
}

proof fn lemma_name_93()
    ensures
        class(str("sup")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("sup");
    assert(str("sup").len() == 3);
    assert(str("sup")[0] != str("rtc")[0]);
}

proof fn lemma_name_94()
    ensures
        class(str("svg")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("svg");
    assert(str("svg").len() == 3);
    assert(str("svg")[0] != str("rtc")[0]);
}

proof fn lemma_name_95()
    ensures
        class(str("tbody")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("tbody");
    assert(str("tbody").len() == 5);
    assert(str("tbody")[1] != str("table")[1]);
}

proof fn lemma_name_96()
    ensures
        class(str("textarea")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("textarea");
    assert(str("textarea").len() == 8);
    assert(str("textarea")[2] != str("template")[2]);
    assert(str("textarea")[0] != str("frameset")[0]);
    assert(str("textarea")[0] != str("noscript")[0]);
    assert(str("textarea")[0] != str("optgroup")[0]);
}

proof fn lemma_name_97()
    ensures
        class(str("tfoot")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("tfoot");
    assert(str("tfoot").len() == 5);
    assert(str("tfoot")[1] != str("table")[1]);
}

proof fn lemma_name_98()
    ensures
        class(str("thead")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("thead");
    assert(str("thead").len() == 5);
    assert(str("thead")[1] != str("table")[1]);
}

proof fn lemma_name_99()
    ensures
        class(str("title")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("title");
    assert(str("title").len() == 5);
    assert(str("title")[1] != str("table")[1]);
}

proof fn lemma_name_100()
    ensures
        class(str("tr")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("tr");
    assert(str("tr").len() == 2);
    assert(str("tr")[1] != str("td")[1]);
    assert(str("tr")[1] != str("th")[1]);
    assert(str("tr")[0] != str("dd")[0]);
    assert(str("tr")[0] != str("dt")[0]);
    assert(str("tr")[0] != str("li")[0]);
    assert(str("tr")[0] != str("rb")[0]);
    assert(str("tr")[0] != str("rp")[0]);
    assert(str("tr")[0] != str("rt")[0]);
}

proof fn lemma_name_101()
    ensures
        class(str("track")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("track");
    assert(str("track").len() == 5);
    assert(str("track")[1] != str("table")[1]);
}

proof fn lemma_name_102()
    ensures
        class(str("tt")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("tt");
    assert(str("tt").len() == 2);
    assert(str("tt")[1] != str("td")[1]);
    assert(str("tt")[1] != str("th")[1]);
    assert(str("tt")[0] != str("dd")[0]);
    assert(str("tt")[0] != str("dt")[0]);
    assert(str("tt")[0] != str("li")[0]);
    assert(str("tt")[0] != str("rb")[0]);
    assert(str("tt")[0] != str("rp")[0]);
    assert(str("tt")[0] != str("rt")[0]);
}

proof fn lemma_name_103()
    ensures
        class(str("u")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("u");
    assert(str("u").len() == 1);
    assert(str("u")[0] != str("p")[0]);
}

proof fn lemma_name_104()
    ensures
        class(str("ul")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("ul");
    assert(str("ul").len() == 2);
    assert(str("ul")[0] != str("td")[0]);
    assert(str("ul")[0] != str("th")[0]);
    assert(str("ul")[0] != str("dd")[0]);
    assert(str("ul")[0] != str("dt")[0]);
    assert(str("ul")[0] != str("li")[0]);
    assert(str("ul")[0] != str("rb")[0]);
    assert(str("ul")[0] != str("rp")[0]);
    assert(str("ul")[0] != str("rt")[0]);
}

proof fn lemma_name_105()
    ensures
        class(str("var")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("var");
    assert(str("var").len() == 3);
    assert(str("var")[0] != str("rtc")[0]);
}

proof fn lemma_name_106()
    ensures
        class(str("wbr")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("wbr");
    assert(str("wbr").len() == 3);
    assert(str("wbr")[0] != str("rtc")[0]);
}

proof fn lemma_name_107()
    ensures
        class(str("xmp")) is Other,
{
    reveal_strlit("html");
    assert(str("html").len() == 4);
    reveal_strlit("head");
    assert(str("head").len() == 4);
    reveal_strlit("template");
    assert(str("template").len() == 8);
    reveal_strlit("frameset");
    assert(str("frameset").len() == 8);
    reveal_strlit("td");
    assert(str("td").len() == 2);
    reveal_strlit("th");
    assert(str("th").len() == 2);
    reveal_strlit("table");
    assert(str("table").len() == 5);
    reveal_strlit("noscript");
    assert(str("noscript").len() == 8);
    reveal_strlit("dd");
    assert(str("dd").len() == 2);
    reveal_strlit("dt");
    assert(str("dt").len() == 2);
    reveal_strlit("li");
    assert(str("li").len() == 2);
    reveal_strlit("optgroup");
    assert(str("optgroup").len() == 8);
    reveal_strlit("option");
    assert(str("option").len() == 6);
    reveal_strlit("p");
    assert(str("p").len() == 1);
    reveal_strlit("rb");
    assert(str("rb").len() == 2);
    reveal_strlit("rp");
    assert(str("rp").len() == 2);
    reveal_strlit("rt");
    assert(str("rt").len() == 2);
    reveal_strlit("rtc");
    assert(str("rtc").len() == 3);
    reveal_strlit("xmp");
    assert(str("xmp").len() == 3);
    assert(str("xmp")[0] != str("rtc")[0]);
}

/// The class of every name in the spec.
pub proof fn lemma_names()
    ensures
        class(str("a")) is Other,
        class(str("address")) is Other,
        class(str("annotation-xml")) is Other,
        class(str("applet")) is Other,
        class(str("area")) is Other,
        class(str("article")) is Other,
        class(str("aside")) is Other,
        class(str("b")) is Other,
        class(str("base")) is Other,
        class(str("basefont")) is Other,
        class(str("bgsound")) is Other,
        class(str("big")) is Other,
        class(str("blockquote")) is Other,
        class(str("body")) is Other,
        class(str("br")) is Other,
        class(str("button")) is Other,
        class(str("caption")) is Other,
        class(str("center")) is Other,
        class(str("code")) is Other,
        class(str("col")) is Other,
        class(str("colgroup")) is Other,
        class(str("color")) is Other,
        class(str("dd")) is Implied,
        class(str("desc")) is Other,
        class(str("details")) is Other,
        class(str("dialog")) is Other,
        class(str("dir")) is Other,
        class(str("div")) is Other,
        class(str("dl")) is Other,
        class(str("dt")) is Implied,
        class(str("em")) is Other,
        class(str("embed")) is Other,
        class(str("face")) is Other,
        class(str("fieldset")) is Other,
        class(str("figcaption")) is Other,
        class(str("figure")) is Other,
        class(str("font")) is Other,
        class(str("footer")) is Other,
        class(str("foreignObject")) is Other,
        class(str("form")) is Other,
        class(str("frame")) is Other,
        class(str("frameset")) is Frameset,
        class(str("h1")) is Other,
        class(str("h2")) is Other,
        class(str("h3")) is Other,
        class(str("h4")) is Other,
        class(str("h5")) is Other,
        class(str("h6")) is Other,
        class(str("head")) is Head,
        class(str("header")) is Other,
        class(str("hgroup")) is Other,
        class(str("hr")) is Other,
        class(str("html")) is Html,
        class(str("i")) is Other,
        class(str("iframe")) is Other,
        class(str("image")) is Other,
        class(str("img")) is Other,
        class(str("input")) is Other,
        class(str("keygen")) is Other,
        class(str("li")) is Implied,
        class(str("link")) is Other,
        class(str("listing")) is Other,
        class(str("main")) is Other,
        class(str("malignmark")) is Other,
        class(str("marquee")) is Other,
        class(str("math")) is Other,
        class(str("menu")) is Other,
        class(str("meta")) is Other,
        class(str("mglyph")) is Other,
        class(str("mi")) is Other,
        class(str("mn")) is Other,
        class(str("mo")) is Other,
        class(str("ms")) is Other,
        class(str("mtext")) is Other,
        class(str("nav")) is Other,
        class(str("nobr")) is Other,
        class(str("noembed")) is Other,
        class(str("noframes")) is Other,
        class(str("noscript")) is Noscript,
        class(str("object")) is Other,
        class(str("ol")) is Other,
        class(str("optgroup")) is Implied,
        class(str("option")) is Implied,
        class(str("p")) is Implied,
        class(str("param")) is Other,
        class(str("plaintext")) is Other,
        class(str("pre")) is Other,
        class(str("rb")) is Implied,
        class(str("rp")) is Implied,
        class(str("rt")) is Implied,
        class(str("rtc")) is Implied,
        class(str("ruby")) is Other,
        class(str("s")) is Other,
        class(str("script")) is Other,
        class(str("search")) is Other,
        class(str("section")) is Other,
        class(str("select")) is Other,
        class(str("selectedcontent")) is Other,
        class(str("size")) is Other,
        class(str("small")) is Other,
        class(str("source")) is Other,
        class(str("span")) is Other,
        class(str("strike")) is Other,
        class(str("strong")) is Other,
        class(str("style")) is Other,
        class(str("sub")) is Other,
        class(str("summary")) is Other,
        class(str("sup")) is Other,
        class(str("svg")) is Other,
        class(str("table")) is Table,
        class(str("tbody")) is Other,
        class(str("td")) is Cell,
        class(str("template")) is Template,
        class(str("textarea")) is Other,
        class(str("tfoot")) is Other,
        class(str("th")) is Cell,
        class(str("thead")) is Other,
        class(str("title")) is Other,
        class(str("tr")) is Other,
        class(str("track")) is Other,
        class(str("tt")) is Other,
        class(str("u")) is Other,
        class(str("ul")) is Other,
        class(str("var")) is Other,
        class(str("wbr")) is Other,
        class(str("xmp")) is Other,
{
    lemma_classes_differ();
    lemma_name_0();
    lemma_name_1();
    lemma_name_2();
    lemma_name_3();
    lemma_name_4();
    lemma_name_5();
    lemma_name_6();
    lemma_name_7();
    lemma_name_8();
    lemma_name_9();
    lemma_name_10();
    lemma_name_11();
    lemma_name_12();
    lemma_name_13();
    lemma_name_14();
    lemma_name_15();
    lemma_name_16();
    lemma_name_17();
    lemma_name_18();
    lemma_name_19();
    lemma_name_20();
    lemma_name_21();
    lemma_name_22();
    lemma_name_23();
    lemma_name_24();
    lemma_name_25();
    lemma_name_26();
    lemma_name_27();
    lemma_name_28();
    lemma_name_29();
    lemma_name_30();
    lemma_name_31();
    lemma_name_32();
    lemma_name_33();
    lemma_name_34();
    lemma_name_35();
    lemma_name_36();
    lemma_name_37();
    lemma_name_38();
    lemma_name_39();
    lemma_name_40();
    lemma_name_41();
    lemma_name_42();
    lemma_name_43();
    lemma_name_44();
    lemma_name_45();
    lemma_name_46();
    lemma_name_47();
    lemma_name_48();
    lemma_name_49();
    lemma_name_50();
    lemma_name_51();
    lemma_name_52();
    lemma_name_53();
    lemma_name_54();
    lemma_name_55();
    lemma_name_56();
    lemma_name_57();
    lemma_name_58();
    lemma_name_59();
    lemma_name_60();
    lemma_name_61();
    lemma_name_62();
    lemma_name_63();
    lemma_name_64();
    lemma_name_65();
    lemma_name_66();
    lemma_name_67();
    lemma_name_68();
    lemma_name_69();
    lemma_name_70();
    lemma_name_71();
    lemma_name_72();
    lemma_name_73();
    lemma_name_74();
    lemma_name_75();
    lemma_name_76();
    lemma_name_77();
    lemma_name_78();
    lemma_name_79();
    lemma_name_80();
    lemma_name_81();
    lemma_name_82();
    lemma_name_83();
    lemma_name_84();
    lemma_name_85();
    lemma_name_86();
    lemma_name_87();
    lemma_name_88();
    lemma_name_89();
    lemma_name_90();
    lemma_name_91();
    lemma_name_92();
    lemma_name_93();
    lemma_name_94();
    lemma_name_95();
    lemma_name_96();
    lemma_name_97();
    lemma_name_98();
    lemma_name_99();
    lemma_name_100();
    lemma_name_101();
    lemma_name_102();
    lemma_name_103();
    lemma_name_104();
    lemma_name_105();
    lemma_name_106();
    lemma_name_107();
}

/// `address` and so on.
pub proof fn set_address_applet_area_83()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["address", "applet", "area", "article", "aside", "base", "basefont", "bgsound", "blockquote", "body", "br", "button", "caption", "center", "col", "colgroup", "dd", "details", "dir", "div", "dl", "dt", "embed", "fieldset", "figcaption", "figure", "footer", "form", "frame", "frameset", "h1", "h2", "h3", "h4", "h5", "h6", "head", "header", "hgroup", "hr", "html", "iframe", "img", "input", "keygen", "li", "link", "listing", "main", "marquee", "menu", "meta", "nav", "noembed", "noframes", "noscript", "object", "ol", "p", "param", "plaintext", "pre", "script", "search", "section", "select", "source", "style", "summary", "table", "tbody", "td", "template", "textarea", "tfoot", "th", "thead", "title", "tr", "track", "ul", "wbr", "xmp"]).contains(x) <==> (x == str("address") || x == str("applet") || x == str("area") || x == str("article") || x == str("aside") || x == str("base") || x == str("basefont") || x == str("bgsound") || x == str("blockquote") || x == str("body") || x == str("br") || x == str("button") || x == str("caption") || x == str("center") || x == str("col") || x == str("colgroup") || x == str("dd") || x == str("details") || x == str("dir") || x == str("div") || x == str("dl") || x == str("dt") || x == str("embed") || x == str("fieldset") || x == str("figcaption") || x == str("figure") || x == str("footer") || x == str("form") || x == str("frame") || x == str("frameset") || x == str("h1") || x == str("h2") || x == str("h3") || x == str("h4") || x == str("h5") || x == str("h6") || x == str("head") || x == str("header") || x == str("hgroup") || x == str("hr") || x == str("html") || x == str("iframe") || x == str("img") || x == str("input") || x == str("keygen") || x == str("li") || x == str("link") || x == str("listing") || x == str("main") || x == str("marquee") || x == str("menu") || x == str("meta") || x == str("nav") || x == str("noembed") || x == str("noframes") || x == str("noscript") || x == str("object") || x == str("ol") || x == str("p") || x == str("param") || x == str("plaintext") || x == str("pre") || x == str("script") || x == str("search") || x == str("section") || x == str("select") || x == str("source") || x == str("style") || x == str("summary") || x == str("table") || x == str("tbody") || x == str("td") || x == str("template") || x == str("textarea") || x == str("tfoot") || x == str("th") || x == str("thead") || x == str("title") || x == str("tr") || x == str("track") || x == str("ul") || x == str("wbr") || x == str("xmp")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["address", "applet", "area", "article", "aside", "base", "basefont", "bgsound", "blockquote", "body", "br", "button", "caption", "center", "col", "colgroup", "dd", "details", "dir", "div", "dl", "dt", "embed", "fieldset", "figcaption", "figure", "footer", "form", "frame", "frameset", "h1", "h2", "h3", "h4", "h5", "h6", "head", "header", "hgroup", "hr", "html", "iframe", "img", "input", "keygen", "li", "link", "listing", "main", "marquee", "menu", "meta", "nav", "noembed", "noframes", "noscript", "object", "ol", "p", "param", "plaintext", "pre", "script", "search", "section", "select", "source", "style", "summary", "table", "tbody", "td", "template", "textarea", "tfoot", "th", "thead", "title", "tr", "track", "ul", "wbr", "xmp"]).contains(x) ==> (class(x) is Cell || class(x) is Frameset || class(x) is Head || class(x) is Html || class(x) is Implied || class(x) is Noscript || class(x) is Other || class(x) is Table || class(x) is Template),
{
    let s = seq!["address", "applet", "area", "article", "aside", "base", "basefont", "bgsound", "blockquote", "body", "br", "button", "caption", "center", "col", "colgroup", "dd", "details", "dir", "div", "dl", "dt", "embed", "fieldset", "figcaption", "figure", "footer", "form", "frame", "frameset", "h1", "h2", "h3", "h4", "h5", "h6", "head", "header", "hgroup", "hr", "html", "iframe", "img", "input", "keygen", "li", "link", "listing", "main", "marquee", "menu", "meta", "nav", "noembed", "noframes", "noscript", "object", "ol", "p", "param", "plaintext", "pre", "script", "search", "section", "select", "source", "style", "summary", "table", "tbody", "td", "template", "textarea", "tfoot", "th", "thead", "title", "tr", "track", "ul", "wbr", "xmp"];
    lemma_names();
    assert(names(s)[0] == str("address"));
    assert(names(s)[1] == str("applet"));
    assert(names(s)[2] == str("area"));
    assert(names(s)[3] == str("article"));
    assert(names(s)[4] == str("aside"));
    assert(names(s)[5] == str("base"));
    assert(names(s)[6] == str("basefont"));
    assert(names(s)[7] == str("bgsound"));
    assert(names(s)[8] == str("blockquote"));
    assert(names(s)[9] == str("body"));
    assert(names(s)[10] == str("br"));
    assert(names(s)[11] == str("button"));
    assert(names(s)[12] == str("caption"));
    assert(names(s)[13] == str("center"));
    assert(names(s)[14] == str("col"));
    assert(names(s)[15] == str("colgroup"));
    assert(names(s)[16] == str("dd"));
    assert(names(s)[17] == str("details"));
    assert(names(s)[18] == str("dir"));
    assert(names(s)[19] == str("div"));
    assert(names(s)[20] == str("dl"));
    assert(names(s)[21] == str("dt"));
    assert(names(s)[22] == str("embed"));
    assert(names(s)[23] == str("fieldset"));
    assert(names(s)[24] == str("figcaption"));
    assert(names(s)[25] == str("figure"));
    assert(names(s)[26] == str("footer"));
    assert(names(s)[27] == str("form"));
    assert(names(s)[28] == str("frame"));
    assert(names(s)[29] == str("frameset"));
    assert(names(s)[30] == str("h1"));
    assert(names(s)[31] == str("h2"));
    assert(names(s)[32] == str("h3"));
    assert(names(s)[33] == str("h4"));
    assert(names(s)[34] == str("h5"));
    assert(names(s)[35] == str("h6"));
    assert(names(s)[36] == str("head"));
    assert(names(s)[37] == str("header"));
    assert(names(s)[38] == str("hgroup"));
    assert(names(s)[39] == str("hr"));
    assert(names(s)[40] == str("html"));
    assert(names(s)[41] == str("iframe"));
    assert(names(s)[42] == str("img"));
    assert(names(s)[43] == str("input"));
    assert(names(s)[44] == str("keygen"));
    assert(names(s)[45] == str("li"));
    assert(names(s)[46] == str("link"));
    assert(names(s)[47] == str("listing"));
    assert(names(s)[48] == str("main"));
    assert(names(s)[49] == str("marquee"));
    assert(names(s)[50] == str("menu"));
    assert(names(s)[51] == str("meta"));
    assert(names(s)[52] == str("nav"));
    assert(names(s)[53] == str("noembed"));
    assert(names(s)[54] == str("noframes"));
    assert(names(s)[55] == str("noscript"));
    assert(names(s)[56] == str("object"));
    assert(names(s)[57] == str("ol"));
    assert(names(s)[58] == str("p"));
    assert(names(s)[59] == str("param"));
    assert(names(s)[60] == str("plaintext"));
    assert(names(s)[61] == str("pre"));
    assert(names(s)[62] == str("script"));
    assert(names(s)[63] == str("search"));
    assert(names(s)[64] == str("section"));
    assert(names(s)[65] == str("select"));
    assert(names(s)[66] == str("source"));
    assert(names(s)[67] == str("style"));
    assert(names(s)[68] == str("summary"));
    assert(names(s)[69] == str("table"));
    assert(names(s)[70] == str("tbody"));
    assert(names(s)[71] == str("td"));
    assert(names(s)[72] == str("template"));
    assert(names(s)[73] == str("textarea"));
    assert(names(s)[74] == str("tfoot"));
    assert(names(s)[75] == str("th"));
    assert(names(s)[76] == str("thead"));
    assert(names(s)[77] == str("title"));
    assert(names(s)[78] == str("tr"));
    assert(names(s)[79] == str("track"));
    assert(names(s)[80] == str("ul"));
    assert(names(s)[81] == str("wbr"));
    assert(names(s)[82] == str("xmp"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("address") || x == str("applet") || x == str("area") || x == str("article") || x == str("aside") || x == str("base") || x == str("basefont") || x == str("bgsound") || x == str("blockquote") || x == str("body") || x == str("br") || x == str("button") || x == str("caption") || x == str("center") || x == str("col") || x == str("colgroup") || x == str("dd") || x == str("details") || x == str("dir") || x == str("div") || x == str("dl") || x == str("dt") || x == str("embed") || x == str("fieldset") || x == str("figcaption") || x == str("figure") || x == str("footer") || x == str("form") || x == str("frame") || x == str("frameset") || x == str("h1") || x == str("h2") || x == str("h3") || x == str("h4") || x == str("h5") || x == str("h6") || x == str("head") || x == str("header") || x == str("hgroup") || x == str("hr") || x == str("html") || x == str("iframe") || x == str("img") || x == str("input") || x == str("keygen") || x == str("li") || x == str("link") || x == str("listing") || x == str("main") || x == str("marquee") || x == str("menu") || x == str("meta") || x == str("nav") || x == str("noembed") || x == str("noframes") || x == str("noscript") || x == str("object") || x == str("ol") || x == str("p") || x == str("param") || x == str("plaintext") || x == str("pre") || x == str("script") || x == str("search") || x == str("section") || x == str("select") || x == str("source") || x == str("style") || x == str("summary") || x == str("table") || x == str("tbody") || x == str("td") || x == str("template") || x == str("textarea") || x == str("tfoot") || x == str("th") || x == str("thead") || x == str("title") || x == str("tr") || x == str("track") || x == str("ul") || x == str("wbr") || x == str("xmp")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `mi` and so on.
pub proof fn set_mi_mo_mn_6()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["mi", "mo", "mn", "ms", "mtext", "annotation-xml"]).contains(x) <==> (x == str("mi") || x == str("mo") || x == str("mn") || x == str("ms") || x == str("mtext") || x == str("annotation-xml")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["mi", "mo", "mn", "ms", "mtext", "annotation-xml"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["mi", "mo", "mn", "ms", "mtext", "annotation-xml"];
    lemma_names();
    assert(names(s)[0] == str("mi"));
    assert(names(s)[1] == str("mo"));
    assert(names(s)[2] == str("mn"));
    assert(names(s)[3] == str("ms"));
    assert(names(s)[4] == str("mtext"));
    assert(names(s)[5] == str("annotation-xml"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("mi") || x == str("mo") || x == str("mn") || x == str("ms") || x == str("mtext") || x == str("annotation-xml")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `foreignObject` and so on.
pub proof fn set_foreignobject_desc_title()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["foreignObject", "desc", "title"]).contains(x) <==> (x == str("foreignObject") || x == str("desc") || x == str("title")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["foreignObject", "desc", "title"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["foreignObject", "desc", "title"];
    lemma_names();
    assert(names(s)[0] == str("foreignObject"));
    assert(names(s)[1] == str("desc"));
    assert(names(s)[2] == str("title"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("foreignObject") || x == str("desc") || x == str("title")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `applet` and so on.
pub proof fn set_applet_caption_html_10()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["applet", "caption", "html", "table", "td", "th", "marquee", "object", "select", "template"]).contains(x) <==> (x == str("applet") || x == str("caption") || x == str("html") || x == str("table") || x == str("td") || x == str("th") || x == str("marquee") || x == str("object") || x == str("select") || x == str("template")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["applet", "caption", "html", "table", "td", "th", "marquee", "object", "select", "template"]).contains(x) ==> (class(x) is Cell || class(x) is Html || class(x) is Other || class(x) is Table || class(x) is Template),
{
    let s = seq!["applet", "caption", "html", "table", "td", "th", "marquee", "object", "select", "template"];
    lemma_names();
    assert(names(s)[0] == str("applet"));
    assert(names(s)[1] == str("caption"));
    assert(names(s)[2] == str("html"));
    assert(names(s)[3] == str("table"));
    assert(names(s)[4] == str("td"));
    assert(names(s)[5] == str("th"));
    assert(names(s)[6] == str("marquee"));
    assert(names(s)[7] == str("object"));
    assert(names(s)[8] == str("select"));
    assert(names(s)[9] == str("template"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("applet") || x == str("caption") || x == str("html") || x == str("table") || x == str("td") || x == str("th") || x == str("marquee") || x == str("object") || x == str("select") || x == str("template")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `ol` and so on.
pub proof fn set_ol_ul()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["ol", "ul"]).contains(x) <==> (x == str("ol") || x == str("ul")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["ol", "ul"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["ol", "ul"];
    lemma_names();
    assert(names(s)[0] == str("ol"));
    assert(names(s)[1] == str("ul"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("ol") || x == str("ul")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `button`.
pub proof fn set_button()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["button"]).contains(x) <==> (x == str("button")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["button"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["button"];
    lemma_names();
    assert(names(s)[0] == str("button"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("button")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `html` and so on.
pub proof fn set_html_table_template()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["html", "table", "template"]).contains(x) <==> (x == str("html") || x == str("table") || x == str("template")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["html", "table", "template"]).contains(x) ==> (class(x) is Html || class(x) is Table || class(x) is Template),
{
    let s = seq!["html", "table", "template"];
    lemma_names();
    assert(names(s)[0] == str("html"));
    assert(names(s)[1] == str("table"));
    assert(names(s)[2] == str("template"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("html") || x == str("table") || x == str("template")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `dd` and so on.
pub proof fn set_dd_dt_li_10()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["dd", "dt", "li", "optgroup", "option", "p", "rb", "rp", "rt", "rtc"]).contains(x) <==> (x == str("dd") || x == str("dt") || x == str("li") || x == str("optgroup") || x == str("option") || x == str("p") || x == str("rb") || x == str("rp") || x == str("rt") || x == str("rtc")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["dd", "dt", "li", "optgroup", "option", "p", "rb", "rp", "rt", "rtc"]).contains(x) ==> (class(x) is Implied),
{
    let s = seq!["dd", "dt", "li", "optgroup", "option", "p", "rb", "rp", "rt", "rtc"];
    lemma_names();
    assert(names(s)[0] == str("dd"));
    assert(names(s)[1] == str("dt"));
    assert(names(s)[2] == str("li"));
    assert(names(s)[3] == str("optgroup"));
    assert(names(s)[4] == str("option"));
    assert(names(s)[5] == str("p"));
    assert(names(s)[6] == str("rb"));
    assert(names(s)[7] == str("rp"));
    assert(names(s)[8] == str("rt"));
    assert(names(s)[9] == str("rtc"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("dd") || x == str("dt") || x == str("li") || x == str("optgroup") || x == str("option") || x == str("p") || x == str("rb") || x == str("rp") || x == str("rt") || x == str("rtc")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `caption` and so on.
pub proof fn set_caption_colgroup_dd_18()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["caption", "colgroup", "dd", "dt", "li", "optgroup", "option", "p", "rb", "rp", "rt", "rtc", "tbody", "td", "tfoot", "th", "thead", "tr"]).contains(x) <==> (x == str("caption") || x == str("colgroup") || x == str("dd") || x == str("dt") || x == str("li") || x == str("optgroup") || x == str("option") || x == str("p") || x == str("rb") || x == str("rp") || x == str("rt") || x == str("rtc") || x == str("tbody") || x == str("td") || x == str("tfoot") || x == str("th") || x == str("thead") || x == str("tr")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["caption", "colgroup", "dd", "dt", "li", "optgroup", "option", "p", "rb", "rp", "rt", "rtc", "tbody", "td", "tfoot", "th", "thead", "tr"]).contains(x) ==> (class(x) is Cell || class(x) is Implied || class(x) is Other),
{
    let s = seq!["caption", "colgroup", "dd", "dt", "li", "optgroup", "option", "p", "rb", "rp", "rt", "rtc", "tbody", "td", "tfoot", "th", "thead", "tr"];
    lemma_names();
    assert(names(s)[0] == str("caption"));
    assert(names(s)[1] == str("colgroup"));
    assert(names(s)[2] == str("dd"));
    assert(names(s)[3] == str("dt"));
    assert(names(s)[4] == str("li"));
    assert(names(s)[5] == str("optgroup"));
    assert(names(s)[6] == str("option"));
    assert(names(s)[7] == str("p"));
    assert(names(s)[8] == str("rb"));
    assert(names(s)[9] == str("rp"));
    assert(names(s)[10] == str("rt"));
    assert(names(s)[11] == str("rtc"));
    assert(names(s)[12] == str("tbody"));
    assert(names(s)[13] == str("td"));
    assert(names(s)[14] == str("tfoot"));
    assert(names(s)[15] == str("th"));
    assert(names(s)[16] == str("thead"));
    assert(names(s)[17] == str("tr"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("caption") || x == str("colgroup") || x == str("dd") || x == str("dt") || x == str("li") || x == str("optgroup") || x == str("option") || x == str("p") || x == str("rb") || x == str("rp") || x == str("rt") || x == str("rtc") || x == str("tbody") || x == str("td") || x == str("tfoot") || x == str("th") || x == str("thead") || x == str("tr")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `mi` and so on.
pub proof fn set_mi_mo_mn_5()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["mi", "mo", "mn", "ms", "mtext"]).contains(x) <==> (x == str("mi") || x == str("mo") || x == str("mn") || x == str("ms") || x == str("mtext")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["mi", "mo", "mn", "ms", "mtext"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["mi", "mo", "mn", "ms", "mtext"];
    lemma_names();
    assert(names(s)[0] == str("mi"));
    assert(names(s)[1] == str("mo"));
    assert(names(s)[2] == str("mn"));
    assert(names(s)[3] == str("ms"));
    assert(names(s)[4] == str("mtext"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("mi") || x == str("mo") || x == str("mn") || x == str("ms") || x == str("mtext")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `base` and so on.
pub proof fn set_base_basefont_bgsound_10()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["base", "basefont", "bgsound", "link", "meta", "noframes", "script", "style", "template", "title"]).contains(x) <==> (x == str("base") || x == str("basefont") || x == str("bgsound") || x == str("link") || x == str("meta") || x == str("noframes") || x == str("script") || x == str("style") || x == str("template") || x == str("title")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["base", "basefont", "bgsound", "link", "meta", "noframes", "script", "style", "template", "title"]).contains(x) ==> (class(x) is Other || class(x) is Template),
{
    let s = seq!["base", "basefont", "bgsound", "link", "meta", "noframes", "script", "style", "template", "title"];
    lemma_names();
    assert(names(s)[0] == str("base"));
    assert(names(s)[1] == str("basefont"));
    assert(names(s)[2] == str("bgsound"));
    assert(names(s)[3] == str("link"));
    assert(names(s)[4] == str("meta"));
    assert(names(s)[5] == str("noframes"));
    assert(names(s)[6] == str("script"));
    assert(names(s)[7] == str("style"));
    assert(names(s)[8] == str("template"));
    assert(names(s)[9] == str("title"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("base") || x == str("basefont") || x == str("bgsound") || x == str("link") || x == str("meta") || x == str("noframes") || x == str("script") || x == str("style") || x == str("template") || x == str("title")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `template`.
pub proof fn set_template()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["template"]).contains(x) <==> (x == str("template")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["template"]).contains(x) ==> (class(x) is Template),
{
    let s = seq!["template"];
    lemma_names();
    assert(names(s)[0] == str("template"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("template")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `p`.
pub proof fn set_p()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["p"]).contains(x) <==> (x == str("p")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["p"]).contains(x) ==> (class(x) is Implied),
{
    let s = seq!["p"];
    lemma_names();
    assert(names(s)[0] == str("p"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("p")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `td` and so on.
pub proof fn set_td_th()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["td", "th"]).contains(x) <==> (x == str("td") || x == str("th")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["td", "th"]).contains(x) ==> (class(x) is Cell),
{
    let s = seq!["td", "th"];
    lemma_names();
    assert(names(s)[0] == str("td"));
    assert(names(s)[1] == str("th"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("td") || x == str("th")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `tr`.
pub proof fn set_tr()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["tr"]).contains(x) <==> (x == str("tr")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["tr"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["tr"];
    lemma_names();
    assert(names(s)[0] == str("tr"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("tr")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `tbody` and so on.
pub proof fn set_tbody_thead_tfoot()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["tbody", "thead", "tfoot"]).contains(x) <==> (x == str("tbody") || x == str("thead") || x == str("tfoot")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["tbody", "thead", "tfoot"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["tbody", "thead", "tfoot"];
    lemma_names();
    assert(names(s)[0] == str("tbody"));
    assert(names(s)[1] == str("thead"));
    assert(names(s)[2] == str("tfoot"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("tbody") || x == str("thead") || x == str("tfoot")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `caption`.
pub proof fn set_caption()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["caption"]).contains(x) <==> (x == str("caption")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["caption"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["caption"];
    lemma_names();
    assert(names(s)[0] == str("caption"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("caption")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `colgroup`.
pub proof fn set_colgroup()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["colgroup"]).contains(x) <==> (x == str("colgroup")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["colgroup"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["colgroup"];
    lemma_names();
    assert(names(s)[0] == str("colgroup"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("colgroup")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `table`.
pub proof fn set_table()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["table"]).contains(x) <==> (x == str("table")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["table"]).contains(x) ==> (class(x) is Table),
{
    let s = seq!["table"];
    lemma_names();
    assert(names(s)[0] == str("table"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("table")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `head`.
pub proof fn set_head()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["head"]).contains(x) <==> (x == str("head")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["head"]).contains(x) ==> (class(x) is Head),
{
    let s = seq!["head"];
    lemma_names();
    assert(names(s)[0] == str("head"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("head")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `body`.
pub proof fn set_body()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["body"]).contains(x) <==> (x == str("body")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["body"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["body"];
    lemma_names();
    assert(names(s)[0] == str("body"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("body")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `frameset`.
pub proof fn set_frameset()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["frameset"]).contains(x) <==> (x == str("frameset")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["frameset"]).contains(x) ==> (class(x) is Frameset),
{
    let s = seq!["frameset"];
    lemma_names();
    assert(names(s)[0] == str("frameset"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("frameset")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `html`.
pub proof fn set_html()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["html"]).contains(x) <==> (x == str("html")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["html"]).contains(x) ==> (class(x) is Html),
{
    let s = seq!["html"];
    lemma_names();
    assert(names(s)[0] == str("html"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("html")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `table` and so on.
pub proof fn set_table_tbody_tfoot_5()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["table", "tbody", "tfoot", "thead", "tr"]).contains(x) <==> (x == str("table") || x == str("tbody") || x == str("tfoot") || x == str("thead") || x == str("tr")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["table", "tbody", "tfoot", "thead", "tr"]).contains(x) ==> (class(x) is Other || class(x) is Table),
{
    let s = seq!["table", "tbody", "tfoot", "thead", "tr"];
    lemma_names();
    assert(names(s)[0] == str("table"));
    assert(names(s)[1] == str("tbody"));
    assert(names(s)[2] == str("tfoot"));
    assert(names(s)[3] == str("thead"));
    assert(names(s)[4] == str("tr"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("table") || x == str("tbody") || x == str("tfoot") || x == str("thead") || x == str("tr")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `template` and so on.
pub proof fn set_template_table()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["template", "table"]).contains(x) <==> (x == str("template") || x == str("table")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["template", "table"]).contains(x) ==> (class(x) is Table || class(x) is Template),
{
    let s = seq!["template", "table"];
    lemma_names();
    assert(names(s)[0] == str("template"));
    assert(names(s)[1] == str("table"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("template") || x == str("table")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `selectedcontent`.
pub proof fn set_selectedcontent()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["selectedcontent"]).contains(x) <==> (x == str("selectedcontent")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["selectedcontent"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["selectedcontent"];
    lemma_names();
    assert(names(s)[0] == str("selectedcontent"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("selectedcontent")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `select`.
pub proof fn set_select()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["select"]).contains(x) <==> (x == str("select")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["select"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["select"];
    lemma_names();
    assert(names(s)[0] == str("select"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("select")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `head` and so on.
pub proof fn set_head_body_html_4()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["head", "body", "html", "br"]).contains(x) <==> (x == str("head") || x == str("body") || x == str("html") || x == str("br")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["head", "body", "html", "br"]).contains(x) ==> (class(x) is Head || class(x) is Html || class(x) is Other),
{
    let s = seq!["head", "body", "html", "br"];
    lemma_names();
    assert(names(s)[0] == str("head"));
    assert(names(s)[1] == str("body"));
    assert(names(s)[2] == str("html"));
    assert(names(s)[3] == str("br"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("head") || x == str("body") || x == str("html") || x == str("br")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `base` and so on.
pub proof fn set_base_basefont_bgsound_5()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["base", "basefont", "bgsound", "link", "meta"]).contains(x) <==> (x == str("base") || x == str("basefont") || x == str("bgsound") || x == str("link") || x == str("meta")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["base", "basefont", "bgsound", "link", "meta"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["base", "basefont", "bgsound", "link", "meta"];
    lemma_names();
    assert(names(s)[0] == str("base"));
    assert(names(s)[1] == str("basefont"));
    assert(names(s)[2] == str("bgsound"));
    assert(names(s)[3] == str("link"));
    assert(names(s)[4] == str("meta"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("base") || x == str("basefont") || x == str("bgsound") || x == str("link") || x == str("meta")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `noframes` and so on.
pub proof fn set_noframes_style()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["noframes", "style"]).contains(x) <==> (x == str("noframes") || x == str("style")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["noframes", "style"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["noframes", "style"];
    lemma_names();
    assert(names(s)[0] == str("noframes"));
    assert(names(s)[1] == str("style"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("noframes") || x == str("style")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `body` and so on.
pub proof fn set_body_html_br()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["body", "html", "br"]).contains(x) <==> (x == str("body") || x == str("html") || x == str("br")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["body", "html", "br"]).contains(x) ==> (class(x) is Html || class(x) is Other),
{
    let s = seq!["body", "html", "br"];
    lemma_names();
    assert(names(s)[0] == str("body"));
    assert(names(s)[1] == str("html"));
    assert(names(s)[2] == str("br"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("body") || x == str("html") || x == str("br")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `basefont` and so on.
pub proof fn set_basefont_bgsound_link_6()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["basefont", "bgsound", "link", "meta", "noframes", "style"]).contains(x) <==> (x == str("basefont") || x == str("bgsound") || x == str("link") || x == str("meta") || x == str("noframes") || x == str("style")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["basefont", "bgsound", "link", "meta", "noframes", "style"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["basefont", "bgsound", "link", "meta", "noframes", "style"];
    lemma_names();
    assert(names(s)[0] == str("basefont"));
    assert(names(s)[1] == str("bgsound"));
    assert(names(s)[2] == str("link"));
    assert(names(s)[3] == str("meta"));
    assert(names(s)[4] == str("noframes"));
    assert(names(s)[5] == str("style"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("basefont") || x == str("bgsound") || x == str("link") || x == str("meta") || x == str("noframes") || x == str("style")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `head` and so on.
pub proof fn set_head_noscript()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["head", "noscript"]).contains(x) <==> (x == str("head") || x == str("noscript")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["head", "noscript"]).contains(x) ==> (class(x) is Head || class(x) is Noscript),
{
    let s = seq!["head", "noscript"];
    lemma_names();
    assert(names(s)[0] == str("head"));
    assert(names(s)[1] == str("noscript"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("head") || x == str("noscript")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `dd` and so on.
pub proof fn set_dd_dt_li_18()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["dd", "dt", "li", "optgroup", "option", "p", "rb", "rp", "rt", "rtc", "tbody", "td", "tfoot", "th", "thead", "tr", "body", "html"]).contains(x) <==> (x == str("dd") || x == str("dt") || x == str("li") || x == str("optgroup") || x == str("option") || x == str("p") || x == str("rb") || x == str("rp") || x == str("rt") || x == str("rtc") || x == str("tbody") || x == str("td") || x == str("tfoot") || x == str("th") || x == str("thead") || x == str("tr") || x == str("body") || x == str("html")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["dd", "dt", "li", "optgroup", "option", "p", "rb", "rp", "rt", "rtc", "tbody", "td", "tfoot", "th", "thead", "tr", "body", "html"]).contains(x) ==> (class(x) is Cell || class(x) is Html || class(x) is Implied || class(x) is Other),
{
    let s = seq!["dd", "dt", "li", "optgroup", "option", "p", "rb", "rp", "rt", "rtc", "tbody", "td", "tfoot", "th", "thead", "tr", "body", "html"];
    lemma_names();
    assert(names(s)[0] == str("dd"));
    assert(names(s)[1] == str("dt"));
    assert(names(s)[2] == str("li"));
    assert(names(s)[3] == str("optgroup"));
    assert(names(s)[4] == str("option"));
    assert(names(s)[5] == str("p"));
    assert(names(s)[6] == str("rb"));
    assert(names(s)[7] == str("rp"));
    assert(names(s)[8] == str("rt"));
    assert(names(s)[9] == str("rtc"));
    assert(names(s)[10] == str("tbody"));
    assert(names(s)[11] == str("td"));
    assert(names(s)[12] == str("tfoot"));
    assert(names(s)[13] == str("th"));
    assert(names(s)[14] == str("thead"));
    assert(names(s)[15] == str("tr"));
    assert(names(s)[16] == str("body"));
    assert(names(s)[17] == str("html"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("dd") || x == str("dt") || x == str("li") || x == str("optgroup") || x == str("option") || x == str("p") || x == str("rb") || x == str("rp") || x == str("rt") || x == str("rtc") || x == str("tbody") || x == str("td") || x == str("tfoot") || x == str("th") || x == str("thead") || x == str("tr") || x == str("body") || x == str("html")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `h1` and so on.
pub proof fn set_h1_h2_h3_6()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["h1", "h2", "h3", "h4", "h5", "h6"]).contains(x) <==> (x == str("h1") || x == str("h2") || x == str("h3") || x == str("h4") || x == str("h5") || x == str("h6")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["h1", "h2", "h3", "h4", "h5", "h6"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["h1", "h2", "h3", "h4", "h5", "h6"];
    lemma_names();
    assert(names(s)[0] == str("h1"));
    assert(names(s)[1] == str("h2"));
    assert(names(s)[2] == str("h3"));
    assert(names(s)[3] == str("h4"));
    assert(names(s)[4] == str("h5"));
    assert(names(s)[5] == str("h6"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("h1") || x == str("h2") || x == str("h3") || x == str("h4") || x == str("h5") || x == str("h6")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `address` and so on.
pub proof fn set_address_div_p()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["address", "div", "p"]).contains(x) <==> (x == str("address") || x == str("div") || x == str("p")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["address", "div", "p"]).contains(x) ==> (class(x) is Implied || class(x) is Other),
{
    let s = seq!["address", "div", "p"];
    lemma_names();
    assert(names(s)[0] == str("address"));
    assert(names(s)[1] == str("div"));
    assert(names(s)[2] == str("p"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("address") || x == str("div") || x == str("p")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `nobr`.
pub proof fn set_nobr()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["nobr"]).contains(x) <==> (x == str("nobr")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["nobr"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["nobr"];
    lemma_names();
    assert(names(s)[0] == str("nobr"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("nobr")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `optgroup`.
pub proof fn set_optgroup()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["optgroup"]).contains(x) <==> (x == str("optgroup")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["optgroup"]).contains(x) ==> (class(x) is Implied),
{
    let s = seq!["optgroup"];
    lemma_names();
    assert(names(s)[0] == str("optgroup"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("optgroup")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `option`.
pub proof fn set_option()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["option"]).contains(x) <==> (x == str("option")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["option"]).contains(x) ==> (class(x) is Implied),
{
    let s = seq!["option"];
    lemma_names();
    assert(names(s)[0] == str("option"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("option")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `option` and so on.
pub proof fn set_option_optgroup()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["option", "optgroup"]).contains(x) <==> (x == str("option") || x == str("optgroup")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["option", "optgroup"]).contains(x) ==> (class(x) is Implied),
{
    let s = seq!["option", "optgroup"];
    lemma_names();
    assert(names(s)[0] == str("option"));
    assert(names(s)[1] == str("optgroup"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("option") || x == str("optgroup")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `rb` and so on.
pub proof fn set_rb_rtc()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["rb", "rtc"]).contains(x) <==> (x == str("rb") || x == str("rtc")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["rb", "rtc"]).contains(x) ==> (class(x) is Implied),
{
    let s = seq!["rb", "rtc"];
    lemma_names();
    assert(names(s)[0] == str("rb"));
    assert(names(s)[1] == str("rtc"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("rb") || x == str("rtc")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `ruby`.
pub proof fn set_ruby()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["ruby"]).contains(x) <==> (x == str("ruby")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["ruby"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["ruby"];
    lemma_names();
    assert(names(s)[0] == str("ruby"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("ruby")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `rtc`.
pub proof fn set_rtc()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["rtc"]).contains(x) <==> (x == str("rtc")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["rtc"]).contains(x) ==> (class(x) is Implied),
{
    let s = seq!["rtc"];
    lemma_names();
    assert(names(s)[0] == str("rtc"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("rtc")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `rtc` and so on.
pub proof fn set_rtc_ruby()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["rtc", "ruby"]).contains(x) <==> (x == str("rtc") || x == str("ruby")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["rtc", "ruby"]).contains(x) ==> (class(x) is Implied || class(x) is Other),
{
    let s = seq!["rtc", "ruby"];
    lemma_names();
    assert(names(s)[0] == str("rtc"));
    assert(names(s)[1] == str("ruby"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("rtc") || x == str("ruby")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `address` and so on.
pub proof fn set_address_article_aside_25()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["address", "article", "aside", "blockquote", "center", "details", "dialog", "dir", "div", "dl", "fieldset", "figcaption", "figure", "footer", "header", "hgroup", "main", "menu", "nav", "ol", "p", "search", "section", "summary", "ul"]).contains(x) <==> (x == str("address") || x == str("article") || x == str("aside") || x == str("blockquote") || x == str("center") || x == str("details") || x == str("dialog") || x == str("dir") || x == str("div") || x == str("dl") || x == str("fieldset") || x == str("figcaption") || x == str("figure") || x == str("footer") || x == str("header") || x == str("hgroup") || x == str("main") || x == str("menu") || x == str("nav") || x == str("ol") || x == str("p") || x == str("search") || x == str("section") || x == str("summary") || x == str("ul")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["address", "article", "aside", "blockquote", "center", "details", "dialog", "dir", "div", "dl", "fieldset", "figcaption", "figure", "footer", "header", "hgroup", "main", "menu", "nav", "ol", "p", "search", "section", "summary", "ul"]).contains(x) ==> (class(x) is Implied || class(x) is Other),
{
    let s = seq!["address", "article", "aside", "blockquote", "center", "details", "dialog", "dir", "div", "dl", "fieldset", "figcaption", "figure", "footer", "header", "hgroup", "main", "menu", "nav", "ol", "p", "search", "section", "summary", "ul"];
    lemma_names();
    assert(names(s)[0] == str("address"));
    assert(names(s)[1] == str("article"));
    assert(names(s)[2] == str("aside"));
    assert(names(s)[3] == str("blockquote"));
    assert(names(s)[4] == str("center"));
    assert(names(s)[5] == str("details"));
    assert(names(s)[6] == str("dialog"));
    assert(names(s)[7] == str("dir"));
    assert(names(s)[8] == str("div"));
    assert(names(s)[9] == str("dl"));
    assert(names(s)[10] == str("fieldset"));
    assert(names(s)[11] == str("figcaption"));
    assert(names(s)[12] == str("figure"));
    assert(names(s)[13] == str("footer"));
    assert(names(s)[14] == str("header"));
    assert(names(s)[15] == str("hgroup"));
    assert(names(s)[16] == str("main"));
    assert(names(s)[17] == str("menu"));
    assert(names(s)[18] == str("nav"));
    assert(names(s)[19] == str("ol"));
    assert(names(s)[20] == str("p"));
    assert(names(s)[21] == str("search"));
    assert(names(s)[22] == str("section"));
    assert(names(s)[23] == str("summary"));
    assert(names(s)[24] == str("ul"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("address") || x == str("article") || x == str("aside") || x == str("blockquote") || x == str("center") || x == str("details") || x == str("dialog") || x == str("dir") || x == str("div") || x == str("dl") || x == str("fieldset") || x == str("figcaption") || x == str("figure") || x == str("footer") || x == str("header") || x == str("hgroup") || x == str("main") || x == str("menu") || x == str("nav") || x == str("ol") || x == str("p") || x == str("search") || x == str("section") || x == str("summary") || x == str("ul")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `pre` and so on.
pub proof fn set_pre_listing()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["pre", "listing"]).contains(x) <==> (x == str("pre") || x == str("listing")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["pre", "listing"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["pre", "listing"];
    lemma_names();
    assert(names(s)[0] == str("pre"));
    assert(names(s)[1] == str("listing"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("pre") || x == str("listing")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `li`.
pub proof fn set_li()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["li"]).contains(x) <==> (x == str("li")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["li"]).contains(x) ==> (class(x) is Implied),
{
    let s = seq!["li"];
    lemma_names();
    assert(names(s)[0] == str("li"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("li")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `dd` and so on.
pub proof fn set_dd_dt()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["dd", "dt"]).contains(x) <==> (x == str("dd") || x == str("dt")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["dd", "dt"]).contains(x) ==> (class(x) is Implied),
{
    let s = seq!["dd", "dt"];
    lemma_names();
    assert(names(s)[0] == str("dd"));
    assert(names(s)[1] == str("dt"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("dd") || x == str("dt")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `b` and so on.
pub proof fn set_b_big_code_12()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["b", "big", "code", "em", "font", "i", "s", "small", "strike", "strong", "tt", "u"]).contains(x) <==> (x == str("b") || x == str("big") || x == str("code") || x == str("em") || x == str("font") || x == str("i") || x == str("s") || x == str("small") || x == str("strike") || x == str("strong") || x == str("tt") || x == str("u")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["b", "big", "code", "em", "font", "i", "s", "small", "strike", "strong", "tt", "u"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["b", "big", "code", "em", "font", "i", "s", "small", "strike", "strong", "tt", "u"];
    lemma_names();
    assert(names(s)[0] == str("b"));
    assert(names(s)[1] == str("big"));
    assert(names(s)[2] == str("code"));
    assert(names(s)[3] == str("em"));
    assert(names(s)[4] == str("font"));
    assert(names(s)[5] == str("i"));
    assert(names(s)[6] == str("s"));
    assert(names(s)[7] == str("small"));
    assert(names(s)[8] == str("strike"));
    assert(names(s)[9] == str("strong"));
    assert(names(s)[10] == str("tt"));
    assert(names(s)[11] == str("u"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("b") || x == str("big") || x == str("code") || x == str("em") || x == str("font") || x == str("i") || x == str("s") || x == str("small") || x == str("strike") || x == str("strong") || x == str("tt") || x == str("u")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `applet` and so on.
pub proof fn set_applet_marquee_object()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["applet", "marquee", "object"]).contains(x) <==> (x == str("applet") || x == str("marquee") || x == str("object")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["applet", "marquee", "object"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["applet", "marquee", "object"];
    lemma_names();
    assert(names(s)[0] == str("applet"));
    assert(names(s)[1] == str("marquee"));
    assert(names(s)[2] == str("object"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("applet") || x == str("marquee") || x == str("object")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `area` and so on.
pub proof fn set_area_br_embed_6()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["area", "br", "embed", "img", "keygen", "wbr"]).contains(x) <==> (x == str("area") || x == str("br") || x == str("embed") || x == str("img") || x == str("keygen") || x == str("wbr")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["area", "br", "embed", "img", "keygen", "wbr"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["area", "br", "embed", "img", "keygen", "wbr"];
    lemma_names();
    assert(names(s)[0] == str("area"));
    assert(names(s)[1] == str("br"));
    assert(names(s)[2] == str("embed"));
    assert(names(s)[3] == str("img"));
    assert(names(s)[4] == str("keygen"));
    assert(names(s)[5] == str("wbr"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("area") || x == str("br") || x == str("embed") || x == str("img") || x == str("keygen") || x == str("wbr")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `param` and so on.
pub proof fn set_param_source_track()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["param", "source", "track"]).contains(x) <==> (x == str("param") || x == str("source") || x == str("track")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["param", "source", "track"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["param", "source", "track"];
    lemma_names();
    assert(names(s)[0] == str("param"));
    assert(names(s)[1] == str("source"));
    assert(names(s)[2] == str("track"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("param") || x == str("source") || x == str("track")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `rb` and so on.
pub proof fn set_rb_rtc_rp_4()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["rb", "rtc", "rp", "rt"]).contains(x) <==> (x == str("rb") || x == str("rtc") || x == str("rp") || x == str("rt")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["rb", "rtc", "rp", "rt"]).contains(x) ==> (class(x) is Implied),
{
    let s = seq!["rb", "rtc", "rp", "rt"];
    lemma_names();
    assert(names(s)[0] == str("rb"));
    assert(names(s)[1] == str("rtc"));
    assert(names(s)[2] == str("rp"));
    assert(names(s)[3] == str("rt"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("rb") || x == str("rtc") || x == str("rp") || x == str("rt")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `caption` and so on.
pub proof fn set_caption_col_colgroup_11()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["caption", "col", "colgroup", "frame", "head", "tbody", "td", "tfoot", "th", "thead", "tr"]).contains(x) <==> (x == str("caption") || x == str("col") || x == str("colgroup") || x == str("frame") || x == str("head") || x == str("tbody") || x == str("td") || x == str("tfoot") || x == str("th") || x == str("thead") || x == str("tr")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["caption", "col", "colgroup", "frame", "head", "tbody", "td", "tfoot", "th", "thead", "tr"]).contains(x) ==> (class(x) is Cell || class(x) is Head || class(x) is Other),
{
    let s = seq!["caption", "col", "colgroup", "frame", "head", "tbody", "td", "tfoot", "th", "thead", "tr"];
    lemma_names();
    assert(names(s)[0] == str("caption"));
    assert(names(s)[1] == str("col"));
    assert(names(s)[2] == str("colgroup"));
    assert(names(s)[3] == str("frame"));
    assert(names(s)[4] == str("head"));
    assert(names(s)[5] == str("tbody"));
    assert(names(s)[6] == str("td"));
    assert(names(s)[7] == str("tfoot"));
    assert(names(s)[8] == str("th"));
    assert(names(s)[9] == str("thead"));
    assert(names(s)[10] == str("tr"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("caption") || x == str("col") || x == str("colgroup") || x == str("frame") || x == str("head") || x == str("tbody") || x == str("td") || x == str("tfoot") || x == str("th") || x == str("thead") || x == str("tr")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `form`.
pub proof fn set_form()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["form"]).contains(x) <==> (x == str("form")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["form"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["form"];
    lemma_names();
    assert(names(s)[0] == str("form"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("form")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `address` and so on.
pub proof fn set_address_article_aside_28()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["address", "article", "aside", "blockquote", "button", "center", "details", "dialog", "dir", "div", "dl", "fieldset", "figcaption", "figure", "footer", "header", "hgroup", "listing", "main", "menu", "nav", "ol", "pre", "search", "section", "select", "summary", "ul"]).contains(x) <==> (x == str("address") || x == str("article") || x == str("aside") || x == str("blockquote") || x == str("button") || x == str("center") || x == str("details") || x == str("dialog") || x == str("dir") || x == str("div") || x == str("dl") || x == str("fieldset") || x == str("figcaption") || x == str("figure") || x == str("footer") || x == str("header") || x == str("hgroup") || x == str("listing") || x == str("main") || x == str("menu") || x == str("nav") || x == str("ol") || x == str("pre") || x == str("search") || x == str("section") || x == str("select") || x == str("summary") || x == str("ul")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["address", "article", "aside", "blockquote", "button", "center", "details", "dialog", "dir", "div", "dl", "fieldset", "figcaption", "figure", "footer", "header", "hgroup", "listing", "main", "menu", "nav", "ol", "pre", "search", "section", "select", "summary", "ul"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["address", "article", "aside", "blockquote", "button", "center", "details", "dialog", "dir", "div", "dl", "fieldset", "figcaption", "figure", "footer", "header", "hgroup", "listing", "main", "menu", "nav", "ol", "pre", "search", "section", "select", "summary", "ul"];
    lemma_names();
    assert(names(s)[0] == str("address"));
    assert(names(s)[1] == str("article"));
    assert(names(s)[2] == str("aside"));
    assert(names(s)[3] == str("blockquote"));
    assert(names(s)[4] == str("button"));
    assert(names(s)[5] == str("center"));
    assert(names(s)[6] == str("details"));
    assert(names(s)[7] == str("dialog"));
    assert(names(s)[8] == str("dir"));
    assert(names(s)[9] == str("div"));
    assert(names(s)[10] == str("dl"));
    assert(names(s)[11] == str("fieldset"));
    assert(names(s)[12] == str("figcaption"));
    assert(names(s)[13] == str("figure"));
    assert(names(s)[14] == str("footer"));
    assert(names(s)[15] == str("header"));
    assert(names(s)[16] == str("hgroup"));
    assert(names(s)[17] == str("listing"));
    assert(names(s)[18] == str("main"));
    assert(names(s)[19] == str("menu"));
    assert(names(s)[20] == str("nav"));
    assert(names(s)[21] == str("ol"));
    assert(names(s)[22] == str("pre"));
    assert(names(s)[23] == str("search"));
    assert(names(s)[24] == str("section"));
    assert(names(s)[25] == str("select"));
    assert(names(s)[26] == str("summary"));
    assert(names(s)[27] == str("ul"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("address") || x == str("article") || x == str("aside") || x == str("blockquote") || x == str("button") || x == str("center") || x == str("details") || x == str("dialog") || x == str("dir") || x == str("div") || x == str("dl") || x == str("fieldset") || x == str("figcaption") || x == str("figure") || x == str("footer") || x == str("header") || x == str("hgroup") || x == str("listing") || x == str("main") || x == str("menu") || x == str("nav") || x == str("ol") || x == str("pre") || x == str("search") || x == str("section") || x == str("select") || x == str("summary") || x == str("ul")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `a` and so on.
pub proof fn set_a_b_big_14()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["a", "b", "big", "code", "em", "font", "i", "nobr", "s", "small", "strike", "strong", "tt", "u"]).contains(x) <==> (x == str("a") || x == str("b") || x == str("big") || x == str("code") || x == str("em") || x == str("font") || x == str("i") || x == str("nobr") || x == str("s") || x == str("small") || x == str("strike") || x == str("strong") || x == str("tt") || x == str("u")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["a", "b", "big", "code", "em", "font", "i", "nobr", "s", "small", "strike", "strong", "tt", "u"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["a", "b", "big", "code", "em", "font", "i", "nobr", "s", "small", "strike", "strong", "tt", "u"];
    lemma_names();
    assert(names(s)[0] == str("a"));
    assert(names(s)[1] == str("b"));
    assert(names(s)[2] == str("big"));
    assert(names(s)[3] == str("code"));
    assert(names(s)[4] == str("em"));
    assert(names(s)[5] == str("font"));
    assert(names(s)[6] == str("i"));
    assert(names(s)[7] == str("nobr"));
    assert(names(s)[8] == str("s"));
    assert(names(s)[9] == str("small"));
    assert(names(s)[10] == str("strike"));
    assert(names(s)[11] == str("strong"));
    assert(names(s)[12] == str("tt"));
    assert(names(s)[13] == str("u"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("a") || x == str("b") || x == str("big") || x == str("code") || x == str("em") || x == str("font") || x == str("i") || x == str("nobr") || x == str("s") || x == str("small") || x == str("strike") || x == str("strong") || x == str("tt") || x == str("u")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `table` and so on.
pub proof fn set_table_template_html()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["table", "template", "html"]).contains(x) <==> (x == str("table") || x == str("template") || x == str("html")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["table", "template", "html"]).contains(x) ==> (class(x) is Html || class(x) is Table || class(x) is Template),
{
    let s = seq!["table", "template", "html"];
    lemma_names();
    assert(names(s)[0] == str("table"));
    assert(names(s)[1] == str("template"));
    assert(names(s)[2] == str("html"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("table") || x == str("template") || x == str("html")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `tbody` and so on.
pub proof fn set_tbody_tfoot_thead_5()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["tbody", "tfoot", "thead", "template", "html"]).contains(x) <==> (x == str("tbody") || x == str("tfoot") || x == str("thead") || x == str("template") || x == str("html")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["tbody", "tfoot", "thead", "template", "html"]).contains(x) ==> (class(x) is Html || class(x) is Other || class(x) is Template),
{
    let s = seq!["tbody", "tfoot", "thead", "template", "html"];
    lemma_names();
    assert(names(s)[0] == str("tbody"));
    assert(names(s)[1] == str("tfoot"));
    assert(names(s)[2] == str("thead"));
    assert(names(s)[3] == str("template"));
    assert(names(s)[4] == str("html"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("tbody") || x == str("tfoot") || x == str("thead") || x == str("template") || x == str("html")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `tr` and so on.
pub proof fn set_tr_template_html()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["tr", "template", "html"]).contains(x) <==> (x == str("tr") || x == str("template") || x == str("html")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["tr", "template", "html"]).contains(x) ==> (class(x) is Html || class(x) is Other || class(x) is Template),
{
    let s = seq!["tr", "template", "html"];
    lemma_names();
    assert(names(s)[0] == str("tr"));
    assert(names(s)[1] == str("template"));
    assert(names(s)[2] == str("html"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("tr") || x == str("template") || x == str("html")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `tbody` and so on.
pub proof fn set_tbody_tfoot_thead()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["tbody", "tfoot", "thead"]).contains(x) <==> (x == str("tbody") || x == str("tfoot") || x == str("thead")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["tbody", "tfoot", "thead"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["tbody", "tfoot", "thead"];
    lemma_names();
    assert(names(s)[0] == str("tbody"));
    assert(names(s)[1] == str("tfoot"));
    assert(names(s)[2] == str("thead"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("tbody") || x == str("tfoot") || x == str("thead")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `td` and so on.
pub proof fn set_td_th_tr()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["td", "th", "tr"]).contains(x) <==> (x == str("td") || x == str("th") || x == str("tr")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["td", "th", "tr"]).contains(x) ==> (class(x) is Cell || class(x) is Other),
{
    let s = seq!["td", "th", "tr"];
    lemma_names();
    assert(names(s)[0] == str("td"));
    assert(names(s)[1] == str("th"));
    assert(names(s)[2] == str("tr"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("td") || x == str("th") || x == str("tr")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `style` and so on.
pub proof fn set_style_script_template()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["style", "script", "template"]).contains(x) <==> (x == str("style") || x == str("script") || x == str("template")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["style", "script", "template"]).contains(x) ==> (class(x) is Other || class(x) is Template),
{
    let s = seq!["style", "script", "template"];
    lemma_names();
    assert(names(s)[0] == str("style"));
    assert(names(s)[1] == str("script"));
    assert(names(s)[2] == str("template"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("style") || x == str("script") || x == str("template")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `table` and so on.
pub proof fn set_table_tbody_template_6()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["table", "tbody", "template", "tfoot", "thead", "tr"]).contains(x) <==> (x == str("table") || x == str("tbody") || x == str("template") || x == str("tfoot") || x == str("thead") || x == str("tr")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["table", "tbody", "template", "tfoot", "thead", "tr"]).contains(x) ==> (class(x) is Other || class(x) is Table || class(x) is Template),
{
    let s = seq!["table", "tbody", "template", "tfoot", "thead", "tr"];
    lemma_names();
    assert(names(s)[0] == str("table"));
    assert(names(s)[1] == str("tbody"));
    assert(names(s)[2] == str("template"));
    assert(names(s)[3] == str("tfoot"));
    assert(names(s)[4] == str("thead"));
    assert(names(s)[5] == str("tr"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("table") || x == str("tbody") || x == str("template") || x == str("tfoot") || x == str("thead") || x == str("tr")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `body` and so on.
pub proof fn set_body_caption_col_11()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["body", "caption", "col", "colgroup", "html", "tbody", "td", "tfoot", "th", "thead", "tr"]).contains(x) <==> (x == str("body") || x == str("caption") || x == str("col") || x == str("colgroup") || x == str("html") || x == str("tbody") || x == str("td") || x == str("tfoot") || x == str("th") || x == str("thead") || x == str("tr")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["body", "caption", "col", "colgroup", "html", "tbody", "td", "tfoot", "th", "thead", "tr"]).contains(x) ==> (class(x) is Cell || class(x) is Html || class(x) is Other),
{
    let s = seq!["body", "caption", "col", "colgroup", "html", "tbody", "td", "tfoot", "th", "thead", "tr"];
    lemma_names();
    assert(names(s)[0] == str("body"));
    assert(names(s)[1] == str("caption"));
    assert(names(s)[2] == str("col"));
    assert(names(s)[3] == str("colgroup"));
    assert(names(s)[4] == str("html"));
    assert(names(s)[5] == str("tbody"));
    assert(names(s)[6] == str("td"));
    assert(names(s)[7] == str("tfoot"));
    assert(names(s)[8] == str("th"));
    assert(names(s)[9] == str("thead"));
    assert(names(s)[10] == str("tr"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("body") || x == str("caption") || x == str("col") || x == str("colgroup") || x == str("html") || x == str("tbody") || x == str("td") || x == str("tfoot") || x == str("th") || x == str("thead") || x == str("tr")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `caption` and so on.
pub proof fn set_caption_col_colgroup_9()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["caption", "col", "colgroup", "tbody", "td", "tfoot", "th", "thead", "tr"]).contains(x) <==> (x == str("caption") || x == str("col") || x == str("colgroup") || x == str("tbody") || x == str("td") || x == str("tfoot") || x == str("th") || x == str("thead") || x == str("tr")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["caption", "col", "colgroup", "tbody", "td", "tfoot", "th", "thead", "tr"]).contains(x) ==> (class(x) is Cell || class(x) is Other),
{
    let s = seq!["caption", "col", "colgroup", "tbody", "td", "tfoot", "th", "thead", "tr"];
    lemma_names();
    assert(names(s)[0] == str("caption"));
    assert(names(s)[1] == str("col"));
    assert(names(s)[2] == str("colgroup"));
    assert(names(s)[3] == str("tbody"));
    assert(names(s)[4] == str("td"));
    assert(names(s)[5] == str("tfoot"));
    assert(names(s)[6] == str("th"));
    assert(names(s)[7] == str("thead"));
    assert(names(s)[8] == str("tr"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("caption") || x == str("col") || x == str("colgroup") || x == str("tbody") || x == str("td") || x == str("tfoot") || x == str("th") || x == str("thead") || x == str("tr")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `body` and so on.
pub proof fn set_body_col_colgroup_10()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["body", "col", "colgroup", "html", "tbody", "td", "tfoot", "th", "thead", "tr"]).contains(x) <==> (x == str("body") || x == str("col") || x == str("colgroup") || x == str("html") || x == str("tbody") || x == str("td") || x == str("tfoot") || x == str("th") || x == str("thead") || x == str("tr")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["body", "col", "colgroup", "html", "tbody", "td", "tfoot", "th", "thead", "tr"]).contains(x) ==> (class(x) is Cell || class(x) is Html || class(x) is Other),
{
    let s = seq!["body", "col", "colgroup", "html", "tbody", "td", "tfoot", "th", "thead", "tr"];
    lemma_names();
    assert(names(s)[0] == str("body"));
    assert(names(s)[1] == str("col"));
    assert(names(s)[2] == str("colgroup"));
    assert(names(s)[3] == str("html"));
    assert(names(s)[4] == str("tbody"));
    assert(names(s)[5] == str("td"));
    assert(names(s)[6] == str("tfoot"));
    assert(names(s)[7] == str("th"));
    assert(names(s)[8] == str("thead"));
    assert(names(s)[9] == str("tr"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("body") || x == str("col") || x == str("colgroup") || x == str("html") || x == str("tbody") || x == str("td") || x == str("tfoot") || x == str("th") || x == str("thead") || x == str("tr")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `th` and so on.
pub proof fn set_th_td()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["th", "td"]).contains(x) <==> (x == str("th") || x == str("td")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["th", "td"]).contains(x) ==> (class(x) is Cell),
{
    let s = seq!["th", "td"];
    lemma_names();
    assert(names(s)[0] == str("th"));
    assert(names(s)[1] == str("td"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("th") || x == str("td")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `caption` and so on.
pub proof fn set_caption_col_colgroup_6()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["caption", "col", "colgroup", "tbody", "tfoot", "thead"]).contains(x) <==> (x == str("caption") || x == str("col") || x == str("colgroup") || x == str("tbody") || x == str("tfoot") || x == str("thead")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["caption", "col", "colgroup", "tbody", "tfoot", "thead"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["caption", "col", "colgroup", "tbody", "tfoot", "thead"];
    lemma_names();
    assert(names(s)[0] == str("caption"));
    assert(names(s)[1] == str("col"));
    assert(names(s)[2] == str("colgroup"));
    assert(names(s)[3] == str("tbody"));
    assert(names(s)[4] == str("tfoot"));
    assert(names(s)[5] == str("thead"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("caption") || x == str("col") || x == str("colgroup") || x == str("tbody") || x == str("tfoot") || x == str("thead")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `body` and so on.
pub proof fn set_body_caption_col_8()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["body", "caption", "col", "colgroup", "html", "td", "th", "tr"]).contains(x) <==> (x == str("body") || x == str("caption") || x == str("col") || x == str("colgroup") || x == str("html") || x == str("td") || x == str("th") || x == str("tr")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["body", "caption", "col", "colgroup", "html", "td", "th", "tr"]).contains(x) ==> (class(x) is Cell || class(x) is Html || class(x) is Other),
{
    let s = seq!["body", "caption", "col", "colgroup", "html", "td", "th", "tr"];
    lemma_names();
    assert(names(s)[0] == str("body"));
    assert(names(s)[1] == str("caption"));
    assert(names(s)[2] == str("col"));
    assert(names(s)[3] == str("colgroup"));
    assert(names(s)[4] == str("html"));
    assert(names(s)[5] == str("td"));
    assert(names(s)[6] == str("th"));
    assert(names(s)[7] == str("tr"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("body") || x == str("caption") || x == str("col") || x == str("colgroup") || x == str("html") || x == str("td") || x == str("th") || x == str("tr")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `caption` and so on.
pub proof fn set_caption_col_colgroup_7()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["caption", "col", "colgroup", "tbody", "tfoot", "thead", "tr"]).contains(x) <==> (x == str("caption") || x == str("col") || x == str("colgroup") || x == str("tbody") || x == str("tfoot") || x == str("thead") || x == str("tr")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["caption", "col", "colgroup", "tbody", "tfoot", "thead", "tr"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["caption", "col", "colgroup", "tbody", "tfoot", "thead", "tr"];
    lemma_names();
    assert(names(s)[0] == str("caption"));
    assert(names(s)[1] == str("col"));
    assert(names(s)[2] == str("colgroup"));
    assert(names(s)[3] == str("tbody"));
    assert(names(s)[4] == str("tfoot"));
    assert(names(s)[5] == str("thead"));
    assert(names(s)[6] == str("tr"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("caption") || x == str("col") || x == str("colgroup") || x == str("tbody") || x == str("tfoot") || x == str("thead") || x == str("tr")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `body` and so on.
pub proof fn set_body_caption_col_7()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["body", "caption", "col", "colgroup", "html", "td", "th"]).contains(x) <==> (x == str("body") || x == str("caption") || x == str("col") || x == str("colgroup") || x == str("html") || x == str("td") || x == str("th")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["body", "caption", "col", "colgroup", "html", "td", "th"]).contains(x) ==> (class(x) is Cell || class(x) is Html || class(x) is Other),
{
    let s = seq!["body", "caption", "col", "colgroup", "html", "td", "th"];
    lemma_names();
    assert(names(s)[0] == str("body"));
    assert(names(s)[1] == str("caption"));
    assert(names(s)[2] == str("col"));
    assert(names(s)[3] == str("colgroup"));
    assert(names(s)[4] == str("html"));
    assert(names(s)[5] == str("td"));
    assert(names(s)[6] == str("th"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("body") || x == str("caption") || x == str("col") || x == str("colgroup") || x == str("html") || x == str("td") || x == str("th")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `body` and so on.
pub proof fn set_body_caption_col_5()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["body", "caption", "col", "colgroup", "html"]).contains(x) <==> (x == str("body") || x == str("caption") || x == str("col") || x == str("colgroup") || x == str("html")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["body", "caption", "col", "colgroup", "html"]).contains(x) ==> (class(x) is Html || class(x) is Other),
{
    let s = seq!["body", "caption", "col", "colgroup", "html"];
    lemma_names();
    assert(names(s)[0] == str("body"));
    assert(names(s)[1] == str("caption"));
    assert(names(s)[2] == str("col"));
    assert(names(s)[3] == str("colgroup"));
    assert(names(s)[4] == str("html"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("body") || x == str("caption") || x == str("col") || x == str("colgroup") || x == str("html")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `caption` and so on.
pub proof fn set_caption_colgroup_tbody_5()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["caption", "colgroup", "tbody", "tfoot", "thead"]).contains(x) <==> (x == str("caption") || x == str("colgroup") || x == str("tbody") || x == str("tfoot") || x == str("thead")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["caption", "colgroup", "tbody", "tfoot", "thead"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["caption", "colgroup", "tbody", "tfoot", "thead"];
    lemma_names();
    assert(names(s)[0] == str("caption"));
    assert(names(s)[1] == str("colgroup"));
    assert(names(s)[2] == str("tbody"));
    assert(names(s)[3] == str("tfoot"));
    assert(names(s)[4] == str("thead"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("caption") || x == str("colgroup") || x == str("tbody") || x == str("tfoot") || x == str("thead")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `color` and so on.
pub proof fn set_color_face_size()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["color", "face", "size"]).contains(x) <==> (x == str("color") || x == str("face") || x == str("size")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["color", "face", "size"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["color", "face", "size"];
    lemma_names();
    assert(names(s)[0] == str("color"));
    assert(names(s)[1] == str("face"));
    assert(names(s)[2] == str("size"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("color") || x == str("face") || x == str("size")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `b` and so on.
pub proof fn set_b_big_blockquote_44()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["b", "big", "blockquote", "body", "br", "center", "code", "dd", "div", "dl", "dt", "em", "embed", "h1", "h2", "h3", "h4", "h5", "h6", "head", "hr", "i", "img", "li", "listing", "menu", "meta", "nobr", "ol", "p", "pre", "ruby", "s", "small", "span", "strong", "strike", "sub", "sup", "table", "tt", "u", "ul", "var"]).contains(x) <==> (x == str("b") || x == str("big") || x == str("blockquote") || x == str("body") || x == str("br") || x == str("center") || x == str("code") || x == str("dd") || x == str("div") || x == str("dl") || x == str("dt") || x == str("em") || x == str("embed") || x == str("h1") || x == str("h2") || x == str("h3") || x == str("h4") || x == str("h5") || x == str("h6") || x == str("head") || x == str("hr") || x == str("i") || x == str("img") || x == str("li") || x == str("listing") || x == str("menu") || x == str("meta") || x == str("nobr") || x == str("ol") || x == str("p") || x == str("pre") || x == str("ruby") || x == str("s") || x == str("small") || x == str("span") || x == str("strong") || x == str("strike") || x == str("sub") || x == str("sup") || x == str("table") || x == str("tt") || x == str("u") || x == str("ul") || x == str("var")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["b", "big", "blockquote", "body", "br", "center", "code", "dd", "div", "dl", "dt", "em", "embed", "h1", "h2", "h3", "h4", "h5", "h6", "head", "hr", "i", "img", "li", "listing", "menu", "meta", "nobr", "ol", "p", "pre", "ruby", "s", "small", "span", "strong", "strike", "sub", "sup", "table", "tt", "u", "ul", "var"]).contains(x) ==> (class(x) is Head || class(x) is Implied || class(x) is Other || class(x) is Table),
{
    let s = seq!["b", "big", "blockquote", "body", "br", "center", "code", "dd", "div", "dl", "dt", "em", "embed", "h1", "h2", "h3", "h4", "h5", "h6", "head", "hr", "i", "img", "li", "listing", "menu", "meta", "nobr", "ol", "p", "pre", "ruby", "s", "small", "span", "strong", "strike", "sub", "sup", "table", "tt", "u", "ul", "var"];
    lemma_names();
    assert(names(s)[0] == str("b"));
    assert(names(s)[1] == str("big"));
    assert(names(s)[2] == str("blockquote"));
    assert(names(s)[3] == str("body"));
    assert(names(s)[4] == str("br"));
    assert(names(s)[5] == str("center"));
    assert(names(s)[6] == str("code"));
    assert(names(s)[7] == str("dd"));
    assert(names(s)[8] == str("div"));
    assert(names(s)[9] == str("dl"));
    assert(names(s)[10] == str("dt"));
    assert(names(s)[11] == str("em"));
    assert(names(s)[12] == str("embed"));
    assert(names(s)[13] == str("h1"));
    assert(names(s)[14] == str("h2"));
    assert(names(s)[15] == str("h3"));
    assert(names(s)[16] == str("h4"));
    assert(names(s)[17] == str("h5"));
    assert(names(s)[18] == str("h6"));
    assert(names(s)[19] == str("head"));
    assert(names(s)[20] == str("hr"));
    assert(names(s)[21] == str("i"));
    assert(names(s)[22] == str("img"));
    assert(names(s)[23] == str("li"));
    assert(names(s)[24] == str("listing"));
    assert(names(s)[25] == str("menu"));
    assert(names(s)[26] == str("meta"));
    assert(names(s)[27] == str("nobr"));
    assert(names(s)[28] == str("ol"));
    assert(names(s)[29] == str("p"));
    assert(names(s)[30] == str("pre"));
    assert(names(s)[31] == str("ruby"));
    assert(names(s)[32] == str("s"));
    assert(names(s)[33] == str("small"));
    assert(names(s)[34] == str("span"));
    assert(names(s)[35] == str("strong"));
    assert(names(s)[36] == str("strike"));
    assert(names(s)[37] == str("sub"));
    assert(names(s)[38] == str("sup"));
    assert(names(s)[39] == str("table"));
    assert(names(s)[40] == str("tt"));
    assert(names(s)[41] == str("u"));
    assert(names(s)[42] == str("ul"));
    assert(names(s)[43] == str("var"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("b") || x == str("big") || x == str("blockquote") || x == str("body") || x == str("br") || x == str("center") || x == str("code") || x == str("dd") || x == str("div") || x == str("dl") || x == str("dt") || x == str("em") || x == str("embed") || x == str("h1") || x == str("h2") || x == str("h3") || x == str("h4") || x == str("h5") || x == str("h6") || x == str("head") || x == str("hr") || x == str("i") || x == str("img") || x == str("li") || x == str("listing") || x == str("menu") || x == str("meta") || x == str("nobr") || x == str("ol") || x == str("p") || x == str("pre") || x == str("ruby") || x == str("s") || x == str("small") || x == str("span") || x == str("strong") || x == str("strike") || x == str("sub") || x == str("sup") || x == str("table") || x == str("tt") || x == str("u") || x == str("ul") || x == str("var")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `br` and so on.
pub proof fn set_br_p()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["br", "p"]).contains(x) <==> (x == str("br") || x == str("p")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["br", "p"]).contains(x) ==> (class(x) is Implied || class(x) is Other),
{
    let s = seq!["br", "p"];
    lemma_names();
    assert(names(s)[0] == str("br"));
    assert(names(s)[1] == str("p"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("br") || x == str("p")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `mglyph` and so on.
pub proof fn set_mglyph_malignmark()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["mglyph", "malignmark"]).contains(x) <==> (x == str("mglyph") || x == str("malignmark")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["mglyph", "malignmark"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["mglyph", "malignmark"];
    lemma_names();
    assert(names(s)[0] == str("mglyph"));
    assert(names(s)[1] == str("malignmark"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("mglyph") || x == str("malignmark")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `title` and so on.
pub proof fn set_title_textarea()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["title", "textarea"]).contains(x) <==> (x == str("title") || x == str("textarea")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["title", "textarea"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["title", "textarea"];
    lemma_names();
    assert(names(s)[0] == str("title"));
    assert(names(s)[1] == str("textarea"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("title") || x == str("textarea")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `style` and so on.
pub proof fn set_style_xmp_iframe_5()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["style", "xmp", "iframe", "noembed", "noframes"]).contains(x) <==> (x == str("style") || x == str("xmp") || x == str("iframe") || x == str("noembed") || x == str("noframes")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["style", "xmp", "iframe", "noembed", "noframes"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["style", "xmp", "iframe", "noembed", "noframes"];
    lemma_names();
    assert(names(s)[0] == str("style"));
    assert(names(s)[1] == str("xmp"));
    assert(names(s)[2] == str("iframe"));
    assert(names(s)[3] == str("noembed"));
    assert(names(s)[4] == str("noframes"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("style") || x == str("xmp") || x == str("iframe") || x == str("noembed") || x == str("noframes")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `script`.
pub proof fn set_script()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["script"]).contains(x) <==> (x == str("script")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["script"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["script"];
    lemma_names();
    assert(names(s)[0] == str("script"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("script")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `noscript`.
pub proof fn set_noscript()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["noscript"]).contains(x) <==> (x == str("noscript")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["noscript"]).contains(x) ==> (class(x) is Noscript),
{
    let s = seq!["noscript"];
    lemma_names();
    assert(names(s)[0] == str("noscript"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("noscript")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// `plaintext`.
pub proof fn set_plaintext()
    ensures
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["plaintext"]).contains(x) <==> (x == str("plaintext")),
        forall|x: Seq<u32>| #![trigger class(x)] names(seq!["plaintext"]).contains(x) ==> (class(x) is Other),
{
    let s = seq!["plaintext"];
    lemma_names();
    assert(names(s)[0] == str("plaintext"));
    assert forall|x: Seq<u32>| #![trigger class(x)] names(s).contains(x) implies (x == str("plaintext")) by {
        let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == x;
        assert(names(s)[i] == str(s[i]));
    }
}

/// The other way round, for the classes with one name.
pub proof fn class_is()
    ensures
        forall|x: Seq<u32>| #[trigger] class(x) is Html <==> x == str("html"),
        forall|x: Seq<u32>| #[trigger] class(x) is Head <==> x == str("head"),
        forall|x: Seq<u32>| #[trigger] class(x) is Template <==> x == str("template"),
        forall|x: Seq<u32>| #[trigger] class(x) is Frameset <==> x == str("frameset"),
        forall|x: Seq<u32>| #[trigger] class(x) is Table <==> x == str("table"),
        forall|x: Seq<u32>| #[trigger] class(x) is Noscript <==> x == str("noscript"),
        forall|x: Seq<u32>| #[trigger] class(x) is Cell <==> x == str("td") || x == str("th"),
{
    lemma_classes_differ();
}

} // verus!

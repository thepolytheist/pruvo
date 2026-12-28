//! The verified XML parser (Phase 3 in `docs/plan.md`).
//!
//! Planned stages (decision 0018), over the whole input in memory (nothing is streamed): decode
//! (bytes to Unicode scalar values), normalize line ends, recognize the document into a skeleton,
//! bind the DTD's declarations, the checks before expansion (Check A), the budgeted DTD reading and
//! entity expansion, the checks after it (Check B, with the namespace name rules), the tree's
//! limits, then namespaces and the tree: the order of `spec_document_result`.
//!
//! Theorems T1 to T7 in the plan's verification matrix are proven here against
//! `pruvo-xml-spec`. Their statements are in [`theorems`] (decision 0017). Implemented so far: the
//! decode stage (detection and decoders in [`decode`], the encoding declaration and the whole
//! stage in [`decl`]), the normalize stage ([`normalize`]), and the leaf, tag, element and declaration recognizers
//! of the recognize stage ([`lex`], [`tags`], [`element`], and so far `ExternalID`, `NotationDecl`
//! and `EntityDecl` in [`decls`], `AttlistDecl` in [`attlist`], `elementdecl` in [`elemdecl`],
//! `markupdecl`, the internal subset and `doctypedecl` in [`doctype`], `XMLDecl` in [`xmldecl`],
//! the runs of `Misc` in [`prolog`], and the whole `document` in [`document`], which decides rule
//! [1]), with the composition lemmas they share ([`seq`]). [`document`] returns the document's
//! skeleton ([`skeleton`], decision 0018, section 1): the spans of the prolog's items, the document
//! type declaration and its internal subset's items, and the document element's events, which
//! [`element`] records; it splits the text as the spec's `outcome::split_at` does. The checks
//! before expansion read the skeleton ([`check`]): so far the internal subset's rules, with WFC PEs
//! in Internal Subset decided while the subset is recognized ([`pes`]), and WFC Element Type Match,
//! a walk over the document element's events with a stack of open names ([`typematch`]), and WFC
//! Unique Att Spec, a walk over the same events ([`uniqueatt`]). Each start or empty-element tag
//! records its attributes, [`atts`] proves that a tag meets the constraint exactly when no two of
//! them have the same name, and [`sortnames`] decides that with a merge sort of their names, in
//! `N log N` steps. WFC Entity Declared is decided too ([`check::entity_declared_result`]): whether
//! the constraint applies is read off the prolog ([`entexempt`]: the XML declaration's
//! `standalone='yes'`, an external identifier after the document type's name, a
//! parameter-entity reference among the subset's items), and where it does, the names of the
//! general entities the internal subset declares in declarations of its own ([`entnames`]) are
//! sorted once and looked up ([`entdecl`]) during a walk over the document element's events and
//! attribute values ([`entwalk`]).
//!
//! Bind (decision 0019) has its first parts: the value and legality of a character reference
//! ([`charref`]) and the replacement text of an entity value ([`rtext`]), each in one pass; the
//! items of a replacement text read as an internal subset ([`rtitems`]), and how those items meet
//! the spec's reading ([`readsplit`]); an internal parameter-entity declaration taken apart into
//! its name and replacement text, and the name of any parameter-entity declaration ([`pedecl`]);
//! the declaration tree of decision 0019, each internal parameter entity's replacement text a node
//! ([`dtree`]); and the names of the tree numbered, equal numbers for equal names, those of
//! parameter entities and those of general entities ([`peids`]). Over these, [`bind`] reads the internal subset as `params::dtd_read` does,
//! with tables by name number and a cache of the replacement texts' readings ([`bindcache`]): a
//! reading is used again when it met no reference to an undeclared parameter entity, or when no
//! parameter entity has been bound to an internal entity since it was taken (decision 0019,
//! section 1; the rule that marks a reading as having met none is conservative, see
//! `bindcache::Entry`). The nesting of parameter entities runs on an explicit stack of frames
//! ([`bindstack`]), never on the native call stack. It is proven equal to `dtd_read`, in at most `4 * BIND_K` steps per unit of
//! `theorems::bind_work_of` plus the numberings' cost. As it reads, it keeps a table of each
//! general entity's binding declaration in the DTD as read, its first ([`getab`]): the spec's
//! `entities::ge_binds` over the DTD as read is that declaration's ([`gebinds`]). Each binding
//! declaration's `EntityDef` is classified as unparsed, external, or an entity value with a `<`
//! ([`entkind`]), and the names bound in each kind are gathered and sorted ([`badnames`]), for
//! WFC Parsed Entity, No External Entity References and No `<` in Attribute Values; [`kindwalk`]
//! checks each over the document element with the walk of WFC Entity Declared, proven equal to the
//! spec's constraint. The budgeted reading of the internal subset, `params::dtd_read_b`, runs on
//! the same tables and the same kind of explicit stack ([`readbm`], with the reading's cases in
//! [`readb`]): it measures the depth, count and size of the parameter-entity expansions as it
//! reads, stops at the first limit passed, and is proven equal to `dtd_read_b`, in steps linear in
//! the subset's length and the budget's count and size limits. When that reading fails or stops
//! at a limit, its first event is the outcome of expansion ([`dtdb`]).
//!
//! Expansion has its first parts: each general entity's replacement text in the DTD as read, by
//! the entry of Bind's table that binds it, and the names bound, sorted with their entries
//! ([`gerts`], with an index of them in [`nameidx`]); and the references of a replacement text read in content or in an attribute value,
//! when it is in that context's grammar ([`rtrefs`]: content by the element recognizer on the text
//! wrapped in an element, the references by the scanning machine of `interp::refscan`). Over these, the
//! reference graph ([`rgraph`]): a node for each bound entity in each context, content or attribute
//! value, and an edge for each reference of its replacement text to a bound entity, proven to be
//! the spec's `expansion::ref_edge`, its paths the spec's `ref_path`. The graph keeps each text's
//! events ([`pframe::RtW`]), which the later stages read as content. The document element's
//! references are the search's starting points ([`docroots`]); a search of the graph ([`reach`])
//! marks exactly the bound entities the spec reaches from them, and four constraints are checked
//! on the replacement texts of the marked nodes ([`rtchecks`]): Legal Character, `content`, No `<`
//! in Attribute Values and the `AttValue` text. Parsed Entity and No External Entity References
//! are read off the marked nodes too, from a flag per entry for the names the DTD as read binds to
//! unparsed and to external entities ([`kindflags`], [`namechecks`]). Each of the six is proven
//! equal to the spec's constraint over the references the document element reaches.
//!
//! WFC Entity Declared reads the replacement texts of the internal subset's own declarations
//! instead, where an entity binds at its first declaration, also after a parameter-entity
//! reference. Over the skeleton's items of the subset, that is the first declaration item named
//! after it ([`rawbind`]). A second table, read off the tree's root node without its
//! parameter-entity references ([`rawtab`]), binds as the subset itself does, so the same graph and
//! search serve; every reference reached must name a declared or a predefined entity
//! ([`declchecks`]). When Bind bound every entity to the subset's own declaration, the two tables
//! agree, and the graph over the DTD as read is that graph: it is built only once.
//!
//! WFC No Recursion is read off the same marks: no reference reached leads back to its own entity.
//! In the same context that is a cycle through a marked node, found by one depth-first search
//! ([`cycles`]). A replacement text read in an attribute value holds only references in an
//! attribute value, so a path from an entity in content to the same entity in an attribute value
//! crosses one switch, an edge from content into an attribute value; for each marked switch, two
//! searches decide whether such a path runs through it ([`norec`]). That is the part of the work
//! decision 0020 adds to T4b as `theorems::ref_work`.
//!
//! The references in attribute-list default values are roots too, each read against the DTD as
//! read before its declaration (decision 0009). The budgeted reading writes that DTD out, so its
//! `AttlistDecl`s are found by scanning it: a run of declarations and white space splits one way,
//! and `params::dtd_roots` lists exactly its `AttlistDecl`s, in order, each after the text before it
//! ([`atroots`]). The reading also records where each general entity's binding declaration ends
//! ([`gepos`]), so a root sees an entity declared exactly when that declaration ends before it.
//! Bind's table, masked to the entities declared before a root, is the table of the DTD as read
//! there ([`rootmask`]), so the graph, the search and the checks above serve each root unchanged
//! ([`dfltchecks`]). A default value's references are all in an attribute value ([`attonly`]), so
//! from a root No Recursion is a cycle search only. One pass over the `AttlistDecl`s runs those
//! checks for every root with references and gives, for each constraint, whether every root passes
//! it: a scan of every declaration, linear in the DTD as read and the number of roots, and one
//! root's bound per root with references ([`dfltall`]).
//!
//! WFC Entity Declared on the default values looks only at the internal subset's own
//! `AttlistDecl`s, each against the subset's own declarations before it, and only where it applies,
//! where the reading is never cut: there those roots are exactly the subset's own `AttlistDecl`
//! items ([`toproots`]). The table of the subset as written, built item by item, describes the text
//! before each of them when it reaches it, and serves there the graph, the search and the checks of
//! [`declchecks`] unchanged, so each is checked as the table is built, with nothing copied or kept
//! ([`dfltdecl`]).
//!
//! The measures of expansion (decision 0020, step 4): where no reference reached lies on a cycle,
//! the search that finds cycles also lists the marked nodes in a topological order
//! ([`cycles::topo_order`]). Each node's measures, depth, count and size, are then summarized with
//! each component capped, as the spec's checker summarizes them, from its children's, in that
//! order, and a list of roots from its nodes' ([`measures`]): one reading of each replacement text
//! and a lookup per reference. The default values' measures are each root's, over the graph its
//! checks use, combined over every root; a root that reaches a cycle has none, and breaks No
//! Recursion ([`dfltmeas`]).
//! The document element's are those of its references, and the three combined with the measure
//! of reading the internal subset decide which limits the document exceeds, proven to be
//! `expansion::exceeds` ([`docmeas`]).
//!
//! WFC Legal Character on what the document writes (decision 0010): the document element's
//! character references ([`legal::elem_legal`]), and each declaration of an internal subset with
//! its entity value and default values legal ([`doctype::rec_markupdecl`] with its legal flag,
//! through [`lex::ev_legal`], [`decls::rec_entity_decl`] and [`legal::attlist_legal`]), and a whole
//! text read as an internal subset, with every declaration legal (`expansion::int_subset_legal_chars`,
//! [`doctype::rec_subset_close`] with its legal flag, [`rtitems::closed_legal`]): the internal
//! subset as written ([`rtitems::text_legal`], on a copy) and the DTD as read
//! ([`rtitems::text_legal_vec`], in place), which alone is read when the two are the same text.
//!
//! The spec's eight entity constraints at the document's one split, in the parser's terms
//! ([`splitok`]): `constraint(w)(s)` is `parts_ok`, a conjunction of the predicates the
//! parser's checks decide over the document element's references, the default values' roots,
//! the subset's own declarations, and the texts themselves (`lemma_parts_ok`).
//!
//! The first of those eight constraints the document breaks ([`xresult::first_broken`]), once
//! the budgeted reading has succeeded and handed on its tables ([`dtdb::dtd_b_state`]): the
//! checks run over the graph of the DTD as read, the default values' roots, the subset's own
//! declarations and the texts, and each constraint is read off them as `parts_ok` states it,
//! with where Entity Declared applies read off the skeleton's prolog
//! ([`xresult::lemma_declaring_skel`]).
//!
//! The outcome of expansion, proven to be `expansion::spec_expansion_result`
//! ([`xoutcome::expansion_result`]): the budgeted reading's first event, then the first broken
//! constraint, then the limits the document's expansions exceed ([`xoutcome::limits_of`]), for a
//! document whose internal subset meets WFC PEs in Internal Subset.

#![forbid(unsafe_code)]

// Verus requires its builtins in scope in every verified crate, even an empty one.
#[allow(unused_imports)]
use vstd::prelude::*;

// The theorem statements use only spec functions, which normal builds erase; this keeps the
// dependency on the spec visible to cargo there.
use pruvo_xml_spec as _;

pub mod anorm;
pub mod atroots;
pub mod attdefs;
pub mod attlist;
pub mod attnames;
pub mod attonly;
pub mod atts;
pub mod badnames;
pub mod badvals;
pub mod bind;
pub mod bindcache;
pub mod bindstack;
pub mod bulk;
pub mod cascade;
pub mod charref;
pub mod check;
pub mod cycles;
pub mod decl;
pub mod declchecks;
pub mod decls;
pub mod declvals;
pub mod decode;
pub mod dents;
pub mod dfltall;
pub mod dfltchecks;
pub mod dfltdecl;
pub mod dfltmeas;
pub mod dnorm;
pub mod dntab;
pub mod docmeas;
pub mod docmodelx;
pub mod docparts;
pub mod docresult;
pub mod docroots;
pub mod doctype;
pub mod document;
pub mod dorder;
pub mod dtag;
pub mod dtdb;
pub mod dtree;
pub mod dvmeas;
pub mod dvrefs;
pub mod dvtab;
pub mod dwalk;
pub mod elemdecl;
pub mod element;
pub mod entdecl;
pub mod entexempt;
pub mod entkind;
pub mod entnames;
pub mod entwalk;
pub mod evlk;
pub mod firstdef;
pub mod gebinds;
pub mod gepos;
pub mod gerts;
pub mod getab;
pub mod kindflags;
pub mod kindwalk;
pub mod legal;
pub mod lex;
pub mod measures;
pub mod mpot;
pub mod namechecks;
pub mod nameidx;
pub mod nametrace;
pub mod ndx;
pub mod nodtd;
pub mod norec;
pub mod normalize;
pub mod nsapart;
pub mod nsatt;
pub mod nscheck;
pub mod nsdecl;
pub mod nsdtd;
pub mod nselem;
pub mod nsenv;
pub mod nsmisc;
pub mod nsname;
pub mod nsoos;
pub mod nsproc;
pub mod nsptab;
pub mod nsq;
pub mod nsscope;
pub mod nsstage;
pub mod nsstart;
pub mod nstag;
pub mod nstree;
pub mod nsuniq;
pub mod nswalk;
pub mod nswork;
pub mod nsx;
pub mod oosa;
pub mod oosb;
pub mod oosbroot;
pub mod oosbtab;
pub mod oosbtag;
pub mod oosbwalk;
pub mod ownitems;
pub mod parse;
pub mod pcomp;
pub mod pedecl;
pub mod peids;
pub mod pes;
pub mod pframe;
pub mod pleaf;
pub mod pref;
pub mod pres;
pub mod prolog;
pub mod pstep;
pub mod ptag;
pub mod ptdoc;
pub mod ptrace;
pub mod ptree;
pub mod ptstage;
pub mod pwalk;
pub mod rawbind;
pub mod rawtab;
pub mod reach;
pub mod readb;
pub mod readbm;
pub mod readle;
pub mod readsplit;
pub mod refsin;
pub mod rgraph;
pub mod rootmask;
pub mod rreach;
pub mod rtchecks;
pub mod rtetm;
pub mod rtext;
pub mod rtitems;
pub mod rtrefs;
pub mod seq;
pub mod sizes;
pub mod skeleton;
pub mod sortnames;
pub mod splitok;
pub mod tagall;
pub mod tagatts;
pub mod tagdflt;
pub mod tagnames;
pub mod tagparts;
pub mod tags;
pub mod theorems;
pub mod tlimits;
pub mod toproots;
pub mod treesum;
pub mod ttab;
pub mod typematch;
pub mod uniqueatt;
pub mod wcost;
pub mod wpot;
pub mod xcost;
pub mod xmldecl;
pub mod xoutcome;
pub mod xresult;

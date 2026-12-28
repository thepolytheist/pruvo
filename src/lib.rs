//! Pruvo: a formally specified, machine-checked XML 1.0 + Namespaces parser.
//!
//! This crate is the public facade. It re-exports the executable specification
//! ([`spec`]); the verified parser will be re-exported here once it exists.
//! See `docs/plan.md` for the roadmap.

pub use pruvo_xml_spec as spec;

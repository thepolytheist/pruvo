//! Executable specification of XML 1.0 (Fifth Edition) and Namespaces in XML 1.0
//! (Third Edition), written in Verus.
//!
//! This is the trusted artifact of the project. Rules for changing it:
//!
//! - One `spec fn` per numbered production, named after it (`p_element`, ...).
//! - One predicate per well-formedness or namespace constraint, tagged with a
//!   stable rule ID (for example `WFC-ELEMENT-TYPE-MATCH`).
//! - Every item cites the section of the W3C text it encodes.
//! - Spec changes land in their own PR, never together with proof changes, and
//!   link a ledger entry explaining why.

#![forbid(unsafe_code)]

pub mod chars;

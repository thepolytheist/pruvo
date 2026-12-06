//! The executable reference interpreter: one checker per spec item, each proven equal to
//! it (`ensures r == <spec fn>(...)`).
//!
//! Everything in this module is implementation and proof. The definitions it must agree
//! with live outside `interp/`, so a diff that touches only `interp/` cannot change what the
//! spec says.

pub mod attlist;
pub mod attrs;
pub mod build;
pub mod cdata;
pub mod chardata;
pub mod chars;
pub mod comment;
pub mod common;
pub mod content;
pub mod defaults;
pub mod depth;
pub mod docmodel;
pub mod doctree;
pub mod document;
pub mod dtd;
pub mod element;
pub mod element_decl;
pub mod encoding;
pub mod ends;
pub mod entities;
pub mod entity_decl;
pub mod expansion;
pub mod fuel;
pub mod grammar;
pub mod measure;
pub mod model;
pub mod names;
pub mod namespaces;
pub mod normalize;
pub mod normexists;
pub mod notation;
pub mod notree;
pub mod nsnames;
pub mod outcome;
pub mod params;
pub mod pi;
pub mod prolog;
pub mod prolog_layout;
pub mod references;
pub mod refgraph;
pub mod refscan;
pub mod simtrace;
pub mod split;
pub mod t4a;
pub mod tagfuel;
pub mod tagread;
pub mod tags;
pub mod tagsuniq;
pub mod traced;
pub mod tree;
pub mod treefuel;
pub mod treel;
pub mod treelimits;
pub mod treemeasure;
pub mod treetags;
pub mod unique;
pub mod unread;
pub mod xml_decl;

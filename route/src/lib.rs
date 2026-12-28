//! A chain's route search, as a crate of its own so that a realizer's
//! timing engine can call it without depending on derive (play_launch #31).
//! std and serde only.
//!
//! - [`route`]: the search's input as data.
//! - [`search`]: the one route search over it.
//! - [`every`]: every route of a chain, for a verdict per route.
//!
//! derive re-exports them as `derive::route`, `derive::search` and
//! `derive::every`.

pub mod every;
pub mod route;
pub mod search;

//! ros-contract's certificate format: the cases `rta-check` reads, as typed
//! Rust, with a writer and a reader for them, and the answer lines it
//! prints.
//!
//! - [`format`](mod@crate::format): one struct per case shape of `proofs/docs/rta-check-format.md`
//!   (formats 1 to 21), field names as the document spells its keys.
//! - [`Line`]: one input line, the case and its format number;
//!   [`Line::to_line`] writes it and [`Line::parse`] reads it back.
//! - [`answer`]: the checker's output lines, read by [`Answers::parse`].
//! - `check` (feature `check`, off by default): the Rust port of the Lean
//!   checker for formats 1 to 6 and 13, which answers a case as `rta-check`
//!   does, and `least_claim`, the least claim a case's check accepts.
//!
//! Every number is a unit-free `u64`. The checker never learns the time
//! unit: the producer chooses one and states it nowhere, so this crate has
//! no unit types and no unit keys.
//!
//! An optional fact is an `Option` and is never given a default here. An
//! absent fact and a false one are different answers to the checker (an
//! unstated `bursts` is `unanalysable`, a stated `false` is judged), so
//! `None` is written as an absent key and an absent key is read as `None`.
//!
//! What this crate does not do: map an executor to a case. Which tasks a
//! core has, at which levels and with which costs, is each producer's own
//! knowledge; this crate only carries what the producer states and refuses
//! a line the checker would refuse for its shape.

pub mod answer;
#[cfg(feature = "check")]
pub mod check;
mod error;
pub mod format;
mod line;
mod rules;

pub use answer::{Answer, Answers};
pub use error::{EncodeError, ParseError, Refusal};
pub use line::Line;

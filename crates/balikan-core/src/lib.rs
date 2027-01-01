//! The value types of the Balikan sync engine.
//!
//! Each type is checked once, when a value is created, so a value stays valid for as long as it
//! has that type. Nothing here reads a clock, makes random numbers, or says how a value is saved
//! or sent.

mod counter;
mod id;
mod position;

pub use counter::{ChangeNumber, CounterError, UsedUp, Version};
pub use id::{AllZero, ChangeId, HistoryNumber, NotUuidV4, StreamId};
pub use position::{DifferentHistories, Position};

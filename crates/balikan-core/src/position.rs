//! A place in the server's data.

use crate::{HistoryNumber, Version};
use std::cmp::Ordering;
use thiserror::Error;

/// The two positions are in different histories, so neither comes before the other.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Error)]
#[error("positions in different histories can't be compared")]
pub struct DifferentHistories;

/// A history and a version in it.
///
/// Version 5 of one history has nothing to do with version 5 of another. So `<` and `>` don't
/// work on positions, and [`compare`](Self::compare) makes the caller handle that case:
///
/// ```compile_fail,E0369
/// use balikan_core::Position;
///
/// fn is_behind(device: Position, server: Position) -> bool {
///     device < server
/// }
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Position {
    history: HistoryNumber,
    version: Version,
}

impl Position {
    /// The place of `version` in `history`.
    #[must_use]
    pub const fn new(history: HistoryNumber, version: Version) -> Self {
        Self { history, version }
    }

    /// The history it's in.
    #[must_use]
    pub const fn history(self) -> HistoryNumber {
        self.history
    }

    /// The version in that history.
    #[must_use]
    pub const fn version(self) -> Version {
        self.version
    }

    /// Whether this position comes before `other`, after it, or is the same.
    ///
    /// # Errors
    ///
    /// [`DifferentHistories`] if they aren't in the same history.
    pub fn compare(self, other: Self) -> Result<Ordering, DifferentHistories> {
        if self.history != other.history {
            return Err(DifferentHistories);
        }
        Ok(self.version.cmp(&other.version))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    prop_compose! {
        fn history()(number in 1..=u128::MAX) -> HistoryNumber {
            HistoryNumber::from_random_bytes(number.to_be_bytes()).expect("the number isn't 0")
        }
    }

    prop_compose! {
        fn version()(number in 1..=i64::MAX.unsigned_abs()) -> Version {
            Version::new(number).expect("the number is in range")
        }
    }

    proptest! {
        #[test]
        fn a_position_keeps_its_parts(h in history(), v in version()) {
            let position = Position::new(h, v);
            prop_assert_eq!((position.history(), position.version()), (h, v));
        }

        #[test]
        fn one_history_is_in_order_of_version(h in history(), a in version(), b in version()) {
            let (first, second) = (Position::new(h, a), Position::new(h, b));
            prop_assert_eq!(first.compare(second), Ok(a.cmp(&b)));
            prop_assert_eq!(second.compare(first), Ok(b.cmp(&a)));
        }

        #[test]
        fn different_histories_are_never_compared(
            g in history(), h in history(), a in version(), b in version()
        ) {
            prop_assume!(g != h);
            prop_assert_eq!(Position::new(g, a).compare(Position::new(h, b)), Err(DifferentHistories));
            // The same version changes nothing.
            prop_assert_eq!(Position::new(g, a).compare(Position::new(h, a)), Err(DifferentHistories));
        }
    }
}

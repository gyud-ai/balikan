//! Numbers that count up from 1.

use std::fmt;
use std::num::NonZeroU64;
use thiserror::Error;

/// A number that can't be a place in a count.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Error)]
pub enum CounterError {
    /// Counting starts at 1.
    #[error("counting starts at 1, so 0 isn't a number in it")]
    Zero,
    /// SQLite and PostgreSQL couldn't store it.
    #[error("{value} is larger than a database can store")]
    TooLarge {
        /// The number that was given.
        value: u64,
    },
}

/// The highest number was reached, so there is no next one.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Error)]
#[error("every number has been used")]
pub struct UsedUp;

/// What every counter here has in common. It isn't public, so that each has a type of its own.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Counter(NonZeroU64);

impl Counter {
    const FIRST: Self = Self(NonZeroU64::MIN);
    /// The largest whole number that SQLite and PostgreSQL can store: 2^63 - 1.
    const MAX: u64 = i64::MAX.unsigned_abs();

    const fn new(value: u64) -> Result<Self, CounterError> {
        let Some(number) = NonZeroU64::new(value) else {
            return Err(CounterError::Zero);
        };
        if value > Self::MAX {
            return Err(CounterError::TooLarge { value });
        }
        Ok(Self(number))
    }

    const fn next(self) -> Result<Self, UsedUp> {
        if self.0.get() >= Self::MAX {
            return Err(UsedUp);
        }
        let Some(number) = self.0.checked_add(1) else {
            return Err(UsedUp);
        };
        Ok(Self(number))
    }
}

/// The place of a change in its stream: 1, 2, 3 and so on, without gaps.
///
/// It can't be used where a [`Version`] is needed:
///
/// ```compile_fail,E0308
/// use balikan_core::{ChangeNumber, Version};
///
/// fn pull_after(version: Version) {}
///
/// pull_after(ChangeNumber::FIRST);
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ChangeNumber(Counter);

impl ChangeNumber {
    /// The first change of a stream has number 1.
    pub const FIRST: Self = Self(Counter::FIRST);

    /// Checks a number that was saved or received.
    ///
    /// # Errors
    ///
    /// [`CounterError`] if it's 0, or more than 2^63 - 1.
    pub const fn new(value: u64) -> Result<Self, CounterError> {
        match Counter::new(value) {
            Ok(counter) => Ok(Self(counter)),
            Err(error) => Err(error),
        }
    }

    /// The number itself.
    #[must_use]
    pub const fn get(self) -> u64 {
        self.0.0.get()
    }

    /// The number of the change after this one.
    ///
    /// # Errors
    ///
    /// [`UsedUp`] after 2^63 - 1. It never starts again from the beginning.
    pub const fn next(self) -> Result<Self, UsedUp> {
        match self.0.next() {
            Ok(counter) => Ok(Self(counter)),
            Err(error) => Err(error),
        }
    }
}

impl fmt::Display for ChangeNumber {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.get().fmt(f)
    }
}

/// The place of an accepted change in one history of the server.
///
/// It means nothing without that history. Use a [`Position`](crate::Position) wherever versions
/// of different histories could meet.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Version(Counter);

impl Version {
    /// The first accepted change of a history has version 1.
    pub const FIRST: Self = Self(Counter::FIRST);

    /// Checks a version that was saved or received.
    ///
    /// # Errors
    ///
    /// [`CounterError`] if it's 0, or more than 2^63 - 1.
    pub const fn new(value: u64) -> Result<Self, CounterError> {
        match Counter::new(value) {
            Ok(counter) => Ok(Self(counter)),
            Err(error) => Err(error),
        }
    }

    /// The version as a number.
    #[must_use]
    pub const fn get(self) -> u64 {
        self.0.0.get()
    }

    /// The version after this one.
    ///
    /// # Errors
    ///
    /// [`UsedUp`] after 2^63 - 1. It never starts again from the beginning.
    pub const fn next(self) -> Result<Self, UsedUp> {
        match self.0.next() {
            Ok(counter) => Ok(Self(counter)),
            Err(error) => Err(error),
        }
    }
}

impl fmt::Display for Version {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.get().fmt(f)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    const MAX: u64 = 9_223_372_036_854_775_807;

    #[test]
    fn counting_starts_at_one() {
        assert_eq!(ChangeNumber::new(1), Ok(ChangeNumber::FIRST));
        assert_eq!(Version::new(1), Ok(Version::FIRST));
        assert_eq!(ChangeNumber::new(0), Err(CounterError::Zero));
        assert_eq!(Version::new(0), Err(CounterError::Zero));
    }

    #[test]
    fn the_last_number_has_no_next_one() {
        assert_eq!(
            ChangeNumber::new(MAX).map(ChangeNumber::next),
            Ok(Err(UsedUp))
        );
        assert_eq!(Version::new(MAX).map(Version::next), Ok(Err(UsedUp)));
        assert_eq!(
            Version::new(MAX - 1).map(Version::next),
            Ok(Ok(Version(Counter(
                NonZeroU64::MIN.saturating_add(MAX - 1)
            ))))
        );
    }

    proptest! {
        #[test]
        fn a_number_in_range_is_kept(value in 1..=MAX) {
            prop_assert_eq!(ChangeNumber::new(value).map(ChangeNumber::get), Ok(value));
            prop_assert_eq!(Version::new(value).map(Version::get), Ok(value));
        }

        #[test]
        fn a_number_that_is_too_large_is_refused(value in MAX + 1..=u64::MAX) {
            prop_assert_eq!(ChangeNumber::new(value), Err(CounterError::TooLarge { value }));
            prop_assert_eq!(Version::new(value), Err(CounterError::TooLarge { value }));
        }

        #[test]
        fn next_is_one_more(value in 1..MAX) {
            let after = |n: u64| Ok(Ok(n + 1));
            prop_assert_eq!(
                ChangeNumber::new(value).map(|n| n.next().map(ChangeNumber::get)),
                after(value)
            );
            prop_assert_eq!(Version::new(value).map(|v| v.next().map(Version::get)), after(value));
        }

        #[test]
        fn the_order_is_that_of_the_numbers(a in 1..=MAX, b in 1..=MAX) {
            let numbers = ChangeNumber::new(a).and_then(|x| Ok(x.cmp(&ChangeNumber::new(b)?)));
            prop_assert_eq!(numbers, Ok(a.cmp(&b)));
            let versions = Version::new(a).and_then(|x| Ok(x.cmp(&Version::new(b)?)));
            prop_assert_eq!(versions, Ok(a.cmp(&b)));
        }
    }
}

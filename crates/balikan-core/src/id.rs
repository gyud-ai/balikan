//! IDs made of 128 random bits.

use std::fmt;
use thiserror::Error;

/// The 16 bytes were all zero, which is what a buffer looks like when nobody filled it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Error)]
#[error("an ID can't be all zeros")]
pub struct AllZero;

/// What every ID here has in common. It isn't public, so that each ID has a type of its own.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct RandomBits([u8; 16]);

impl RandomBits {
    fn new(bytes: [u8; 16]) -> Result<Self, AllZero> {
        if bytes == [0; 16] {
            return Err(AllZero);
        }
        Ok(Self(bytes))
    }
}

impl fmt::Display for RandomBits {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.iter().try_for_each(|byte| write!(f, "{byte:02x}"))
    }
}

impl fmt::Debug for RandomBits {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

/// Names one stream: the numbered line of changes made by one copy of a device's database.
///
/// Two copies of a database must never share a stream, so a copy that was restored or cloned
/// needs a new one.
///
/// It can't be used where another ID is needed:
///
/// ```compile_fail,E0308
/// use balikan_core::{ChangeId, StreamId};
///
/// fn find(change: ChangeId) {}
///
/// if let Ok(stream) = StreamId::from_bytes([7; 16]) {
///     find(stream);
/// }
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct StreamId(RandomBits);

impl StreamId {
    /// Takes 16 bytes: new random ones for a new stream, or those of a stream that was saved.
    /// This can't tell whether they are random.
    ///
    /// # Errors
    ///
    /// [`AllZero`] if every byte is zero.
    pub fn from_bytes(bytes: [u8; 16]) -> Result<Self, AllZero> {
        RandomBits::new(bytes).map(Self)
    }

    /// The 16 bytes.
    #[must_use]
    pub const fn to_bytes(self) -> [u8; 16] {
        self.0.0
    }
}

impl fmt::Display for StreamId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

/// Names one change for good, also when it's sent again.
///
/// It can't be used where another ID is needed:
///
/// ```compile_fail,E0308
/// use balikan_core::{ChangeId, HistoryNumber};
///
/// fn open(history: HistoryNumber) {}
///
/// if let Ok(change) = ChangeId::from_bytes([7; 16]) {
///     open(change);
/// }
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ChangeId(RandomBits);

impl ChangeId {
    /// Takes 16 bytes: new random ones for a new change, or those of a change that was saved.
    /// This can't tell whether they are random.
    ///
    /// # Errors
    ///
    /// [`AllZero`] if every byte is zero.
    pub fn from_bytes(bytes: [u8; 16]) -> Result<Self, AllZero> {
        RandomBits::new(bytes).map(Self)
    }

    /// The 16 bytes.
    #[must_use]
    pub const fn to_bytes(self) -> [u8; 16] {
        self.0.0
    }
}

impl fmt::Display for ChangeId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

/// Names one history: an unbroken life of the server's data. Restoring the server starts a new
/// one.
///
/// It's random, so that two restores can't pick the same one. That also means that no history
/// number is higher or later than another, and they can't be compared that way:
///
/// ```compile_fail,E0369
/// use balikan_core::HistoryNumber;
///
/// fn newer(a: HistoryNumber, b: HistoryNumber) -> bool {
///     a > b
/// }
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct HistoryNumber(RandomBits);

impl HistoryNumber {
    /// Takes 16 bytes: new random ones for a new history, or those of a history that was saved.
    /// This can't tell whether they are random.
    ///
    /// # Errors
    ///
    /// [`AllZero`] if every byte is zero.
    pub fn from_bytes(bytes: [u8; 16]) -> Result<Self, AllZero> {
        RandomBits::new(bytes).map(Self)
    }

    /// The 16 bytes.
    #[must_use]
    pub const fn to_bytes(self) -> [u8; 16] {
        self.0.0
    }
}

impl fmt::Display for HistoryNumber {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    #[test]
    fn all_zeros_are_refused() {
        assert_eq!(StreamId::from_bytes([0; 16]), Err(AllZero));
        assert_eq!(ChangeId::from_bytes([0; 16]), Err(AllZero));
        assert_eq!(HistoryNumber::from_bytes([0; 16]), Err(AllZero));
    }

    #[test]
    fn one_bit_is_enough() {
        for bit in 0..128 {
            let bytes = (1_u128 << bit).to_be_bytes();
            assert!(StreamId::from_bytes(bytes).is_ok(), "bit {bit}");
        }
    }

    #[test]
    fn an_id_is_shown_as_hexadecimal() {
        let bytes = 0x0123_4567_89ab_cdef_0011_2233_4455_6677_u128.to_be_bytes();
        let shown = StreamId::from_bytes(bytes).map(|id| (id.to_string(), format!("{id:?}")));
        let hex = "0123456789abcdef0011223344556677";
        assert_eq!(shown, Ok((hex.to_owned(), format!("StreamId({hex})"))));
    }

    proptest! {
        #[test]
        fn an_id_keeps_its_bytes(number in 1..=u128::MAX) {
            let bytes = number.to_be_bytes();
            prop_assert_eq!(StreamId::from_bytes(bytes).map(StreamId::to_bytes), Ok(bytes));
            prop_assert_eq!(ChangeId::from_bytes(bytes).map(ChangeId::to_bytes), Ok(bytes));
            prop_assert_eq!(HistoryNumber::from_bytes(bytes).map(HistoryNumber::to_bytes), Ok(bytes));
        }

        #[test]
        fn ids_are_equal_only_if_their_bytes_are(a in 1..=u128::MAX, b in 1..=u128::MAX) {
            let same = StreamId::from_bytes(a.to_be_bytes()) == StreamId::from_bytes(b.to_be_bytes());
            prop_assert_eq!(same, a == b);
        }
    }
}

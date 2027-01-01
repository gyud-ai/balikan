//! IDs in the form of a UUIDv4: 122 random bits, and 6 that mark it as a UUIDv4.
//!
//! Developers know the format, and it contains no time. An ID that starts with the time, such as a
//! UUIDv7, would favor the device whose clock is ahead wherever the higher ID wins a tie.

use std::fmt;
use thiserror::Error;
use uuid::{Builder, Uuid, Variant};

/// The 16 bytes were all zero, which is what a buffer looks like when nobody filled it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Error)]
#[error("a new ID can't be made from zeros only")]
pub struct AllZero;

/// The 16 bytes aren't a UUIDv4, so they were never one of these IDs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Error)]
#[error("an ID has to be a UUIDv4")]
pub struct NotUuidV4;

/// What every ID here has in common. It isn't public, so that each ID has a type of its own.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct UuidV4(Uuid);

impl UuidV4 {
    fn from_random_bytes(bytes: [u8; 16]) -> Result<Self, AllZero> {
        // The builder would turn even these into a valid UUIDv4.
        if bytes == [0; 16] {
            return Err(AllZero);
        }
        Ok(Self(Builder::from_random_bytes(bytes).into_uuid()))
    }

    fn from_existing_bytes(bytes: [u8; 16]) -> Result<Self, NotUuidV4> {
        let uuid = Uuid::from_bytes(bytes);
        if uuid.get_variant() != Variant::RFC4122 || uuid.get_version_num() != 4 {
            return Err(NotUuidV4);
        }
        Ok(Self(uuid))
    }
}

impl fmt::Display for UuidV4 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0.as_hyphenated(), f)
    }
}

impl fmt::Debug for UuidV4 {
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
/// if let Ok(stream) = StreamId::from_random_bytes([7; 16]) {
///     find(stream);
/// }
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct StreamId(UuidV4);

impl StreamId {
    /// Names a new stream, from 16 random bytes. 6 of the 128 bits are replaced, to mark the ID as
    /// a UUIDv4. This can't tell whether the bytes are random.
    ///
    /// # Errors
    ///
    /// [`AllZero`] if every byte is zero.
    pub fn from_random_bytes(bytes: [u8; 16]) -> Result<Self, AllZero> {
        UuidV4::from_random_bytes(bytes).map(Self)
    }

    /// Checks the 16 bytes of an ID that was saved or received.
    ///
    /// # Errors
    ///
    /// [`NotUuidV4`] if they are anything else than a UUIDv4.
    pub fn from_existing_bytes(bytes: [u8; 16]) -> Result<Self, NotUuidV4> {
        UuidV4::from_existing_bytes(bytes).map(Self)
    }

    /// The 16 bytes.
    #[must_use]
    pub const fn to_bytes(self) -> [u8; 16] {
        self.0.0.into_bytes()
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
/// if let Ok(change) = ChangeId::from_random_bytes([7; 16]) {
///     open(change);
/// }
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ChangeId(UuidV4);

impl ChangeId {
    /// Names a new change, from 16 random bytes. 6 of the 128 bits are replaced, to mark the ID as
    /// a UUIDv4. This can't tell whether the bytes are random.
    ///
    /// # Errors
    ///
    /// [`AllZero`] if every byte is zero.
    pub fn from_random_bytes(bytes: [u8; 16]) -> Result<Self, AllZero> {
        UuidV4::from_random_bytes(bytes).map(Self)
    }

    /// Checks the 16 bytes of an ID that was saved or received.
    ///
    /// # Errors
    ///
    /// [`NotUuidV4`] if they are anything else than a UUIDv4.
    pub fn from_existing_bytes(bytes: [u8; 16]) -> Result<Self, NotUuidV4> {
        UuidV4::from_existing_bytes(bytes).map(Self)
    }

    /// The 16 bytes.
    #[must_use]
    pub const fn to_bytes(self) -> [u8; 16] {
        self.0.0.into_bytes()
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
/// It's random, so that two restores don't pick the same one. That also means that no history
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
pub struct HistoryNumber(UuidV4);

impl HistoryNumber {
    /// Names a new history, from 16 random bytes. 6 of the 128 bits are replaced, to mark the ID as
    /// a UUIDv4. This can't tell whether the bytes are random.
    ///
    /// # Errors
    ///
    /// [`AllZero`] if every byte is zero.
    pub fn from_random_bytes(bytes: [u8; 16]) -> Result<Self, AllZero> {
        UuidV4::from_random_bytes(bytes).map(Self)
    }

    /// Checks the 16 bytes of an ID that was saved or received.
    ///
    /// # Errors
    ///
    /// [`NotUuidV4`] if they are anything else than a UUIDv4.
    pub fn from_existing_bytes(bytes: [u8; 16]) -> Result<Self, NotUuidV4> {
        UuidV4::from_existing_bytes(bytes).map(Self)
    }

    /// The 16 bytes.
    #[must_use]
    pub const fn to_bytes(self) -> [u8; 16] {
        self.0.0.into_bytes()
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

    /// Where a UUID keeps its version (4 bits) and its variant (2 bits), counted from the end.
    const VERSION: u32 = 76;
    const VARIANT: u32 = 62;

    /// The number with these two marks, and all its other bits as they were.
    fn marked(number: u128, version: u128, variant: u128) -> [u8; 16] {
        let others = number & !(0b1111 << VERSION) & !(0b11 << VARIANT);
        (others | version << VERSION | variant << VARIANT).to_be_bytes()
    }

    #[test]
    fn all_zeros_are_refused() {
        assert_eq!(StreamId::from_random_bytes([0; 16]), Err(AllZero));
        assert_eq!(ChangeId::from_random_bytes([0; 16]), Err(AllZero));
        assert_eq!(HistoryNumber::from_random_bytes([0; 16]), Err(AllZero));
        assert_eq!(StreamId::from_existing_bytes([0; 16]), Err(NotUuidV4));
        assert_eq!(ChangeId::from_existing_bytes([0; 16]), Err(NotUuidV4));
        assert_eq!(HistoryNumber::from_existing_bytes([0; 16]), Err(NotUuidV4));
    }

    #[test]
    fn all_ones_are_refused_as_an_existing_id() {
        assert_eq!(StreamId::from_existing_bytes([0xff; 16]), Err(NotUuidV4));
    }

    #[test]
    fn one_bit_is_enough_for_a_new_id() {
        for bit in 0..128 {
            let bytes = (1_u128 << bit).to_be_bytes();
            assert!(StreamId::from_random_bytes(bytes).is_ok(), "bit {bit}");
        }
    }

    #[test]
    fn an_id_is_shown_like_any_uuid() {
        let bytes = 0x0123_4567_89ab_4def_8011_2233_4455_6677_u128.to_be_bytes();
        let text = "01234567-89ab-4def-8011-223344556677";
        let stream = StreamId::from_existing_bytes(bytes);
        let change = ChangeId::from_existing_bytes(bytes);
        let history = HistoryNumber::from_existing_bytes(bytes);
        assert_eq!(stream.map(|id| id.to_string()), Ok(text.to_owned()));
        assert_eq!(change.map(|id| id.to_string()), Ok(text.to_owned()));
        assert_eq!(history.map(|id| id.to_string()), Ok(text.to_owned()));
        let debug = stream.map(|id| format!("{id:?}"));
        assert_eq!(debug, Ok(format!("StreamId({text})")));
    }

    proptest! {
        #[test]
        fn a_new_id_changes_only_the_marks(number in 1..=u128::MAX) {
            let (bytes, id) = (number.to_be_bytes(), marked(number, 4, 0b10));
            prop_assert_eq!(StreamId::from_random_bytes(bytes).map(StreamId::to_bytes), Ok(id));
            prop_assert_eq!(ChangeId::from_random_bytes(bytes).map(ChangeId::to_bytes), Ok(id));
            prop_assert_eq!(
                HistoryNumber::from_random_bytes(bytes).map(HistoryNumber::to_bytes),
                Ok(id)
            );
        }

        #[test]
        fn a_new_id_is_accepted_later(number in 1..=u128::MAX) {
            let Ok(new) = StreamId::from_random_bytes(number.to_be_bytes()) else {
                return Err(TestCaseError::fail("a new ID was refused"));
            };
            prop_assert_eq!(StreamId::from_existing_bytes(new.to_bytes()), Ok(new));
        }

        #[test]
        fn an_existing_id_keeps_its_bytes(number: u128) {
            let id = marked(number, 4, 0b10);
            prop_assert_eq!(StreamId::from_existing_bytes(id).map(StreamId::to_bytes), Ok(id));
            prop_assert_eq!(ChangeId::from_existing_bytes(id).map(ChangeId::to_bytes), Ok(id));
            prop_assert_eq!(
                HistoryNumber::from_existing_bytes(id).map(HistoryNumber::to_bytes),
                Ok(id)
            );
        }

        #[test]
        fn every_other_version_and_variant_is_refused(number: u128) {
            for version in 0..16 {
                for variant in 0..4 {
                    if (version, variant) == (4, 0b10) {
                        continue;
                    }
                    let bytes = marked(number, version, variant);
                    prop_assert_eq!(StreamId::from_existing_bytes(bytes), Err(NotUuidV4));
                    prop_assert_eq!(ChangeId::from_existing_bytes(bytes), Err(NotUuidV4));
                    prop_assert_eq!(HistoryNumber::from_existing_bytes(bytes), Err(NotUuidV4));
                }
            }
        }

        #[test]
        fn ids_are_equal_only_if_their_bytes_are(number: u128, bit in 0..128_u32) {
            let id = marked(number, 4, 0b10);
            let other = marked(number ^ 1 << bit, 4, 0b10);
            let same = StreamId::from_existing_bytes(id) == StreamId::from_existing_bytes(other);
            prop_assert_eq!(same, id == other);
        }
    }
}

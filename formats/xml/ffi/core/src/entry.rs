//! The checked entry point (decision 0022): the verified parser's `parse` requires an input of at
//! most `MAX_INPUT` bytes, budget fields of at most `MAX_BUDGET` and a 64-bit platform. Verus
//! checks callers inside the proofs; nothing checks them at run time, so every caller outside the
//! proofs goes through [`parse_checked`], which refuses what `parse` does not take with an error of
//! its own, never a parse outcome.

use pruvo_parser::sizes::MAX_INPUT;
use pruvo_spec::expansion::Budget;
use pruvo_spec::interp::outcome::OutcomeX;
use std::fmt;

/// The largest input, in bytes, the verified parser takes (decision 0022: 2^24).
pub const MAX_INPUT_LEN: usize = MAX_INPUT;

/// The largest value of each budget field the verified parser takes (decision 0022: 2^24).
pub const MAX_BUDGET: u64 = MAX_INPUT as u64;

/// A budget field, in the order `Budget` declares them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BudgetField {
    MaxDepth,
    MaxCount,
    MaxSize,
}

impl BudgetField {
    /// The field's name in `Budget`.
    pub fn name(self) -> &'static str {
        match self {
            BudgetField::MaxDepth => "max_depth",
            BudgetField::MaxCount => "max_count",
            BudgetField::MaxSize => "max_size",
        }
    }
}

/// Why the shim refused to call the parser. None of these is a verdict on the document.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SizeError {
    /// The input is longer than [`MAX_INPUT_LEN`] bytes.
    InputTooLong { len: usize },
    /// A budget field is larger than [`MAX_BUDGET`].
    BudgetTooLarge { field: BudgetField, value: u64 },
    /// The platform's `usize` is not 64 bits wide, which `parse` requires.
    UnsupportedPlatform,
}

impl fmt::Display for SizeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            SizeError::InputTooLong { len } => {
                write!(
                    f,
                    "input of {len} bytes is longer than the {MAX_INPUT_LEN} bytes the verified parser takes"
                )
            }
            SizeError::BudgetTooLarge { field, value } => write!(
                f,
                "budget field {} = {value} is larger than the {MAX_BUDGET} the verified parser takes",
                field.name()
            ),
            SizeError::UnsupportedPlatform => {
                write!(f, "the verified parser needs a 64-bit platform")
            }
        }
    }
}

impl std::error::Error for SizeError {}

/// Whether `parse`'s precondition holds for an input of `len` bytes and the budget `b`: the
/// first check that fails, in the order input, `max_depth`, `max_count`, `max_size`, platform.
pub fn check_sizes(len: usize, b: Budget) -> Result<(), SizeError> {
    if len > MAX_INPUT_LEN {
        return Err(SizeError::InputTooLong { len });
    }
    for (field, value) in [
        (BudgetField::MaxDepth, b.max_depth),
        (BudgetField::MaxCount, b.max_count),
        (BudgetField::MaxSize, b.max_size),
    ] {
        if value > MAX_BUDGET {
            return Err(SizeError::BudgetTooLarge { field, value });
        }
    }
    if usize::BITS != 64 {
        return Err(SizeError::UnsupportedPlatform);
    }
    Ok(())
}

/// **The verified parser, behind its size checks**: the spec's outcome of the bytes `x` under the
/// budget `b` (T5 to T7 and T4b, `pruvo_parser::theorems::parse_contract`) when `x` and `b` are
/// within decision 0022's limits on a 64-bit platform, and [`SizeError`] otherwise.
pub fn parse_checked(x: &[u8], b: Budget) -> Result<OutcomeX, SizeError> {
    check_sizes(x.len(), b)?;
    parse_within(x, b)
}

#[cfg(target_pointer_width = "64")]
fn parse_within(x: &[u8], b: Budget) -> Result<OutcomeX, SizeError> {
    let (r, _) = pruvo_parser::parse::parse(x, b);
    Ok(r)
}

#[cfg(not(target_pointer_width = "64"))]
fn parse_within(_x: &[u8], _b: Budget) -> Result<OutcomeX, SizeError> {
    Err(SizeError::UnsupportedPlatform)
}

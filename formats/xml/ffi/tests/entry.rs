//! The checked entry point refuses exactly what decision 0022 puts outside `parse`, and otherwise
//! gives `parse`'s outcome.

use pruvo_xml_ffi::entry::{
    BudgetField, MAX_BUDGET, MAX_INPUT_LEN, SizeError, check_sizes, parse_checked,
};
use pruvo_xml_spec::expansion::{Budget, DEFAULT_BUDGET};
use pruvo_xml_spec::interp::outcome::OutcomeX;

fn kind(r: &OutcomeX) -> String {
    match r {
        OutcomeX::Accepted(_) => "accept".into(),
        OutcomeX::NotWellFormed(rule) => format!("reject {}", rule.id()),
        OutcomeX::Unsupported(rule) => format!("unsupported {}", rule.id()),
        OutcomeX::ResourceLimit(_) => "limit".into(),
    }
}

#[test]
fn limits_are_decision_0022s() {
    assert_eq!(MAX_INPUT_LEN, 1 << 24);
    assert_eq!(MAX_BUDGET, 1 << 24);
}

/// What `check_sizes` gives an input and budget within the limits: `Ok` on a 64-bit platform,
/// where `parse` runs, and `UnsupportedPlatform` elsewhere.
fn within() -> Result<(), SizeError> {
    if usize::BITS == 64 {
        Ok(())
    } else {
        Err(SizeError::UnsupportedPlatform)
    }
}

#[test]
fn boundaries() {
    let max = Budget {
        max_depth: MAX_BUDGET,
        max_count: MAX_BUDGET,
        max_size: MAX_BUDGET,
    };
    assert_eq!(check_sizes(MAX_INPUT_LEN, max), within());
    assert_eq!(check_sizes(0, DEFAULT_BUDGET), within());
    assert_eq!(
        check_sizes(MAX_INPUT_LEN + 1, DEFAULT_BUDGET),
        Err(SizeError::InputTooLong {
            len: MAX_INPUT_LEN + 1
        })
    );
    for (field, b) in [
        (
            BudgetField::MaxDepth,
            Budget {
                max_depth: MAX_BUDGET + 1,
                ..max
            },
        ),
        (
            BudgetField::MaxCount,
            Budget {
                max_count: MAX_BUDGET + 1,
                ..max
            },
        ),
        (
            BudgetField::MaxSize,
            Budget {
                max_size: MAX_BUDGET + 1,
                ..max
            },
        ),
    ] {
        assert_eq!(
            check_sizes(0, b),
            Err(SizeError::BudgetTooLarge {
                field,
                value: MAX_BUDGET + 1
            })
        );
    }
    assert_eq!(
        check_sizes(
            0,
            Budget {
                max_depth: u64::MAX,
                max_count: u64::MAX,
                max_size: u64::MAX
            }
        ),
        Err(SizeError::BudgetTooLarge {
            field: BudgetField::MaxDepth,
            value: u64::MAX
        })
    );
}

#[test]
fn budget_fields_are_checked_in_order() {
    let over = MAX_BUDGET + 1;
    let b = Budget {
        max_depth: MAX_BUDGET,
        max_count: over,
        max_size: over,
    };
    assert_eq!(
        check_sizes(0, b),
        Err(SizeError::BudgetTooLarge {
            field: BudgetField::MaxCount,
            value: over
        })
    );
}

#[test]
fn the_input_is_checked_before_the_budget() {
    let b = Budget {
        max_size: MAX_BUDGET + 1,
        ..DEFAULT_BUDGET
    };
    assert_eq!(
        check_sizes(MAX_INPUT_LEN + 1, b),
        Err(SizeError::InputTooLong {
            len: MAX_INPUT_LEN + 1
        })
    );
}

#[cfg(target_pointer_width = "64")]
#[test]
fn within_limits_it_is_parse() {
    for (x, want) in [
        (&b"<a/>"[..], "accept"),
        (&b"<a>"[..], "reject P-1-DOCUMENT"),
        (&b"<a>\xFF</a>"[..], "reject ENC-ILLEGAL-BYTE-SEQUENCE"),
    ] {
        let got = parse_checked(x, DEFAULT_BUDGET).expect("within limits");
        assert_eq!(kind(&got), want);
        let (direct, _) = pruvo_xml::parse::parse(x, DEFAULT_BUDGET);
        assert_eq!(kind(&got), kind(&direct));
    }
}

#[test]
fn oversized_inputs_and_budgets_are_refused_not_parsed() {
    let long = vec![b' '; MAX_INPUT_LEN + 1];
    assert_eq!(
        parse_checked(&long, DEFAULT_BUDGET).err(),
        Some(SizeError::InputTooLong {
            len: MAX_INPUT_LEN + 1
        })
    );
    let b = Budget {
        max_count: MAX_BUDGET + 1,
        ..DEFAULT_BUDGET
    };
    assert_eq!(
        parse_checked(b"<a/>", b).err(),
        Some(SizeError::BudgetTooLarge {
            field: BudgetField::MaxCount,
            value: MAX_BUDGET + 1
        })
    );
}

#[test]
fn errors_say_what_was_refused() {
    let e = SizeError::BudgetTooLarge {
        field: BudgetField::MaxSize,
        value: 7,
    };
    assert!(e.to_string().contains("max_size = 7"));
    assert!(
        SizeError::InputTooLong { len: 9 }
            .to_string()
            .contains("9 bytes")
    );
}

#[cfg(not(target_pointer_width = "64"))]
#[test]
fn other_platforms_are_refused() {
    assert_eq!(
        parse_checked(b"<a/>", DEFAULT_BUDGET).err(),
        Some(SizeError::UnsupportedPlatform)
    );
}

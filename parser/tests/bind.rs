//! Bind's reading of the internal subset (`bind::bind_read`) agrees with the spec's checker
//! (`interp::params::dtd_read_x`) on hand-picked subsets: the outcome, the rule a failure names,
//! and the cutoff flag.

use pruvo_parser::bind::{RdX, bind_read};
use pruvo_spec::interp::params::{ReadX, dtd_read_x};

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

fn show_ours(r: &RdX, cut: bool) -> String {
    match r {
        RdX::Ok => format!("ok cut={cut}"),
        RdX::Fail(rule) => format!("fail {}", rule.id()),
        RdX::Fuel => "fuel".to_string(),
    }
}

fn show_spec(r: &ReadX) -> String {
    match r {
        ReadX::Ok(_, cut) => format!("ok cut={cut}"),
        ReadX::Fail(rule) => format!("fail {}", rule.id()),
        ReadX::Fuel => "fuel".to_string(),
    }
}

#[test]
fn agrees_with_spec() {
    let cases = [
        "",
        " ",
        "<!ENTITY a 'x'>",
        "<!ENTITY % p '<!ENTITY a \"x\">'> %p;",
        "%p;",
        "%p; <!ENTITY a 'x'> <!ATTLIST e a CDATA #IMPLIED>",
        "<!ENTITY % p '%p;'> %p;",
        "<!ENTITY % p '&#37;q;'> <!ENTITY % q '&#37;p;'> %p;",
        "<!ENTITY % p '<!ENTITY a %q;>'> %p;",
        "<!ENTITY % p SYSTEM 'u'> %p; <!ENTITY a 'x'>",
        "<!ENTITY % p '<!ENTITY &#37; q \"<!ENTITY b &#39;y&#39;>\">'> %p; %q;",
        "<!ENTITY % p 'a'> <!ENTITY % p '<!ENTITY a \"x\">'> %p;",
        "<!ENTITY % p '<!ENTITY &#37; r \"x\">'> %p; %r;",
        "<!ENTITY % e ''> %e; %e; %e;",
        "<!ENTITY % p '&#37;q;'> %p; <!ENTITY % q '<!ENTITY a \"x\">'> %p;",
    ];
    for s in cases {
        let x = u(s);
        for sa in [false, true] {
            let (ours, _, cut, _) = bind_read(&x, sa);
            let spec = dtd_read_x(sa, &x);
            assert_eq!(
                show_ours(&ours, cut),
                show_spec(&spec),
                "subset {s:?}, standalone {sa}"
            );
        }
    }
}

/// Deep nesting of parameter entities runs on Bind's explicit stack, not the native one: a chain
/// of references many thousands deep reads, on a thread with a small stack.
#[test]
fn deep_nesting_uses_no_native_stack() {
    let n = 20_000;
    let mut s = String::from("<!ENTITY % e0 '<!ENTITY a \"x\">'>");
    for i in 1..=n {
        s.push_str(&format!(" <!ENTITY % e{i} '&#37;e{};'>", i - 1));
    }
    s.push_str(&format!(" %e{n};"));
    let x = u(&s);
    let r = std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(move || {
            let (ours, _, cut, _) = bind_read(&x, false);
            show_ours(&ours, cut)
        })
        .unwrap()
        .join()
        .unwrap();
    assert_eq!(r, "ok cut=false");
}

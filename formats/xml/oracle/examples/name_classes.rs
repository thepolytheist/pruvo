//! Prints, for every BMP code point except surrogates, whether the verified checker accepts
//! it as a one-character Name and as the middle character of `a?b`.
//! Output lines: `<hex code point> <as start 0|1> <in the middle 0|1>`.
//! Used by `formats/xml/oracle/spike/name_diff.py`.

use pruvo_xml_spec::interp::names::is_name;

fn main() {
    for c in (0u32..0x10000).filter(|c| !(0xD800..0xE000).contains(c)) {
        let start = is_name(&[c]);
        let middle = is_name(&[u32::from('a'), c, u32::from('b')]);
        println!("{c:x} {} {}", u8::from(start), u8::from(middle));
    }
}

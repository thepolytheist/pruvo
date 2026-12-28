//! For every body over the alphabet `-`, `a`, `>`, `]` up to length 7, prints whether the
//! verified checkers accept `<!--body-->` as a [15] Comment and `<![CDATA[body]]>` as an
//! [18] CDSect. Output lines: `<body> <comment 0|1> <cdsect 0|1>`.
//! Used by `formats/xml/oracle/spike/syntax_diff.py`.

use pruvo_xml_spec::interp::cdata::is_cd_sect;
use pruvo_xml_spec::interp::comment::is_comment;

const ALPHABET: [char; 4] = ['-', 'a', '>', ']'];
const MAX_LEN: u32 = 7;

fn wrap(open: &str, body: &str, close: &str) -> Vec<u32> {
    format!("{open}{body}{close}")
        .chars()
        .map(u32::from)
        .collect()
}

fn main() {
    for len in 0..=MAX_LEN {
        for n in 0..4usize.pow(len) {
            let body: String = (0..len)
                .map(|i| ALPHABET[(n / 4usize.pow(i)) % 4])
                .collect();
            let comment = is_comment(&wrap("<!--", &body, "-->"));
            let cdsect = is_cd_sect(&wrap("<![CDATA[", &body, "]]>"));
            // `.` stands for the empty body so every line has three fields.
            let shown = if body.is_empty() {
                ".".to_string()
            } else {
                body
            };
            println!("{shown} {} {}", u8::from(comment), u8::from(cdsect));
        }
    }
}

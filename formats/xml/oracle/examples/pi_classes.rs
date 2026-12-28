//! For every body over `x`, `M`, `l`, `a`, `?`, `>`, space and tab up to length 5, prints
//! whether the verified checker accepts `<?body?>` as a [16] PI. Output lines:
//! `<index> <pi 0|1>`, where the body is the index written in base 8 over that alphabet
//! (least significant digit first). Used by `formats/xml/oracle/spike/pi_diff.py`.

use pruvo_xml_spec::interp::pi::is_pi;

pub const ALPHABET: [char; 8] = ['x', 'M', 'l', 'a', '?', '>', ' ', '\t'];
const MAX_LEN: u32 = 5;

fn main() {
    let mut index = 0usize;
    for len in 0..=MAX_LEN {
        for n in 0..8usize.pow(len) {
            let body: String = (0..len)
                .map(|i| ALPHABET[(n / 8usize.pow(i)) % 8])
                .collect();
            let doc: Vec<u32> = format!("<?{body}?>").chars().map(u32::from).collect();
            println!("{index} {}", u8::from(is_pi(&doc)));
            index += 1;
        }
    }
}

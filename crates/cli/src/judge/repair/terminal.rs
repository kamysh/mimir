//! Own the alternate screen only for the duration of the conversation.
use std::io::{self, Write};
use unicode_width::UnicodeWidthChar;

pub struct Terminal(libc::termios);

impl Terminal {
    pub fn enter() -> io::Result<Self> {
        // SAFETY: tcgetattr initializes the storage on success. Both calls
        // borrow live termios values and operate only on our terminal.
        let terminal = unsafe {
            let mut old = std::mem::MaybeUninit::uninit();
            if libc::tcgetattr(0, old.as_mut_ptr()) != 0 {
                return Err(io::Error::last_os_error());
            }
            let old = old.assume_init();
            let mut raw = old;
            raw.c_lflag &= !(libc::ICANON | libc::ECHO | libc::IEXTEN | libc::ISIG);
            raw.c_iflag &= !(libc::IXON | libc::ICRNL);
            raw.c_cc[libc::VMIN] = 0;
            raw.c_cc[libc::VTIME] = 0;
            if libc::tcsetattr(0, libc::TCSANOW, &raw) != 0 {
                return Err(io::Error::last_os_error());
            }
            Self(old)
        };
        write!(io::stdout(), "\x1b[?1049h\x1b[?2004h\x1b[?25l")?;
        Ok(terminal)
    }

    pub fn size(&self) -> (usize, usize) {
        // SAFETY: TIOCGWINSZ writes one winsize to the supplied pointer.
        unsafe {
            let mut size: libc::winsize = std::mem::zeroed();
            if libc::ioctl(1, libc::TIOCGWINSZ, &mut size) == 0
                && size.ws_row > 0
                && size.ws_col > 0
            {
                (size.ws_col as usize, size.ws_row as usize)
            } else {
                (80, 24)
            }
        }
    }

    pub fn read(&self, bytes: &mut Vec<u8>) -> io::Result<()> {
        let mut buf = [0u8; 4096];
        // SAFETY: buf is writable for its entire length. VMIN and VTIME
        // are zero, so polling input never blocks a watcher response.
        let n = unsafe { libc::read(0, buf.as_mut_ptr().cast(), buf.len()) };
        if n < 0 {
            return Err(io::Error::last_os_error());
        }
        bytes.extend_from_slice(&buf[..n as usize]);
        Ok(())
    }
}
impl Drop for Terminal {
    fn drop(&mut self) {
        // SAFETY: restore the exact attributes obtained on entry.
        unsafe {
            libc::tcsetattr(0, libc::TCSANOW, &self.0);
        }
        let mut out = io::stdout().lock();
        let _ = write!(out, "\x1b[0m\x1b[?2004l\x1b[?25h\x1b[?1049l");
        let _ = out.flush();
    }
}

pub fn clean(s: &str) -> String {
    s.chars()
        .map(|ch| match ch {
            '\n' => '\n',
            '\t' => ' ',
            '\u{202a}'..='\u{202e}' | '\u{2066}'..='\u{2069}' => '�',
            ch if ch.is_control() => '�',
            _ => ch,
        })
        .collect()
}

pub fn cells(c: char) -> usize {
    c.width().unwrap_or(0)
}

pub fn wrap(text: &str, width: usize) -> Vec<String> {
    let mut result = vec![];
    for line in clean(text).split('\n') {
        let mut row = String::new();
        let mut used = 0;
        for word in line.split_inclusive(' ') {
            let len = word.chars().map(cells).sum::<usize>();
            if used > 0 && used + len > width {
                result.push(std::mem::take(&mut row));
                used = 0;
            }
            for ch in word.chars() {
                if used + cells(ch) > width {
                    result.push(std::mem::take(&mut row));
                    used = 0;
                }
                row.push(ch);
                used += cells(ch);
            }
        }
        result.push(row);
    }
    result
}

#[derive(Debug, PartialEq)]
pub enum Key {
    Text(String),
    Enter,
    Back,
    Quit,
    Tab,
    Scroll(i32),
    Decide,
    Save,
    Answer,
    Left,
    Right,
    Delete,
    Home,
    End,
    Clear,
    Ignore,
}

pub fn key(buf: &mut Vec<u8>, idle: bool) -> Option<Key> {
    use Key::*;
    let first = *buf.first()?;
    if buf.starts_with(b"\x1b[200~") {
        let end = buf.windows(6).position(|w| w == b"\x1b[201~")?;
        let string = clean(&String::from_utf8_lossy(&buf[6..end])).replace('\n', " ");
        buf.drain(..end + 6);
        return Some(Text(string));
    }
    if first == 27 {
        if buf.len() == 1 && !idle {
            return None;
        }
        if matches!(buf.get(1), Some(b'[' | b'O')) {
            let end = buf
                .iter()
                .enumerate()
                .skip(2)
                .find(|(_, c)| (0x40..=0x7e).contains(*c))?
                .0;
            let k = match &buf[2..=end] {
                b"A" => Scroll(-1),
                b"B" => Scroll(1),
                b"5~" => Scroll(-10),
                b"6~" => Scroll(10),
                b"C" => Right,
                b"D" => Left,
                b"H" => Home,
                b"F" => End,
                b"Q" | b"12~" => Decide,
                _ => Ignore,
            };
            buf.drain(..=end);
            return Some(k);
        }
    }
    let mut n = 1;
    let k = match first {
        3 | 17 => Quit,
        27 => Back,
        13 | 10 => Enter,
        9 => Tab,
        19 => Save,
        2 => Answer,
        4 => Decide,
        21 => Clear,
        1 => Home,
        5 => End,
        8 | 127 => Delete,
        0..32 => Ignore,
        _ => {
            let ch = match std::str::from_utf8(buf) {
                Ok(s) => s.chars().next()?,
                Err(err) if err.valid_up_to() > 0 => std::str::from_utf8(&buf[..err.valid_up_to()])
                    .ok()?
                    .chars()
                    .next()?,
                Err(err) if err.error_len().is_none() => return None,
                Err(_) => {
                    buf.remove(0);
                    return Some(Ignore);
                }
            };
            n = ch.len_utf8();
            Text(ch.to_string())
        }
    };
    buf.drain(..n);
    Some(k)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn pasted_commands_are_text() {
        let mut buf = b"\x1b[200~save\n\x13\x1bOQ".to_vec();
        assert_eq!(key(&mut buf, true), None);
        buf.extend_from_slice(b"\x1b[201~");
        assert_eq!(key(&mut buf, false), Some(Key::Text("save ��OQ".into())));
        assert!(buf.is_empty());
    }

    #[test]
    fn split_utf8_and_function_keys() {
        let mut buf = vec![0xc3];
        assert_eq!(key(&mut buf, false), None);
        buf.extend_from_slice(b"\xa9\x1bO");
        assert_eq!(key(&mut buf, false), Some(Key::Text("é".into())));
        assert_eq!(key(&mut buf, false), None);
        buf.push(b'Q');
        assert_eq!(key(&mut buf, false), Some(Key::Decide));
    }

    #[test]
    fn evidence_cannot_move_cursor() {
        let lines = wrap("ABC\x1b[2J界界\nabc", 4);
        assert!(lines
            .iter()
            .all(|s| !s.contains('\x1b') && s.chars().map(cells).sum::<usize>() <= 4));
        assert_eq!(lines.concat(), "ABC�[2J界界abc");
    }
}

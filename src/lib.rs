use std::collections::{BTreeMap, HashMap, HashSet};
use std::io::{self, BufRead, Cursor, Read, Result as IoResult, Write};

use std::ops::Range;
use std::path::PathBuf;
use std::str;

const DISTANT_FUTURE: u64 = 4_102_444_800;
const MAX_COMMAND_LENGTH: usize = 1024; // 1KB limit

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct HistoryEntry {
    pub timestamp: Option<u64>,
    pub added_when: Option<u64>,
    pub duration: Option<u64>,
    pub command: String,
    pub paths: Option<Vec<String>>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ShellFormat {
    Sh,
    ZshExtended,
    Fish,
}

impl ShellFormat {
    #[must_use]
    pub const fn as_str(&self) -> &'static str {
        match self {
            Self::Sh => "sh",
            Self::ZshExtended => "zsh-extended",
            Self::Fish => "fish",
        }
    }
}

#[derive(Debug, Default, Clone)]
pub struct Context {
    pub filename: Option<PathBuf>,
    pub fix: bool,
}

#[derive(Debug)]
pub struct HistoryEntries {
    pub entries: Vec<HistoryEntry>,
    pub original_formats: HashSet<ShellFormat>,
}

impl HistoryEntries {
    /// Returns the primary format if there's exactly one format, otherwise None.
    ///
    /// This is useful for determining if all input files used the same shell format.
    #[must_use]
    pub fn primary_format(&self) -> Option<ShellFormat> {
        if self.original_formats.is_empty() {
            return Some(ShellFormat::Sh);
        }
        if self.original_formats.len() == 1 {
            self.original_formats.iter().copied().next()
        } else {
            None
        }
    }
}

/// A history file containing a reader and optional path information.
///
/// The reader must implement both `BufRead` for line-by-line reading and
/// `Seek` for repositioning within the file.
#[derive(Debug)]
pub struct HistoryFile<R>
where
    R: BufRead,
{
    /// The reader for accessing the history file contents.
    pub reader: R,
    /// Optional path to the history file (used for error reporting and debugging).
    pub path: Option<PathBuf>,
}

impl<'a> From<&'a str> for HistoryFile<Cursor<&'a str>> {
    fn from(content: &'a str) -> Self {
        Self {
            reader: Cursor::new(content),
            path: None,
        }
    }
}

impl<'a, const N: usize> From<&'a [u8; N]> for HistoryFile<Cursor<&'a [u8]>> {
    fn from(content: &'a [u8; N]) -> Self {
        Self {
            reader: Cursor::new(content.as_slice()),
            path: None,
        }
    }
}

fn detect_format<R>(reader: &mut R) -> IoResult<(Option<ShellFormat>, Vec<u8>)>
where
    R: BufRead,
{
    let mut prefix = Vec::new();
    let mut saw_comment = false;
    loop {
        let line_start = prefix.len();
        if reader.read_until(b'\n', &mut prefix)? == 0 {
            let format = saw_comment.then_some(ShellFormat::Sh);
            return Ok((format, prefix));
        }
        let line = prefix[line_start..]
            .strip_suffix(b"\n")
            .unwrap_or(&prefix[line_start..]);
        let line = line.strip_suffix(b"\r").unwrap_or(line);
        if line.starts_with(b"#") {
            saw_comment = true;
            continue;
        }
        // A line starting with NUL is a zero-filled hole left by an
        // interrupted write, not a record of any history format.
        if line.iter().all(u8::is_ascii_whitespace) || line.first() == Some(&0) {
            continue;
        }
        if line.starts_with(b"- cmd:") {
            return Ok((Some(ShellFormat::Fish), prefix));
        }
        if let Some(header) = line.strip_prefix(b": ") {
            if header
                .first()
                .is_some_and(|byte| byte.is_ascii_digit() || matches!(byte, b'-' | b':'))
            {
                return Ok((Some(ShellFormat::ZshExtended), prefix));
            }
        }
        return Ok((Some(ShellFormat::Sh), prefix));
    }
}

/// Parses history entries from multiple files.
///
/// # Arguments
///
/// * `files` - An iterator of `HistoryFile` instances to parse and analyze.
///
/// # Returns
///
/// Returns parsed `HistoryEntries` struct.
///
/// # Errors
///
/// Returns an error if reading from any file fails or if invalid metadata
/// is encountered in extended shell formats.
pub fn parse_entries_with_ctx<R, I>(files: I, ctx: &Context) -> IoResult<HistoryEntries>
where
    R: BufRead,
    I: IntoIterator<Item = HistoryFile<R>>,
{
    let mut original_formats = HashSet::new();
    let mut entries_iterators = Vec::new();

    for history_file in files {
        let mut ctx = (*ctx).clone();
        ctx.filename.clone_from(&history_file.path);

        let mut reader = history_file.reader;

        let (file_format, prefix) = detect_format(&mut reader)?;
        let mut reader = Cursor::new(prefix).chain(reader);
        if let Some(file_format) = file_format {
            original_formats.insert(file_format);
        }

        // Collect all entries from this file, handling errors
        let mut file_entries = Vec::new();
        match file_format.unwrap_or(ShellFormat::Sh) {
            ShellFormat::Fish => {
                for entry_result in parse_fish_entries(&mut reader, &ctx) {
                    file_entries.push(entry_result?);
                }
            }
            ShellFormat::ZshExtended => {
                for entry_result in parse_zsh_extended_entries(&mut reader, &ctx) {
                    file_entries.push(entry_result?);
                }
            }
            ShellFormat::Sh => {
                for entry_result in parse_sh_entries(&mut reader, &ctx) {
                    file_entries.push(entry_result?);
                }
            }
        }

        if ctx.fix {
            for entry in &mut file_entries {
                fix_command(entry, &ctx);
            }
        }

        entries_iterators.push(file_entries.into_iter());
    }

    let mut entries: Vec<_> = merge_history_entries(entries_iterators).collect();

    if ctx.fix {
        let dropped = drop_corrupted_entries(&mut entries);
        if dropped > 0 {
            eprintln!("dropped {dropped} corrupted entries");
        }
    }

    Ok(HistoryEntries {
        entries,
        original_formats,
    })
}

fn merge_entries(mut a: HistoryEntry, b: HistoryEntry) -> HistoryEntry {
    assert!(
        a.timestamp.is_some() && b.timestamp.is_some(),
        "both entries must have timestamps"
    );
    assert!(
        a.command == b.command,
        "both entries must have the same command"
    );

    let a_first_added = a.added_when.or(a.timestamp);
    let b_first_added = b.added_when.or(b.timestamp);
    assert!(
        a.timestamp == b.timestamp || a_first_added == b_first_added,
        "entries must have the same timestamp or first-added time"
    );

    if a.timestamp == b.timestamp {
        // Prefer non-zero durations, or fall back to any Some duration.
        match (a.duration, b.duration) {
            (Some(0), Some(b_dur)) if b_dur > 0 => a.duration = Some(b_dur),
            (None, Some(_)) => a.duration = b.duration,
            _ => {}
        }
    } else if b.timestamp > a.timestamp {
        a.duration = b.duration;
    }

    a.timestamp = a.timestamp.max(b.timestamp);
    a.added_when = match (a_first_added, b_first_added) {
        (Some(a_time), Some(b_time)) => Some(a_time.min(b_time)),
        (time @ Some(_), None) | (None, time @ Some(_)) => time,
        (None, None) => None,
    };
    if a.added_when == a.timestamp {
        a.added_when = None;
    }

    // Prefer non-empty paths from either side; if both have paths, keep `a`'s.
    a.paths = match (a.paths.take(), b.paths) {
        (Some(a_paths), Some(b_paths)) => {
            if a_paths.is_empty() && !b_paths.is_empty() {
                Some(b_paths)
            } else if a_paths.is_empty() && b_paths.is_empty() {
                None
            } else {
                Some(a_paths)
            }
        }
        (Some(a_paths), None) => {
            if a_paths.is_empty() {
                None
            } else {
                Some(a_paths)
            }
        }
        (None, Some(b_paths)) => {
            if b_paths.is_empty() {
                None
            } else {
                Some(b_paths)
            }
        }
        (None, None) => None,
    };

    a
}

enum ParseError {
    BadFishHeader,
    BadZshExtendedHeader,
    BlankCommand,
    FutureTimestamp,
    ParseIntError,
    Utf8Error,
}

impl From<std::num::ParseIntError> for ParseError {
    fn from(_: std::num::ParseIntError) -> Self {
        ParseError::ParseIntError
    }
}

impl From<std::str::Utf8Error> for ParseError {
    fn from(_: std::str::Utf8Error) -> Self {
        ParseError::Utf8Error
    }
}

impl std::fmt::Display for ParseError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ParseError::BadFishHeader => write!(f, "bad fish header"),
            ParseError::BadZshExtendedHeader => write!(f, "bad zsh extended header"),
            ParseError::BlankCommand => write!(f, "skipping blank command"),
            ParseError::FutureTimestamp => write!(f, "skipping distant future timestamp"),
            ParseError::ParseIntError => write!(f, "parse int error"),
            ParseError::Utf8Error => write!(f, "utf8 error"),
        }
    }
}

struct RawLines<'a, R>
where
    R: BufRead,
{
    reader: &'a mut R,
    buf: Vec<u8>,
    line_no: usize,
}

impl<'a, R> RawLines<'a, R>
where
    R: BufRead,
{
    fn new(reader: &'a mut R) -> Self {
        Self {
            reader,
            buf: Vec::new(),
            line_no: 0,
        }
    }
}

impl<R> Iterator for RawLines<'_, R>
where
    R: BufRead,
{
    type Item = IoResult<(Vec<u8>, usize)>;

    fn next(&mut self) -> Option<Self::Item> {
        self.buf.clear();
        self.line_no += 1;
        match self.reader.read_until(b'\n', &mut self.buf) {
            Ok(0) => None,
            Ok(_) => {
                if self.buf.ends_with(b"\r\n") {
                    self.buf.remove(self.buf.len() - 2);
                }
                Some(Ok((self.buf.clone(), self.line_no)))
            }
            Err(e) => Some(Err(e)),
        }
    }
}

struct ShellHistLines<'a, R>
where
    R: BufRead,
{
    raw_lines: RawLines<'a, R>,
}

impl<'a, R> ShellHistLines<'a, R>
where
    R: BufRead,
{
    fn new(reader: &'a mut R) -> Self {
        Self {
            raw_lines: RawLines::new(reader),
        }
    }
}

impl<R> Iterator for ShellHistLines<'_, R>
where
    R: BufRead,
{
    type Item = IoResult<(Vec<u8>, usize)>;

    fn next(&mut self) -> Option<Self::Item> {
        // Get the first line
        let (mut line, start_line) = match self.raw_lines.next() {
            Some(Ok((line, line_no))) => (line, line_no),
            Some(Err(e)) => return Some(Err(e)),
            None => return None,
        };

        // Remove trailing newline if present
        if line.ends_with(b"\n") {
            line.pop();
        }

        // Handle backslash continuation
        while line.ends_with(b"\\") {
            line.pop(); // Remove the backslash
            line.push(b'\n'); // Replace with newline

            // Read the next line
            match self.raw_lines.next() {
                Some(Ok((mut next_line, _))) => {
                    if next_line.ends_with(b"\n") {
                        next_line.pop();
                    }
                    line.extend_from_slice(&next_line);
                }
                Some(Err(e)) => return Some(Err(e)),
                None => break, // EOF
            }
        }

        Some(Ok((line, start_line)))
    }
}

fn print_entry<E: std::fmt::Display>(ctx: &Context, line_no: usize, msg: E, entry: &[u8]) {
    if let Some(path) = &ctx.filename {
        eprintln!("{}:{line_no}: {msg}", path.display());
    } else {
        eprintln!(":{line_no}: {msg}");
    }
    let mut stderr = io::stderr();
    let _ = stderr.write_all(entry);
    if !entry.ends_with(b"\n") {
        let _ = stderr.write_all(b"\n");
    }
}

fn fix_command(entry: &mut HistoryEntry, ctx: &Context) {
    let mut fixed = false;
    // Corruption can nest (a corrupted entry re-corrupted on a later write),
    // so keep stripping headers until the command is clean.
    while let Some(fixed_entry) = extract_corrupted_entity(entry) {
        *entry = fixed_entry;
        fixed = true;
    }
    if fixed {
        eprintln!(
            "{}: fixing corrupted header in command",
            if let Some(path) = &ctx.filename {
                format!("{}", path.display())
            } else {
                "stdin".to_string()
            }
        );
    }
}

fn extract_corrupted_entity(entry: &HistoryEntry) -> Option<HistoryEntry> {
    let rest = entry.command.strip_prefix(": ")?;
    let idx_colon = rest.find(':')?;
    let ts_part = &rest[..idx_colon];
    if ts_part.is_empty() || !ts_part.chars().all(|c| c.is_ascii_digit()) {
        return None;
    }
    let rest2 = &rest[idx_colon + 1..];
    let idx_sc = rest2.find(';')?;
    let dur_part = &rest2[..idx_sc];
    if dur_part.is_empty() || !dur_part.chars().all(|c| c.is_ascii_digit()) {
        return None;
    }
    let new_command = rest2[idx_sc + 1..].to_string();

    let embedded_ts: u64 = ts_part.parse().ok()?;
    let embedded_dur: u64 = dur_part.parse().ok()?;

    if embedded_ts > DISTANT_FUTURE {
        return None;
    }

    let mut fixed_entry = entry.clone();
    fixed_entry.command = new_command;

    // Adopt the embedded metadata for zsh entries (whose own header was the
    // corrupted duplicate) and for entries with no timestamp of their own
    // (sh input), where the embedded header is the only record of when the
    // command ran. Fish entries keep their own `when` timestamp.
    if entry.duration.is_some() || entry.timestamp.is_none() {
        fixed_entry.timestamp = Some(embedded_ts);
        fixed_entry.duration = Some(embedded_dur);
    }

    Some(fixed_entry)
}

/// Drops entries mangled by concurrent writers of one history file.
///
/// Interleaved writes splice pieces of neighboring lines into an entry that
/// still starts with a valid header, so each mangled copy parses as a new
/// command at the timestamp of the line it was spliced into. Returns the
/// number of entries dropped.
fn drop_corrupted_entries(entries: &mut Vec<HistoryEntry>) -> usize {
    let before = entries.len();
    entries.retain(|entry| {
        !has_embedded_header(&entry.command) && !has_replacement_run(&entry.command)
    });
    // Dropping copies can single out others, so repeat until nothing
    // changes; otherwise every later run would drop a few more.
    while collapse_variants_pass(entries) > 0 {}
    before - entries.len()
}

fn collapse_variants_pass(entries: &mut Vec<HistoryEntry>) -> usize {
    let mut keep = vec![true; entries.len()];
    let mut occurrences: HashMap<&str, usize> = HashMap::new();
    for entry in entries.iter() {
        *occurrences.entry(entry.command.as_str()).or_default() += 1;
    }

    let mut commands: Vec<&str> = occurrences.keys().copied().collect();
    commands.sort_unstable();

    let mut offset = 0;
    for group in entries.chunk_by(|a, b| a.timestamp == b.timestamp) {
        if let Some(timestamp) = group[0].timestamp {
            let timestamp = timestamp.to_string();
            collapse_variants(
                group,
                &timestamp,
                &occurrences,
                &commands,
                &mut keep[offset..offset + group.len()],
            );
            // A header piece needs no variant to show it is garbage.
            for (i, entry) in group.iter().enumerate() {
                if occurrences[entry.command.as_str()] < 2
                    && has_timestamp_piece(&entry.command, &timestamp)
                {
                    keep[offset + i] = false;
                }
            }
        }
        offset += group.len();
    }

    let dropped = keep.iter().filter(|keep| !**keep).count();
    let mut keep = keep.into_iter();
    entries.retain(|_| keep.next().unwrap_or(true));
    dropped
}

/// Within one timestamp, keeps one command of each cluster of variants that
/// share a prefix, dropping the variants that show signs of splicing.
///
/// A command seen at any other timestamp is never dropped here: it was typed
/// for real, and same-second groups of distinct commands are common when
/// history without timestamps was imported with one backfilled timestamp.
fn collapse_variants(
    group: &[HistoryEntry],
    timestamp: &str,
    occurrences: &HashMap<&str, usize>,
    commands: &[&str],
    keep: &mut [bool],
) {
    let command = |i: usize| group[i].command.as_str();
    // Sorted, every variant of a command comes before the first command
    // that matches nothing in the current cluster.
    let mut members: Vec<usize> = (0..group.len()).filter(|&i| keep[i]).collect();
    members.sort_unstable_by_key(|&i| command(i));
    let mut clusters = Vec::new();
    let mut start = 0;
    for end in 1..=members.len() {
        if members.get(end).is_none_or(|&next| {
            !members[start..end]
                .iter()
                .any(|&member| are_variants(command(member), command(next)))
        }) {
            clusters.push(&members[start..end]);
            start = end;
        }
    }

    for cluster in clusters.into_iter().filter(|cluster| cluster.len() > 1) {
        let fragment: Vec<bool> = cluster
            .iter()
            .map(|&x| has_header_fragment(command(x), timestamp))
            .collect();
        let seen = |x: usize| occurrences.get(command(x)).copied().unwrap_or(0);
        let overlap = |x: usize| -> usize {
            cluster
                .iter()
                .filter(|&&y| y != x)
                .map(|&y| common_prefix_len(command(x), command(y)))
                .sum()
        };
        // A short cut of a longer clean command ("jj des") can recur at
        // other timestamps by chance, so it never outranks that command.
        let truncated: Vec<bool> = cluster
            .iter()
            .map(|&x| {
                cluster.iter().zip(&fragment).any(|(&y, &dirty)| {
                    !dirty
                        && command(y).len() > command(x).len()
                        && command(y).starts_with(command(x))
                        && splits_mid_word(command(y), command(x))
                })
            })
            .collect();
        // The original shares the most with its mangled copies. Ties break
        // on the text, not input order, so every machine merging the same
        // entries picks the same survivor.
        let survivor = (0..cluster.len())
            .max_by_key(|&i| {
                let x = cluster[i];
                (
                    !fragment[i],
                    !truncated[i],
                    seen(x),
                    overlap(x),
                    std::cmp::Reverse(command(x)),
                )
            })
            .unwrap_or_default();
        let original = command(cluster[survivor]);
        for (i, &x) in cluster.iter().enumerate() {
            if i != survivor
                && seen(x) < 2
                && (fragment[i] || is_splice_of(command(x), original, commands))
            {
                keep[x] = false;
            }
        }
    }
}

/// Whether `variant` is `original` cut off mid-word and, if anything
/// follows, continued with the start of another command, as when another
/// writer's line overwrote the rest of it. Distinct commands typed in the
/// same second rarely look like that.
fn is_splice_of(variant: &str, original: &str, commands: &[&str]) -> bool {
    if !splits_mid_word(variant, original) {
        return false;
    }
    let tail = &variant.as_bytes()[common_prefix_len(variant, original)..];
    if tail.is_empty() {
        return true;
    }
    // One byte matches the start of some command too easily to mean anything.
    if tail.len() < 2 {
        return false;
    }
    let need = tail.len().min(4);
    let next = commands.partition_point(|command| command.as_bytes() < tail);
    [next.checked_sub(1), Some(next)]
        .into_iter()
        .flatten()
        .filter_map(|index| commands.get(index))
        .any(|command| common_prefix_len(command, tail) >= need)
}

fn common_prefix_len(a: impl AsRef<[u8]>, b: impl AsRef<[u8]>) -> usize {
    let (a, b) = (a.as_ref(), b.as_ref());
    a.iter().zip(b).take_while(|(x, y)| x == y).count()
}

/// Shortest shared prefix that marks two same-second commands as variants.
const VARIANT_PREFIX_LEN: usize = 3;

fn are_variants(a: &str, b: &str) -> bool {
    common_prefix_len(a, b) >= VARIANT_PREFIX_LEN || a.starts_with(b) || b.starts_with(a)
}

/// Whether `variant` departs from `original` in the middle of a word.
///
/// Interleaved writes cut lines at arbitrary bytes, so a mangled copy
/// usually leaves its original mid-word ("jj sh" from "jj show"), while
/// distinct commands typed in the same second tend to differ after a
/// separator ("cd src" and "cd docs").
fn splits_mid_word(variant: &str, original: &str) -> bool {
    let len = common_prefix_len(variant, original);
    let (variant, original) = (variant.as_bytes(), original.as_bytes());
    if len == 0 || variant == original {
        return false;
    }
    let next = original.get(len).or_else(|| variant.get(len));
    variant[len - 1].is_ascii_alphanumeric() && next.is_some_and(u8::is_ascii_alphanumeric)
}

fn digit_run(bytes: &[u8]) -> usize {
    bytes
        .iter()
        .take_while(|byte| byte.is_ascii_digit())
        .count()
}

/// The byte ranges of `bytes` that hold runs of ASCII digits.
fn digit_runs(bytes: &[u8]) -> impl Iterator<Item = Range<usize>> + '_ {
    let mut i = 0;
    std::iter::from_fn(move || {
        while bytes.get(i).is_some_and(|byte| !byte.is_ascii_digit()) {
            i += 1;
        }
        let start = i;
        i += digit_run(&bytes[i..]);
        (start < i).then_some(start..i)
    })
}

/// Whether a complete `: <timestamp>:<duration>;` header appears inside the command.
fn has_embedded_header(command: &str) -> bool {
    let bytes = command.as_bytes();
    command.match_indices(": ").any(|(start, _)| {
        let rest = &bytes[start + 2..];
        let ts_len = digit_run(rest);
        if !(9..=10).contains(&ts_len) || rest.get(ts_len) != Some(&b':') {
            return false;
        }
        let rest = &rest[ts_len + 1..];
        let dur_len = digit_run(rest);
        dur_len > 0 && rest.get(dur_len) == Some(&b';')
    })
}

/// Whether the command holds a header piece that typed commands don't: the
/// first four or more digits of its own timestamp before `:` or after `: `,
/// or a whole `<timestamp>:<duration>;` missing its leading `: `.
fn has_timestamp_piece(command: &str, timestamp: &str) -> bool {
    let bytes = command.as_bytes();
    digit_runs(bytes).any(|run| {
        let rest = &bytes[run.end..];
        let before_colon = rest.first() == Some(&b':');
        let after_header_start = bytes[..run.start].ends_with(b": ");
        let dur_len = rest.get(1..).map_or(0, digit_run);
        ((before_colon || after_header_start)
            && common_prefix_len(&bytes[run.clone()], timestamp) >= 4)
            || (run.len() >= 9
                && before_colon
                && dur_len > 0
                && rest.get(1 + dur_len) == Some(&b';'))
    })
}

/// Whether the command holds bytes zeroed by a concurrent truncation.
fn has_replacement_run(command: &str) -> bool {
    command.contains("\u{FFFD}\u{FFFD}\u{FFFD}\u{FFFD}")
}

/// Whether the command carries a piece of a history header: a semicolon
/// glued between words, a duration glued to a semicolon, `: ` before a
/// digit, a trailing colon, or a piece of a nearby timestamp.
fn has_header_fragment(command: &str, timestamp: &str) -> bool {
    let bytes = command.as_bytes();
    if bytes.last() == Some(&b':') {
        return true;
    }
    let glued_semicolon = bytes.windows(3).any(|window| {
        window[1] == b';' && !window[0].is_ascii_whitespace() && !window[2].is_ascii_whitespace()
    });
    let header_start = bytes
        .windows(3)
        .any(|window| window[..2] == *b": " && window[2].is_ascii_digit());
    if glued_semicolon || header_start {
        return true;
    }
    digit_runs(bytes).any(|run| {
        let glued = run.start == 0 || !bytes[run.start - 1].is_ascii_whitespace();
        // A piece of this timestamp, or a whole one from nearby.
        let shared = common_prefix_len(&bytes[run.clone()], timestamp);
        (glued && bytes.get(run.end) == Some(&b';'))
            || shared >= 3
            || (shared == 2 && run.len() == 2)
    })
}

fn truncate_command(command: &mut String, ctx: &Context, line_no: usize, raw_entry: &[u8]) {
    if command.len() > MAX_COMMAND_LENGTH {
        print_entry(
            ctx,
            line_no,
            format!(
                "command truncated from {} bytes to {} bytes",
                command.len(),
                MAX_COMMAND_LENGTH
            ),
            raw_entry,
        );
        let mut truncated = String::with_capacity(MAX_COMMAND_LENGTH);
        for ch in command.chars() {
            let ch_len = ch.len_utf8();
            if truncated.len() + ch_len > MAX_COMMAND_LENGTH {
                break;
            }
            truncated.push(ch);
        }
        *command = truncated;
    }
}

fn parse_sh_entries<'a, R>(
    reader: &'a mut R,
    ctx: &'a Context,
) -> impl Iterator<Item = IoResult<HistoryEntry>> + 'a
where
    R: BufRead,
{
    ShellHistLines::new(reader).filter_map(move |entry_res| {
        let (line, line_no) = match entry_res {
            Ok((line, line_no)) => (line, line_no),
            Err(e) => return Some(Err(e)),
        };

        let mut command = if let Ok(s) = str::from_utf8(&line) {
            if s.contains('\0') {
                print_entry(ctx, line_no, "invalid null byte", &line);
                s.replace('\0', "�")
            } else {
                s.to_string()
            }
        } else {
            print_entry(ctx, line_no, "invalid UTF-8", &line);
            let lossy = String::from_utf8_lossy(&line);
            if lossy.contains('\0') {
                print_entry(ctx, line_no, "invalid null byte", &line);
                lossy.replace('\0', "�")
            } else {
                lossy.to_string()
            }
        };

        truncate_command(&mut command, ctx, line_no, &line);

        if is_blank_command(&command) {
            print_entry(ctx, line_no, "skipping blank command", &line);
            return None;
        }

        debug_assert!(
            !command.contains('\0'),
            "HistoryEntry command must not contain null bytes"
        );
        Some(Ok(HistoryEntry {
            timestamp: None,
            added_when: None,
            duration: None,
            command,
            paths: None,
        }))
    })
}

fn parse_zsh_extended_entries<'a, R>(
    reader: &'a mut R,
    ctx: &'a Context,
) -> impl Iterator<Item = IoResult<HistoryEntry>> + 'a
where
    R: BufRead,
{
    ShellHistLines::new(reader).filter_map(move |entry_res| match entry_res {
        Ok((line, line_no)) => match parse_zsh_raw_entry(&line, ctx, line_no) {
            Ok(entry) => Some(Ok(entry)),
            Err(err) => {
                print_entry(ctx, line_no, err, &line);
                None
            }
        },
        Err(err) => Some(Err(err)),
    })
}

fn parse_zsh_raw_entry(
    line: &[u8],
    ctx: &Context,
    line_no: usize,
) -> Result<HistoryEntry, ParseError> {
    // Require space after initial colon (": ") per zsh extended history format
    if !line.starts_with(b": ") {
        return Err(ParseError::BadZshExtendedHeader);
    }

    // Parse timestamp until next ':'
    let rest = &line[2..];
    let Some(idx_colon) = rest.iter().position(|&b| b == b':') else {
        return Err(ParseError::BadZshExtendedHeader);
    };
    let ts_bytes = &rest[..idx_colon];
    if ts_bytes.is_empty() {
        return Err(ParseError::BadZshExtendedHeader);
    }

    // Parse duration until ';'
    let rest2 = &rest[idx_colon + 1..];
    let Some(idx_sc) = rest2.iter().position(|&b| b == b';') else {
        return Err(ParseError::BadZshExtendedHeader);
    };
    let dur_bytes = &rest2[..idx_sc];
    if dur_bytes.is_empty() {
        return Err(ParseError::BadZshExtendedHeader);
    }
    let cmd_bytes = &rest2[idx_sc + 1..];
    if cmd_bytes.is_empty() {
        return Err(ParseError::BadZshExtendedHeader);
    }

    let ts_str = str::from_utf8(ts_bytes)?;
    let dur_str = str::from_utf8(dur_bytes)?;
    let ts_val: u64 = ts_str.parse()?;
    if ts_val > DISTANT_FUTURE {
        return Err(ParseError::FutureTimestamp);
    }
    let timestamp = Some(ts_val);
    let duration = Some(dur_str.parse()?);

    let mut command = if let Ok(s) = str::from_utf8(cmd_bytes) {
        if s.contains('\0') {
            print_entry(ctx, line_no, "invalid null byte", line);
            s.replace('\0', "�")
        } else {
            s.to_string()
        }
    } else {
        print_entry(ctx, line_no, "invalid UTF-8", line);
        let lossy = String::from_utf8_lossy(cmd_bytes);
        if lossy.contains('\0') {
            print_entry(ctx, line_no, "invalid null byte", line);
            lossy.replace('\0', "�")
        } else {
            lossy.to_string()
        }
    };

    truncate_command(&mut command, ctx, line_no, line);

    if is_blank_command(&command) {
        return Err(ParseError::BlankCommand);
    }

    assert!(timestamp.is_some(), "timestamp is required");
    assert!(duration.is_some(), "duration is required");

    debug_assert!(
        !command.contains('\0'),
        "HistoryEntry command must not contain null bytes"
    );
    Ok(HistoryEntry {
        timestamp,
        added_when: None,
        duration,
        command,
        paths: None,
    })
}

struct FishHistEntries<'a, R>
where
    R: BufRead,
{
    raw_lines: RawLines<'a, R>,
    current_entry: Vec<u8>,
    in_entry: bool,
    entry_start_line: usize,
}

impl<'a, R> FishHistEntries<'a, R>
where
    R: BufRead,
{
    fn new(reader: &'a mut R) -> Self {
        Self {
            raw_lines: RawLines::new(reader),
            current_entry: Vec::new(),
            in_entry: false,
            entry_start_line: 0,
        }
    }
}

impl<R> Iterator for FishHistEntries<'_, R>
where
    R: BufRead,
{
    type Item = IoResult<(Vec<u8>, usize)>;

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            match self.raw_lines.next() {
                Some(Ok((line, line_no))) => {
                    if line.starts_with(b"- cmd:") {
                        // Start of new entry
                        if self.in_entry && !self.current_entry.is_empty() {
                            // Return previous entry
                            let entry = self.current_entry.clone();
                            let entry_line = self.entry_start_line;
                            self.current_entry.clear();
                            self.current_entry.extend_from_slice(&line);
                            self.entry_start_line = line_no;
                            return Some(Ok((entry, entry_line)));
                        }
                        // First entry
                        self.in_entry = true;
                        self.current_entry.clear();
                        self.current_entry.extend_from_slice(&line);
                        self.entry_start_line = line_no;
                    } else if self.in_entry {
                        // Continue current entry
                        self.current_entry.extend_from_slice(&line);
                    }
                }
                Some(Err(e)) => return Some(Err(e)),
                None => {
                    // EOF
                    if self.in_entry && !self.current_entry.is_empty() {
                        let entry = self.current_entry.clone();
                        let entry_line = self.entry_start_line;
                        self.current_entry.clear();
                        self.in_entry = false;
                        return Some(Ok((entry, entry_line)));
                    }
                    return None;
                }
            }
        }
    }
}

fn parse_fish_entries<'a, R>(
    reader: &'a mut R,
    ctx: &'a Context,
) -> impl Iterator<Item = IoResult<HistoryEntry>> + 'a
where
    R: BufRead,
{
    FishHistEntries::new(reader).filter_map(move |entry_res| match entry_res {
        Ok((entry_data, line_no)) => match parse_fish_raw_entry(&entry_data, ctx, line_no) {
            Ok(entry) => Some(Ok(entry)),
            Err(err) => {
                print_entry(ctx, line_no, err, &entry_data);
                None
            }
        },
        Err(err) => Some(Err(err)),
    })
}

fn parse_fish_raw_entry(
    data: &[u8],
    ctx: &Context,
    line_no: usize,
) -> Result<HistoryEntry, ParseError> {
    let lines: Vec<&[u8]> = data.split(|&b| b == b'\n').collect();

    if lines.is_empty() {
        return Err(ParseError::BadFishHeader);
    }

    let Some(cmd_bytes) = lines[0].strip_prefix(b"- cmd:") else {
        return Err(ParseError::BadFishHeader);
    };
    let cmd_bytes = cmd_bytes.strip_prefix(b" ").unwrap_or(cmd_bytes);
    let mut command = if let Ok(s) = str::from_utf8(cmd_bytes) {
        let unescaped = unescape_fish(s);
        if unescaped.contains('\0') {
            print_entry(ctx, line_no, "invalid null byte", data);
            unescaped.replace('\0', "�")
        } else {
            unescaped
        }
    } else {
        print_entry(ctx, line_no, "invalid UTF-8", data);
        let lossy = String::from_utf8_lossy(cmd_bytes);
        let unescaped = unescape_fish(&lossy);
        if unescaped.contains('\0') {
            print_entry(ctx, line_no, "invalid null byte", data);
            unescaped.replace('\0', "�")
        } else {
            unescaped
        }
    };

    truncate_command(&mut command, ctx, line_no, data);

    if is_blank_command(&command) {
        return Err(ParseError::BlankCommand);
    }

    let mut timestamp = None;
    let mut added_when = None;
    let mut paths: Vec<String> = Vec::new();
    let mut i = 1;
    while i < lines.len() {
        let Some(line) = lines[i].strip_prefix(b"  ") else {
            i += 1;
            continue;
        };
        if let Some(rest) = line.strip_prefix(b"when:") {
            timestamp = Some(parse_fish_timestamp(rest)?);
        } else if let Some(rest) = line.strip_prefix(b"added_when:") {
            added_when = Some(parse_fish_timestamp(rest)?);
        } else if line == b"paths:" {
            i += 1;
            while i < lines.len() {
                let Some(path_line) = lines[i].strip_prefix(b"    ") else {
                    break;
                };
                if path_line.is_empty() {
                    break;
                }
                if let Some(path_bytes) = path_line.strip_prefix(b"- ") {
                    // A path is auxiliary metadata; repair invalid UTF-8
                    // and null bytes like commands instead of dropping the
                    // whole entry.
                    let mut path_str = if let Ok(s) = str::from_utf8(path_bytes) {
                        unescape_fish(s)
                    } else {
                        print_entry(ctx, line_no, "invalid UTF-8", data);
                        unescape_fish(&String::from_utf8_lossy(path_bytes))
                    };
                    if path_str.contains('\0') {
                        print_entry(ctx, line_no, "invalid null byte", data);
                        path_str = path_str.replace('\0', "\u{FFFD}");
                    }
                    paths.push(path_str);
                } else {
                    break;
                }
                i += 1;
            }
            continue;
        }
        i += 1;
    }

    let Some(timestamp) = timestamp else {
        return Err(ParseError::BadFishHeader);
    };

    debug_assert!(
        !command.contains('\0'),
        "HistoryEntry command must not contain null bytes"
    );
    Ok(HistoryEntry {
        timestamp: Some(timestamp),
        added_when,
        duration: None,
        command,
        paths: if paths.is_empty() { None } else { Some(paths) },
    })
}

fn parse_fish_timestamp(value: &[u8]) -> Result<u64, ParseError> {
    let value = value.strip_prefix(b" ").unwrap_or(value);
    let timestamp = str::from_utf8(value)?.parse()?;
    if timestamp > DISTANT_FUTURE {
        return Err(ParseError::FutureTimestamp);
    }
    Ok(timestamp)
}

#[must_use]
fn is_blank_command(command: &str) -> bool {
    command.is_empty() || command.chars().all(|c| c == ' ' || c == '\t')
}

fn unescape_fish(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            if let Some(next) = chars.next() {
                match next {
                    'n' => out.push('\n'),
                    '\\' => out.push('\\'),
                    other => {
                        out.push('\\');
                        out.push(other);
                    }
                }
            } else {
                out.push('\\');
            }
        } else {
            out.push(ch);
        }
    }
    out
}

/// Writes history entries in the specified format.
///
/// # Arguments
///
/// * `writer` - A mutable reference to any type implementing `Write` (e.g., `File`, `Vec<u8>`, `stdout`)
/// * `entries` - An iterator over `HistoryEntry` items to be written
/// * `format` - The shell format to use for output (`Sh`, `ZshExtended`, or `Fish`)
///
/// # Returns
///
/// Returns `Ok(())` on success, or an `io::Result` error if writing fails.
///
/// # Errors
///
/// Returns an error if writing to the output fails.
pub fn write_entries<W, I>(writer: &mut W, entries: I, format: ShellFormat) -> IoResult<()>
where
    W: Write,
    I: IntoIterator<Item = HistoryEntry>,
{
    match format {
        ShellFormat::Sh => write_sh_entries(writer, entries),
        ShellFormat::ZshExtended => write_zsh_entries(writer, entries),
        ShellFormat::Fish => write_fish_entries(writer, entries),
    }
}

fn write_sh_entries<W, I>(writer: &mut W, entries: I) -> IoResult<()>
where
    W: Write,
    I: IntoIterator<Item = HistoryEntry>,
{
    for entry in entries {
        writeln!(writer, "{}", sh_escape_command(&entry.command))?;
    }
    Ok(())
}

fn sh_escape_command(command: &str) -> String {
    let mut escaped = command.replace('\n', "\\\n");
    // A trailing backslash would read back as a line continuation and splice
    // this entry into the next one; zsh disambiguates by appending a space.
    if escaped.ends_with('\\') {
        escaped.push(' ');
    }
    escaped
}

fn write_zsh_entries<W, I>(writer: &mut W, entries: I) -> IoResult<()>
where
    W: Write,
    I: IntoIterator<Item = HistoryEntry>,
{
    for entry in entries {
        let timestamp = entry.timestamp.ok_or_else(|| {
            std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                "entry missing required timestamp",
            )
        })?;
        writeln!(
            writer,
            ": {}:{};{}",
            timestamp,
            entry.duration.unwrap_or(0),
            sh_escape_command(&entry.command)
        )?;
    }
    Ok(())
}

fn write_fish_entries<W, I>(writer: &mut W, entries: I) -> IoResult<()>
where
    W: Write,
    I: IntoIterator<Item = HistoryEntry>,
{
    for entry in entries {
        // Validate before writing anything so an entry without a timestamp
        // does not leave a dangling partial record in the output.
        let timestamp = entry.timestamp.ok_or_else(|| {
            std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                "entry missing required timestamp",
            )
        })?;
        writeln!(
            writer,
            "- cmd: {}",
            entry.command.replace('\\', "\\\\").replace('\n', "\\n")
        )?;
        writeln!(writer, "  when: {timestamp}")?;
        if let Some(added_when) = entry.added_when.filter(|&time| time != timestamp) {
            writeln!(writer, "  added_when: {added_when}")?;
        }
        if let Some(paths) = &entry.paths {
            assert!(!paths.is_empty(), "paths was some but empty");
            writeln!(writer, "  paths:")?;
            for p in paths {
                write!(writer, "    - ")?;
                write_fish_escaped(writer, p)?;
                writeln!(writer)?;
            }
        }
    }
    Ok(())
}

fn write_fish_escaped<W: Write>(writer: &mut W, value: &str) -> IoResult<()> {
    for part in value.split_inclusive(['\\', '\n']) {
        if let Some(value) = part.strip_suffix('\\') {
            write!(writer, "{value}\\\\")?;
        } else if let Some(value) = part.strip_suffix('\n') {
            write!(writer, "{value}\\n")?;
        } else {
            write!(writer, "{part}")?;
        }
    }
    Ok(())
}

fn merge_history_entries<I>(entries_iterators: I) -> impl Iterator<Item = HistoryEntry>
where
    I: IntoIterator,
    I::Item: IntoIterator<Item = HistoryEntry>,
{
    let mut map: BTreeMap<Option<u64>, Vec<HistoryEntry>> = BTreeMap::new();

    for entries_iter in entries_iterators {
        for entry in entries_iter {
            let entries = map.entry(entry.timestamp).or_default();

            // Never merge entries with missing timestamps
            if entry.timestamp.is_none() {
                entries.push(entry);
                continue;
            }

            if let Some(existing) = entries.iter_mut().find(|e| e.command == entry.command) {
                let merged = merge_entries(existing.clone(), entry);
                *existing = merged;
            } else {
                entries.push(entry);
            }
        }
    }

    let mut modern_map: BTreeMap<Option<u64>, Vec<(usize, HistoryEntry)>> = BTreeMap::new();
    for (position, entry) in map.into_values().flatten().enumerate() {
        let first_added = entry.added_when.or(entry.timestamp);
        let entries = modern_map.entry(first_added).or_default();
        if let Some((existing_position, existing)) = entries.iter_mut().find(|(_, item)| {
            (entry.added_when.is_some() || item.added_when.is_some())
                && item.command == entry.command
        }) {
            if entry.timestamp > existing.timestamp {
                *existing_position = position;
            } else if entry.timestamp == existing.timestamp {
                *existing_position = (*existing_position).min(position);
            }
            *existing = merge_entries(existing.clone(), entry);
            continue;
        }
        entries.push((position, entry));
    }

    let mut entries: Vec<_> = modern_map.into_values().flatten().collect();
    entries.sort_by_key(|(position, entry)| (entry.timestamp, *position));
    entries.into_iter().map(|(_, entry)| entry)
}

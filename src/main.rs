use histutils::{Context, HistoryFile, ShellFormat, parse_entries_with_ctx, write_entries};
use std::env;
use std::ffi::OsString;
use std::fs::{self, File, OpenOptions};
use std::io::{self, BufRead, BufReader, BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process;

fn main() -> io::Result<()> {
    let args: Vec<String> = env::args().collect();
    let config = match parse_args(&args[1..]) {
        Ok(config) => config,
        Err(ArgError(msg)) => {
            eprintln!("{msg}");
            std::process::exit(1);
        }
    };

    if let Some(action) = config.action {
        match action {
            ConfigAction::PrintHelp => {
                println!(
                    "usage: histutils [--output FILE] [--output-format FORMAT] [--head N] [--tail N] [--count] [--fix] [--help] [--version] [FILE...]"
                );
            }
            ConfigAction::PrintVersion => {
                println!("histutils {}", env!("CARGO_PKG_VERSION"));
            }
        }
        return Ok(());
    }

    let history_files = open_history_files(config.paths);

    let ctx = Context {
        fix: config.fix,
        ..Context::default()
    };
    let mut history = parse_entries_with_ctx(history_files, &ctx)?;

    if config.count {
        apply_limit(&mut history.entries, config.head, config.tail);
        println!("{}", history.entries.len());
    } else {
        let detected_format = history.primary_format();
        let format = config.output_format.or(detected_format);
        if format.is_none() {
            eprintln!("usage: --output-format= required when multiple input formats are given");
            process::exit(1);
        }
        let fmt = format.unwrap();

        if matches!(fmt, ShellFormat::ZshExtended | ShellFormat::Fish) {
            let now = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap_or_default()
                .as_secs();
            let mut warned = false;
            for entry in &mut history.entries {
                if entry.timestamp.is_none() {
                    entry.timestamp = Some(now);
                    warned = true;
                }
            }
            if warned {
                eprintln!(
                    "warning: setting timestamp on entries without one; duplicates may be merged"
                );
                // Backfilled entries were sorted while timestampless; re-sort
                // so the output stays chronological.
                history.entries.sort_by_key(|entry| entry.timestamp);
            }
        }

        apply_limit(&mut history.entries, config.head, config.tail);

        for path in &config.outputs {
            let result = if path == "-" {
                write_stdout(&history.entries, fmt)
            } else {
                replace_file(path, &history.entries, fmt)
            };
            if let Err(err) = result {
                if path == "-" {
                    eprintln!("{err}");
                } else {
                    eprintln!("{path}: {err}");
                }
                process::exit(1);
            }
        }
    }

    Ok(())
}

fn write_stdout(entries: &[histutils::HistoryEntry], fmt: ShellFormat) -> io::Result<()> {
    let mut stdout = BufWriter::new(io::stdout().lock());
    match write_entries(&mut stdout, entries.iter().cloned(), fmt).and_then(|()| stdout.flush()) {
        // A closed pipe (e.g. `histutils file | head`) is not an error, but
        // the remaining outputs must still be written.
        Err(err) if err.kind() == io::ErrorKind::BrokenPipe => Ok(()),
        result => result,
    }
}

/// Writes `path` through a temporary file renamed over it, so readers and
/// concurrent writers never see a partial file.
fn replace_file(
    path: &str,
    entries: &[histutils::HistoryEntry],
    fmt: ShellFormat,
) -> io::Result<()> {
    // Replace the file a symlink points to rather than the link itself.
    let target = fs::canonicalize(path).unwrap_or_else(|_| PathBuf::from(path));
    let existing = fs::metadata(&target).ok();
    // `/dev/null`, FIFOs and `>(cmd)` can only be written in place.
    if existing.as_ref().is_some_and(|meta| !meta.is_file()) {
        return write_file(File::create(&target)?, entries, fmt);
    }

    // Hidden, and without the target's extension, so globs over the
    // directory skip it while it is being written.
    let mut name = OsString::from(".");
    name.push(target.file_name().unwrap_or_default());
    name.push(format!(".{}.tmp", process::id()));
    let temp = target.with_file_name(name);

    let result = write_new_file(&temp, existing.as_ref(), entries, fmt)
        .and_then(|()| fs::rename(&temp, &target));
    if result.is_err() {
        let _ = fs::remove_file(&temp);
    }
    result
}

/// Creates `path`, private or with the permissions of `like`, and writes the entries.
fn write_new_file(
    path: &Path,
    like: Option<&fs::Metadata>,
    entries: &[histutils::HistoryEntry],
    fmt: ShellFormat,
) -> io::Result<()> {
    let mut options = OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o600);
    let file = options.open(path)?;
    if let Some(meta) = like {
        file.set_permissions(meta.permissions())?;
    }
    write_file(file, entries, fmt)
}

fn write_file(file: File, entries: &[histutils::HistoryEntry], fmt: ShellFormat) -> io::Result<()> {
    let mut writer = BufWriter::new(file);
    write_entries(&mut writer, entries.iter().cloned(), fmt)?;
    writer.flush()
}

/// Opens each input only when reached: every `-` locks stdin, so holding two
/// at once would deadlock.
fn open_history_files(paths: Vec<String>) -> impl Iterator<Item = HistoryFile<InputReader>> {
    paths.into_iter().map(|p| {
        if p == "-" {
            HistoryFile {
                reader: InputReader::Stdin(io::stdin().lock()),
                path: None,
            }
        } else {
            let f = match File::open(&p) {
                Ok(f) => f,
                Err(err) => {
                    eprintln!("{p}: {err}");
                    process::exit(1);
                }
            };
            HistoryFile {
                reader: InputReader::File(BufReader::new(f)),
                path: Some(std::path::PathBuf::from(p)),
            }
        }
    })
}

fn apply_limit(
    entries: &mut Vec<histutils::HistoryEntry>,
    head: Option<usize>,
    tail: Option<usize>,
) {
    if let Some(limit) = head {
        if entries.len() > limit {
            entries.truncate(limit);
        }
    } else if let Some(limit) = tail {
        let len = entries.len();
        if limit < len {
            entries.drain(0..len - limit);
        }
    }
}

#[derive(Debug)]
struct ArgError(String);

#[derive(Debug, Default)]
struct Config {
    output_format: Option<ShellFormat>,
    outputs: Vec<String>,
    paths: Vec<String>,
    head: Option<usize>,
    tail: Option<usize>,
    count: bool,
    fix: bool,
    action: Option<ConfigAction>,
}

#[derive(Debug, Clone, Copy)]
enum ConfigAction {
    PrintHelp,
    PrintVersion,
}

fn parse_args(args: &[String]) -> Result<Config, ArgError> {
    let mut args = args.iter();
    let mut config = Config::default();

    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--help" | "-h" => {
                if matches!(config.action, Some(ConfigAction::PrintVersion)) {
                    return Err(ArgError(
                        "usage: --help and --version are mutually exclusive".to_string(),
                    ));
                }
                config.action = Some(ConfigAction::PrintHelp);
            }
            "--version" | "-V" => {
                if matches!(config.action, Some(ConfigAction::PrintHelp)) {
                    return Err(ArgError(
                        "usage: --help and --version are mutually exclusive".to_string(),
                    ));
                }
                config.action = Some(ConfigAction::PrintVersion);
            }
            "--count" | "-c" => {
                if config.count {
                    return Err(ArgError(
                        "usage: --count specified multiple times".to_string(),
                    ));
                }
                config.count = true;
            }
            "--fix" => {
                if config.fix {
                    return Err(ArgError(
                        "usage: --fix specified multiple times".to_string(),
                    ));
                }
                config.fix = true;
            }
            "--head" | "--tail" => {
                let Some(value) = args.next() else {
                    return Err(ArgError(format!("{arg} requires a value")));
                };
                set_limit(&mut config, arg, value.as_str())?;
            }
            "--output" | "-o" => {
                if let Some(path) = args.next() {
                    config.outputs.push(path.clone());
                } else {
                    return Err(ArgError(format!("{arg} requires a value")));
                }
            }
            "--output-format" => {
                let Some(fmt) = args.next() else {
                    return Err(ArgError("--output-format requires a value".to_string()));
                };
                set_output_format(&mut config, fmt)?;
            }
            _ if arg.starts_with("--output-format=") => {
                let fmt = &arg["--output-format=".len()..];
                set_output_format(&mut config, fmt)?;
            }
            _ if arg.starts_with("--head=") || arg.starts_with("--tail=") => {
                let (flag, value) = arg.split_once('=').expect("split on '='");
                set_limit(&mut config, flag, value)?;
            }
            _ if arg.starts_with("--output=") => {
                let path = &arg["--output=".len()..];
                config.outputs.push(path.to_string());
            }
            "--" => {
                // End of options: everything after is a FILE operand, even
                // if it starts with a dash.
                config.paths.extend(args.by_ref().cloned());
                break;
            }
            _ if arg.starts_with('-') && arg != "-" => {
                return Err(ArgError(format!("usage: unknown option '{arg}'")));
            }
            _ => {
                config.paths.push(arg.clone());
            }
        }
    }

    if config.outputs.is_empty() {
        config.outputs.push("-".to_string());
    }

    if config.paths.is_empty() {
        config.paths.push("-".to_string());
    }

    Ok(config)
}

fn set_output_format(config: &mut Config, fmt: &str) -> Result<(), ArgError> {
    if config.output_format.is_some() {
        return Err(ArgError(
            "usage: --output-format specified multiple times".to_string(),
        ));
    }
    match parse_format_opt(fmt) {
        Some(f) => {
            config.output_format = Some(f);
            Ok(())
        }
        None => Err(ArgError(format!("usage: unknown --output-format={fmt}"))),
    }
}

fn parse_format_opt(s: &str) -> Option<ShellFormat> {
    match s {
        "sh" | "bash" => Some(ShellFormat::Sh),
        "zsh" | "zsh-extended" => Some(ShellFormat::ZshExtended),
        "fish" => Some(ShellFormat::Fish),
        _ => None,
    }
}

fn set_limit(config: &mut Config, flag: &str, value: &str) -> Result<(), ArgError> {
    match flag {
        "--head" => {
            if config.head.is_some() {
                return Err(ArgError(
                    "usage: --head specified multiple times".to_string(),
                ));
            }
            if config.tail.is_some() {
                return Err(ArgError(
                    "usage: --head cannot be used with --tail".to_string(),
                ));
            }
            config.head = Some(parse_limit(value, flag)?);
        }
        "--tail" => {
            if config.tail.is_some() {
                return Err(ArgError(
                    "usage: --tail specified multiple times".to_string(),
                ));
            }
            if config.head.is_some() {
                return Err(ArgError(
                    "usage: --tail cannot be used with --head".to_string(),
                ));
            }
            config.tail = Some(parse_limit(value, flag)?);
        }
        _ => unreachable!("unexpected flag"),
    }

    Ok(())
}

fn parse_limit(value: &str, flag: &str) -> Result<usize, ArgError> {
    value
        .parse::<usize>()
        .map_err(|_| ArgError(format!("usage: invalid {flag} value '{value}'")))
}

enum InputReader {
    Stdin(io::StdinLock<'static>),
    File(BufReader<File>),
}

impl io::Read for InputReader {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        match self {
            InputReader::Stdin(reader) => reader.read(buf),
            InputReader::File(reader) => reader.read(buf),
        }
    }
}

impl BufRead for InputReader {
    fn fill_buf(&mut self) -> io::Result<&[u8]> {
        match self {
            InputReader::Stdin(reader) => reader.fill_buf(),
            InputReader::File(reader) => reader.fill_buf(),
        }
    }

    fn consume(&mut self, amt: usize) {
        match self {
            InputReader::Stdin(reader) => reader.consume(amt),
            InputReader::File(reader) => reader.consume(amt),
        }
    }

    fn read_until(&mut self, byte: u8, buf: &mut Vec<u8>) -> io::Result<usize> {
        match self {
            InputReader::Stdin(reader) => reader.read_until(byte, buf),
            InputReader::File(reader) => reader.read_until(byte, buf),
        }
    }

    fn read_line(&mut self, buf: &mut String) -> io::Result<usize> {
        match self {
            InputReader::Stdin(reader) => reader.read_line(buf),
            InputReader::File(reader) => reader.read_line(buf),
        }
    }
}

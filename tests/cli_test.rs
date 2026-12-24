use std::fmt::Write as FmtWrite;
use std::io::Write;
use std::path::PathBuf;
use std::process::{self, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

static COUNTER: AtomicU64 = AtomicU64::new(0);

/// Returns a temp path no other test, or concurrent test run, will use.
fn unique_temp_path() -> PathBuf {
    let pid = u128::from(process::id()); // 32 bits on all tier-1 platforms
    let n = u128::from(COUNTER.fetch_add(1, Ordering::Relaxed));
    std::env::temp_dir().join(format!("histutils_test_{}", (pid << 96) | n))
}

/// Helper struct for creating temporary test files that are automatically cleaned up
struct TempFile {
    path: PathBuf,
}

impl TempFile {
    /// Creates a new temporary file with the given content
    fn with_content(content: &str) -> Self {
        let temp_file = unique_temp_path();
        std::fs::write(&temp_file, content).expect("failed to write temp file");

        Self { path: temp_file }
    }

    /// Creates a new temporary file with the given raw bytes
    fn with_bytes(bytes: &[u8]) -> Self {
        let temp_file = unique_temp_path();
        std::fs::write(&temp_file, bytes).expect("failed to write temp file");

        Self { path: temp_file }
    }

    /// Gets the path as a string slice
    fn path_str(&self) -> &str {
        self.path
            .to_str()
            .expect("temp file path is not valid UTF-8")
    }
}

impl Drop for TempFile {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.path);
    }
}

/// Temporary directory that is removed with its contents on drop.
struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new() -> Self {
        let path = unique_temp_path();
        std::fs::create_dir(&path).expect("failed to create temp dir");
        Self { path }
    }

    fn file(&self, name: &str) -> String {
        self.path
            .join(name)
            .to_str()
            .expect("temp dir path is not valid UTF-8")
            .to_string()
    }

    fn entries(&self) -> Vec<String> {
        let mut names: Vec<String> = std::fs::read_dir(&self.path)
            .expect("failed to read temp dir")
            .map(|entry| {
                entry
                    .expect("failed to read dir entry")
                    .file_name()
                    .to_string_lossy()
                    .into_owned()
            })
            .collect();
        names.sort();
        names
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.path);
    }
}

fn get_bin() -> &'static str {
    env!("CARGO_BIN_EXE_histutils")
}

fn histutils(args: &[&str]) -> std::process::Output {
    Command::new(get_bin())
        .args(args)
        .output()
        .expect("failed to run process")
}

fn histutils_with_stdin(args: &[&str], stdin_content: &[u8]) -> std::process::Output {
    let mut child = Command::new(get_bin())
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("failed to spawn process");

    {
        let stdin = child.stdin.as_mut().expect("failed to open stdin");
        stdin
            .write_all(stdin_content)
            .expect("failed to write to stdin");
    }

    child.wait_with_output().expect("failed to wait on child")
}

/// Returns the contents of a test data file.
fn test_data(name: &str) -> &'static [u8] {
    match name {
        "fish_common_history" => include_bytes!("data/fish_common_history"),
        "fish_paths_history" => include_bytes!("data/fish_paths_history"),
        "sh_history" => include_bytes!("data/sh_history"),
        "zsh_bad_history" => include_bytes!("data/zsh_bad_history"),
        "zsh_common_history" => include_bytes!("data/zsh_common_history"),
        "zsh_duration_history" => include_bytes!("data/zsh_duration_history"),
        _ => panic!("unknown test data file: {name}"),
    }
}

/// Returns the contents of a UTF-8 test data file as a string.
fn test_data_str(name: &str) -> &'static str {
    std::str::from_utf8(test_data(name)).expect("test data is not valid UTF-8")
}

/// Writes the specified test data to a temporary file and returns the path.
fn test_data_file(name: &str) -> String {
    let temp_file = unique_temp_path();
    std::fs::write(&temp_file, test_data(name)).expect("failed to write temp file");
    temp_file
        .to_str()
        .expect("temp file path is not valid UTF-8")
        .to_string()
}

#[test]
fn prints_help() {
    let output = histutils(&["--help"]);

    assert!(output.status.success());
    let stdout = String::from_utf8_lossy(&output.stdout);
    let expected_output = "usage: histutils [--output FILE] [--output-format FORMAT] [--head N] [--tail N] [--count] [--fix] [--help] [--version] [FILE...]\n";
    assert_eq!(stdout, expected_output);
}

#[test]
fn repeated_help_is_idempotent() {
    let output = histutils(&["--help", "--help"]);

    assert!(output.status.success());
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.starts_with("usage: histutils"));
}

#[test]
fn repeated_version_is_idempotent() {
    let output = histutils(&["--version", "-V"]);

    assert!(output.status.success());
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.starts_with("histutils "));
}

#[test]
fn help_and_version_conflict() {
    let output = histutils(&["--help", "--version"]);

    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(
        stderr,
        "usage: --help and --version are mutually exclusive\n"
    );

    let output = histutils(&["--version", "--help"]);

    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(
        stderr,
        "usage: --help and --version are mutually exclusive\n"
    );
}

#[test]
fn prints_version() {
    let output = histutils(&["--version"]);

    assert!(output.status.success());
    let stdout = String::from_utf8_lossy(&output.stdout);

    let expected_version = env!("CARGO_PKG_VERSION");
    let expected_output = format!("histutils {expected_version}\n");
    assert_eq!(stdout, expected_output);
}

#[test]
fn bad_format() {
    let output = histutils(&["--output-format", "foo"]);

    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(stderr, "usage: unknown --output-format=foo\n");
}

#[test]
fn output_format_requires_value() {
    let output = histutils(&["--output-format"]);

    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(stderr, "--output-format requires a value\n");
}

#[test]
fn bad_format_equals() {
    let output = histutils(&["--output-format=foo"]);

    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(stderr, "usage: unknown --output-format=foo\n");
}

#[test]
fn output_requires_value() {
    let output = histutils(&["--output"]);

    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(stderr, "--output requires a value\n");
}

#[test]
fn output_format_equals() {
    let temp_file = TempFile::with_content("echo hello\n");
    let output = histutils(&["--output-format=sh", temp_file.path_str()]);

    assert!(output.status.success());
    let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");
    assert_eq!(stdout, "echo hello\n");
}

#[test]
fn broken_pipe_exits_success() {
    // Enough entries to overflow the pipe buffer once the reader is gone.
    let mut input_str = String::new();
    for i in 1..=10_000 {
        writeln!(input_str, ": {}:0;echo command_{}", 1_000_000_000 + i, i).unwrap();
    }
    let temp_file = TempFile::with_content(&input_str);

    let mut child = Command::new(get_bin())
        .arg(temp_file.path_str())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("failed to spawn process");

    // Close the read end of the pipe without consuming any output.
    drop(child.stdout.take());

    let output = child.wait_with_output().expect("failed to wait on child");
    assert!(output.status.success());
    assert_eq!(output.stderr, b"");
}

#[test]
fn broken_pipe_still_writes_other_outputs() {
    let mut input_str = String::new();
    for i in 1..=10_000 {
        writeln!(input_str, ": {}:0;echo command_{}", 1_000_000_000 + i, i).unwrap();
    }
    let temp_file = TempFile::with_content(&input_str);
    let out_file = TempFile::with_content("");

    let mut child = Command::new(get_bin())
        .args([
            "--output",
            "-",
            "--output",
            out_file.path_str(),
            temp_file.path_str(),
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("failed to spawn process");

    // Close stdout's read end; the file output must still be written fully.
    drop(child.stdout.take());

    let output = child.wait_with_output().expect("failed to wait on child");
    assert!(output.status.success());
    let written = std::fs::read_to_string(&out_file.path).expect("failed to read output file");
    assert_eq!(written.lines().count(), 10_000);
}

#[test]
fn missing_input_file_reports_path() {
    let output = histutils(&["/nonexistent/histutils-test-input"]);

    assert!(!output.status.success());
    assert_eq!(output.stdout, b"");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(
        stderr,
        "/nonexistent/histutils-test-input: No such file or directory (os error 2)\n"
    );
}

#[test]
fn unwritable_output_file_reports_path() {
    let input_file = TempFile::with_content(": 123:0;echo hello\n");

    let output = histutils(&[
        "--output",
        "/nonexistent/histutils-test-output",
        input_file.path_str(),
    ]);

    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(
        stderr,
        "/nonexistent/histutils-test-output: No such file or directory (os error 2)\n"
    );
}

#[test]
fn output_equals() {
    let input_str = ": 123:0;echo hello\n";
    let input_file = TempFile::with_content(input_str);
    let output_file = TempFile::with_content("");

    let output = histutils(&[
        &format!("--output={}", output_file.path_str()),
        input_file.path_str(),
    ]);

    assert!(output.status.success());
    assert_eq!(output.stdout, b"");
    let output_str =
        std::fs::read_to_string(&output_file.path).expect("failed to read output file");
    assert_eq!(output_str, input_str);
}

#[test]
fn unknown_long_flag_errors() {
    let output = histutils(&["--bogus"]);

    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(stderr, "usage: unknown option '--bogus'\n");
}

#[test]
fn unknown_short_flag_errors() {
    let output = histutils(&["-x"]);

    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(stderr, "usage: unknown option '-x'\n");
}

#[test]
fn bare_dash_is_still_stdin() {
    let output = histutils_with_stdin(&["--count", "-"], b"echo hello\n");

    assert!(output.status.success());
    assert_eq!(String::from_utf8_lossy(&output.stdout).trim(), "1");
}

#[test]
fn repeated_bare_dash_reads_stdin_once() {
    let output = histutils_with_stdin(&["--count", "-", "-"], b"echo hello\n");

    assert!(output.status.success());
    assert_eq!(String::from_utf8_lossy(&output.stdout).trim(), "1");
}

#[test]
fn double_dash_ends_options() {
    let dir = std::env::temp_dir().join(format!(
        "histutils_test_dashdir_{}_{}",
        process::id(),
        COUNTER.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::create_dir_all(&dir).expect("failed to create dir");
    let file = dir.join("-dashed-history");
    std::fs::write(&file, ": 123:0;echo hello\n").expect("failed to write file");

    let output = Command::new(get_bin())
        .current_dir(&dir)
        .args(["--output-format", "sh", "--", "-dashed-history"])
        .output()
        .expect("failed to run process");

    let _ = std::fs::remove_file(&file);
    let _ = std::fs::remove_dir(&dir);

    assert!(output.status.success());
    assert_eq!(String::from_utf8_lossy(&output.stdout), "echo hello\n");
}

#[test]
fn head_limits_output() {
    let temp_file = TempFile::with_content("echo one\necho two\necho three\n");
    let output = histutils(&["--output-format=sh", "--head", "2", temp_file.path_str()]);

    assert!(output.status.success());
    let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");
    assert_eq!(stdout, "echo one\necho two\n");
}

#[test]
fn tail_limits_output() {
    let temp_file = TempFile::with_content("echo one\necho two\necho three\n");
    let output = histutils(&["--output-format=sh", "--tail", "2", temp_file.path_str()]);

    assert!(output.status.success());
    let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");
    assert_eq!(stdout, "echo two\necho three\n");
}

#[test]
fn head_with_count_limits_entries() {
    let temp_file = TempFile::with_content("echo one\necho two\necho three\n");
    let output = histutils(&["--count", "--head", "2", temp_file.path_str()]);

    assert!(output.status.success());
    let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");
    assert_eq!(stdout, "2\n");
}

#[test]
fn head_and_tail_conflict() {
    let output = histutils(&["--head", "2", "--tail", "2", "-"]);

    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(stderr, "usage: --tail cannot be used with --head\n");
}

#[test]
fn invalid_head_value() {
    let output = histutils(&["--head", "abc", "-"]);

    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(stderr, "usage: invalid --head value 'abc'\n");
}

#[test]
fn invalid_tail_value() {
    let output = histutils(&["--tail", "abc", "-"]);

    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(stderr, "usage: invalid --tail value 'abc'\n");
}

#[test]
fn count_stdin() {
    let output = histutils_with_stdin(&["--count"], b"foo\nbar\nbaz\n");

    assert!(output.status.success());
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert_eq!(stdout.trim(), "3");
}

#[test]
fn normalizes_crlf_history_inputs() {
    let cases: &[(&[u8], &[u8])] = &[
        (b"echo sh\r\n", b"echo sh\n"),
        (b"echo one\\\r\necho two\r\n", b"echo one\\\necho two\n"),
        (b": 10:0;echo zsh\r\n", b": 10:0;echo zsh\n"),
        (
            b"- cmd: echo fish\r\n  when: 10\r\n  paths:\r\n    - /tmp\r\n",
            b"- cmd: echo fish\n  when: 10\n  paths:\n    - /tmp\n",
        ),
    ];

    for (input, expected) in cases {
        let output = histutils_with_stdin(&[], input);
        assert!(output.status.success());
        assert_eq!(&output.stdout, expected);
    }
}

#[test]
fn autodetection_uses_meaningful_records() {
    let empty = TempFile::with_content(" \n\t\n");
    let sh = TempFile::with_content(": echo ordinary colon command\n");
    let output = histutils(&[empty.path_str(), sh.path_str()]);
    assert!(output.status.success());
    assert_eq!(output.stdout, b": echo ordinary colon command\n");

    let fish = TempFile::with_content("# fish history file\n\n- cmd: echo fish\n  when: 1\n");
    let output = histutils(&[fish.path_str()]);
    assert!(output.status.success());
    assert_eq!(output.stdout, b"- cmd: echo fish\n  when: 1\n");

    let long_preamble = "# preamble\n".repeat(1_000) + "- cmd: beyond buffer\n  when: 2\n";
    let fish = TempFile::with_content(&long_preamble);
    let output = histutils(&[fish.path_str()]);
    assert!(output.status.success());
    assert_eq!(output.stdout, b"- cmd: beyond buffer\n  when: 2\n");
}

#[test]
fn empty_input_defaults_to_empty_sh_output() {
    let output = histutils_with_stdin(&[], b" \n\t\n");
    assert!(output.status.success());
    assert_eq!(output.stdout, b"");
}

#[test]
fn comment_only_input_contributes_sh_format() {
    let comments = TempFile::with_content("# sh comment\n");
    let fish = TempFile::with_content("- cmd: echo fish\n  when: 1\n");
    let output = histutils(&[comments.path_str(), fish.path_str()]);

    assert!(!output.status.success());
    assert_eq!(
        output.stderr,
        b"usage: --output-format= required when multiple input formats are given\n"
    );
}

#[test]
fn writes_to_output_file() {
    let input_str = ": 123:0;echo hello\n";
    let input_file = TempFile::with_content(input_str);
    let output_file = TempFile::with_content("");

    let output = histutils(&["--output", output_file.path_str(), input_file.path_str()]);

    assert!(output.status.success());
    assert_eq!(output.stdout, b"");

    let output_str =
        std::fs::read_to_string(&output_file.path).expect("failed to read output file");
    assert_eq!(output_str, input_str);
}

#[test]
fn count_specified_multiple_times() {
    let output = histutils(&["--count", "--count"]);

    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(stderr, "usage: --count specified multiple times\n");
}

#[test]
fn output_format_specified_multiple_times() {
    let output = histutils(&["--output-format=fish", "--output-format=sh"]);

    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(stderr, "usage: --output-format specified multiple times\n");
}

#[test]
fn overwrites_existing_output_file() {
    let input_str = ": 123:0;echo hello\n";
    let input_file = TempFile::with_content(input_str);
    let output_file = TempFile::with_content("initial contents\n");

    let output = histutils(&["--output", output_file.path_str(), input_file.path_str()]);

    assert!(output.status.success());
    assert_eq!(output.stdout, b"");

    let output_str =
        std::fs::read_to_string(&output_file.path).expect("failed to read output file");
    assert_eq!(output_str, input_str);
}

#[test]
fn writes_to_multiple_output_files() {
    let input_str = ": 123:0;echo hello\n";
    let input_file = TempFile::with_content(input_str);
    let output_file1 = TempFile::with_content("");
    let output_file2 = TempFile::with_content("");

    let output = histutils(&[
        "--output",
        output_file1.path_str(),
        "--output",
        output_file2.path_str(),
        input_file.path_str(),
    ]);

    assert!(output.status.success());
    assert_eq!(output.stdout, b"");

    let output_str1 =
        std::fs::read_to_string(&output_file1.path).expect("failed to read output file");
    let output_str2 =
        std::fs::read_to_string(&output_file2.path).expect("failed to read output file");
    assert_eq!(output_str1, input_str);
    assert_eq!(output_str2, input_str);
}

#[test]
fn writes_to_stdout_and_file() {
    let input_str = ": 123:0;echo hello\n";
    let input_file = TempFile::with_content(input_str);
    let output_file = TempFile::with_content("");

    let output = histutils(&[
        "--output",
        "-",
        "--output",
        output_file.path_str(),
        input_file.path_str(),
    ]);

    assert!(output.status.success());
    let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");
    assert_eq!(stdout, input_str);
    let file_output =
        std::fs::read_to_string(&output_file.path).expect("failed to read output file");
    assert_eq!(file_output, input_str);
}

#[test]
fn output_file_is_replaced_without_leftovers() {
    let dir = TempDir::new();
    let input = dir.file("input");
    let out = dir.file("out");
    std::fs::write(&input, ": 123:0;echo hello\n").unwrap();
    std::fs::write(&out, "old contents\n").unwrap();

    let output = histutils(&["--output", &out, &input]);

    assert!(output.status.success());
    assert_eq!(
        std::fs::read_to_string(&out).unwrap(),
        ": 123:0;echo hello\n"
    );
    assert_eq!(dir.entries(), ["input", "out"]);
}

#[test]
fn same_file_input_output_round_trips() {
    let input_str = ": 123:0;echo one\n: 124:3;echo two \\\n  continued\n";
    let temp_file = TempFile::with_content(input_str);

    let output = histutils(&["--output", temp_file.path_str(), temp_file.path_str()]);

    assert!(output.status.success());
    assert_eq!(std::fs::read_to_string(&temp_file.path).unwrap(), input_str);
}

#[test]
fn output_through_symlink_keeps_link() {
    let dir = TempDir::new();
    let input = dir.file("input");
    let real = dir.file("real");
    let link = dir.file("link");
    std::fs::write(&input, ": 123:0;echo hello\n").unwrap();
    std::fs::write(&real, "old contents\n").unwrap();
    std::os::unix::fs::symlink(&real, &link).unwrap();

    let output = histutils(&["--output", &link, &input]);

    assert!(output.status.success());
    assert!(
        std::fs::symlink_metadata(&link)
            .unwrap()
            .file_type()
            .is_symlink()
    );
    assert_eq!(
        std::fs::read_to_string(&real).unwrap(),
        ": 123:0;echo hello\n"
    );
}

#[test]
fn output_preserves_existing_file_mode() {
    use std::os::unix::fs::PermissionsExt;

    let dir = TempDir::new();
    let input = dir.file("input");
    let out = dir.file("out");
    std::fs::write(&input, ": 123:0;echo hello\n").unwrap();
    std::fs::write(&out, "").unwrap();
    std::fs::set_permissions(&out, std::fs::Permissions::from_mode(0o640)).unwrap();

    let output = histutils(&["--output", &out, &input]);

    assert!(output.status.success());
    let mode = std::fs::metadata(&out).unwrap().permissions().mode();
    assert_eq!(mode & 0o777, 0o640);
}

#[test]
fn new_output_file_is_private() {
    use std::os::unix::fs::PermissionsExt;

    let dir = TempDir::new();
    let input = dir.file("input");
    let out = dir.file("out");
    std::fs::write(&input, ": 123:0;echo hello\n").unwrap();

    let output = histutils(&["--output", &out, &input]);

    assert!(output.status.success());
    let mode = std::fs::metadata(&out).unwrap().permissions().mode();
    assert_eq!(mode & 0o777, 0o600);
}

#[test]
fn output_to_dev_null() {
    let input_file = TempFile::with_content(": 123:0;echo hello\n");

    let output = histutils(&["--output", "/dev/null", input_file.path_str()]);

    assert!(output.status.success());
    assert_eq!(output.stderr, b"");
}

#[test]
fn unwritable_output_directory_keeps_original() {
    use std::os::unix::fs::PermissionsExt;

    let dir = TempDir::new();
    let input = TempFile::with_content(": 123:0;echo hello\n");
    let out = dir.file("out");
    std::fs::write(&out, "original\n").unwrap();
    std::fs::set_permissions(&dir.path, std::fs::Permissions::from_mode(0o555)).unwrap();
    // Root ignores directory permissions, so there is nothing to test.
    let writable = std::fs::write(dir.file("probe"), "").is_ok();

    let output = histutils(&["--output", &out, input.path_str()]);

    std::fs::set_permissions(&dir.path, std::fs::Permissions::from_mode(0o755)).unwrap();
    if writable {
        return;
    }
    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.starts_with(&format!("{out}: ")), "got {stderr}");
    assert_eq!(std::fs::read_to_string(&out).unwrap(), "original\n");
    assert_eq!(dir.entries(), ["out"]);
}

#[test]
fn concurrent_writers_never_interleave() {
    let dir = TempDir::new();
    let out = dir.file("out");
    let inputs: Vec<String> = (0..8)
        .map(|writer| {
            let mut content = String::new();
            for i in 0..20_000 {
                writeln!(
                    content,
                    ": {}:{};echo writer {writer} command {i}",
                    1_000_000_000 + i,
                    writer
                )
                .unwrap();
            }
            content
        })
        .collect();
    let paths: Vec<String> = inputs
        .iter()
        .enumerate()
        .map(|(writer, content)| {
            let path = dir.file(&format!("input{writer}"));
            std::fs::write(&path, content).unwrap();
            path
        })
        .collect();

    let children: Vec<_> = paths
        .iter()
        .map(|path| {
            Command::new(get_bin())
                .args(["--output", &out, path])
                .stderr(Stdio::piped())
                .spawn()
                .expect("failed to spawn process")
        })
        .collect();
    for child in children {
        let output = child.wait_with_output().expect("failed to wait on child");
        assert!(output.status.success(), "{output:?}");
    }

    let written = std::fs::read_to_string(&out).unwrap();
    assert!(
        inputs.contains(&written),
        "output is not exactly one writer's history"
    );
    let mut expected: Vec<String> = (0..8).map(|writer| format!("input{writer}")).collect();
    expected.push("out".to_string());
    assert_eq!(dir.entries(), expected);
}

#[test]
fn sh_invalid_utf8_handling() {
    let output = histutils_with_stdin(&["--count"], b"echo hello\xFF\nok\n");

    assert!(output.status.success());
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert_eq!(stdout.trim(), "2");

    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(stderr, ":1: invalid UTF-8\necho hello\u{FFFD}\n");
}

#[test]
fn count_empty_stdin() {
    let output = histutils_with_stdin(&["--count"], b"");

    assert!(output.status.success());
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert_eq!(stdout.trim(), "0");
}

#[test]
fn count_empty_file() {
    let temp_file = TempFile::with_content("");

    let output = histutils(&["--count", temp_file.path_str()]);

    assert!(output.status.success());
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert_eq!(stdout.trim(), "0");
}

#[test]
fn flag_after_input_path() {
    let temp_file = TempFile::with_content(": 1:0;echo hello\n");

    let output = histutils(&[temp_file.path_str(), "--output-format", "sh"]);

    assert!(output.status.success());
    let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");
    assert_eq!(stdout, "echo hello\n");
}

#[test]
fn flag_between_input_paths() {
    let temp_file1 = TempFile::with_content(": 1:0;echo one\n");
    let temp_file2 = TempFile::with_content(": 2:0;echo two\n");

    let output = histutils(&[temp_file1.path_str(), "--count", temp_file2.path_str()]);

    assert!(output.status.success());
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert_eq!(stdout.trim(), "2");
}

mod sh {
    use super::*;

    #[test]
    fn reads_sh_history() {
        let data_file = test_data_file("sh_history");

        let output = histutils(&["--count", &data_file]);

        assert!(output.status.success());
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert_eq!(stdout.trim(), "12");
    }

    #[test]
    fn lossy_zsh_to_sh() {
        let input_data = test_data_file("zsh_common_history");
        let expected_output_str = test_data_str("sh_history");

        let output = histutils(&["--output-format", "sh", &input_data]);
        let actual_output_str =
            String::from_utf8(output.stdout).expect("failed to convert to string");

        assert!(output.status.success());
        assert_eq!(actual_output_str, expected_output_str);
    }

    #[test]
    fn detect_output_format_sh() {
        let temp_file = TempFile::with_content("echo hello\n");

        let output = histutils(&[temp_file.path_str()]);

        assert!(output.status.success());
        let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");
        assert_eq!(stdout, "echo hello\n");
    }

    #[test]
    fn preserves_commands_with_tabs() {
        let output = histutils_with_stdin(&["--count"], b"echo hello\n\t\t\nworld\n");

        assert!(output.status.success());
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert_eq!(stdout.trim(), "2");
        // Tabs-only line should be skipped as blank
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(stderr, ":2: skipping blank command\n\t\t\n");
    }

    #[test]
    fn preserves_timestampless_entries() {
        let temp_file1 = TempFile::with_content("echo hello\n");
        let temp_file2 = TempFile::with_content("echo hello\n");

        let output = histutils(&[
            "--output-format",
            "sh",
            temp_file1.path_str(),
            temp_file2.path_str(),
        ]);

        assert!(output.status.success());
        let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");
        assert_eq!(stdout, "echo hello\necho hello\n");
    }

    #[test]
    fn roundtrip_sh_history() {
        let data_file = test_data_file("sh_history");
        let input_str = test_data_str("sh_history");

        let output = histutils(&["--output-format", "sh", &data_file]);
        let output_str = String::from_utf8(output.stdout).expect("failed to convert to string");

        assert!(output.status.success());
        assert_eq!(output_str, input_str);
    }

    #[test]
    fn roundtrip_sh_fish_replacement_char() {
        let data_file = test_data_file("sh_history");

        let fish_output = histutils(&["--output-format", "fish", &data_file]);
        assert!(fish_output.status.success());
        let fish_str = String::from_utf8(fish_output.stdout).expect("failed to convert to string");
        assert!(fish_str.contains("cmd: echo �"));

        let sh_output = histutils_with_stdin(&["--output-format", "sh"], fish_str.as_bytes());
        assert!(sh_output.status.success());
        let sh_str = String::from_utf8(sh_output.stdout).expect("failed to convert to string");
        assert!(sh_str.contains("echo �"));
    }

    #[test]
    fn detect_output_format_sh_multiple() {
        let temp_file1 = TempFile::with_content("echo foo\n");
        let temp_file2 = TempFile::with_content("echo bar\n");
        let temp_file3 = TempFile::with_content("echo baz\n");

        let output = histutils(&[
            temp_file1.path_str(),
            temp_file2.path_str(),
            temp_file3.path_str(),
        ]);

        assert!(output.status.success());
        let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");
        assert_eq!(stdout, "echo foo\necho bar\necho baz\n");
    }

    #[test]
    fn preserves_duplicate_commands_sh_format() {
        let temp_file1 = TempFile::with_content("echo foo\necho foo\necho bar\n");
        let temp_file2 = TempFile::with_content("echo bar\necho baz\n");

        let output = histutils(&[
            "--output-format",
            "sh",
            temp_file1.path_str(),
            temp_file2.path_str(),
        ]);

        assert!(output.status.success());
        let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");
        assert_eq!(stdout, "echo foo\necho foo\necho bar\necho bar\necho baz\n");
    }

    #[test]
    fn skips_blank_commands() {
        let output = histutils_with_stdin(&["--count"], b"echo hello\n   \nworld\n");

        assert!(output.status.success());
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert_eq!(stdout.trim(), "2");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(stderr, ":2: skipping blank command\n   \n");
    }

    #[test]
    fn invalid_utf8_file_handling() {
        let temp_file = TempFile::with_bytes(b"echo hello\xFF\nok\n");
        let temp_path = temp_file.path_str();
        let output = histutils(&["--count", temp_path]);

        assert!(output.status.success());
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert_eq!(stdout.trim(), "2");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            stderr,
            format!("{temp_path}:1: invalid UTF-8\necho hello\u{FFFD}\n"),
        );
    }

    #[test]
    fn skips_blank_commands_with_path() {
        let temp_file = TempFile::with_content("echo hello\n   \nworld\n");
        let temp_path = temp_file.path_str();
        let output = histutils(&["--count", temp_path]);

        assert!(output.status.success());
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert_eq!(stdout.trim(), "2");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            stderr,
            format!("{temp_path}:2: skipping blank command\n   \n")
        );
    }

    #[test]
    fn sh_null_byte_warning() {
        let temp_file = TempFile::with_bytes(b"echo\x00test\n");
        let temp_path = temp_file.path_str();

        let output = histutils(&["--output-format", "sh", temp_path]);

        assert!(output.status.success());
        let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");
        assert_eq!(stdout, "echo�test\n");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            stderr,
            format!("{temp_path}:1: invalid null byte\necho\0test\n")
        );
    }

    #[test]
    fn truncates_long_command() {
        let long_command: String = "1".repeat(2000);
        let temp_file = TempFile::with_content(&format!("{long_command}\n"));
        let temp_path = temp_file.path_str();

        let output = histutils(&["--output-format", "sh", temp_path]);

        assert!(output.status.success());
        let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");
        let expected_output = "1".repeat(1024) + "\n";
        assert_eq!(stdout, expected_output);
        assert_eq!(stdout.len(), 1025);

        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains("command truncated from 2000 bytes to 1024 bytes"));
    }

    #[test]
    fn trailing_backslash_command_survives_roundtrip() {
        // `echo foo\` followed by `echo bar` must stay two entries when
        // written as sh and read back.
        let fish_input = b"- cmd: echo foo\\\\\n  when: 100\n- cmd: echo bar\n  when: 200\n";

        let sh_output = histutils_with_stdin(&["--output-format", "sh"], fish_input);
        assert!(sh_output.status.success());
        let sh_str = String::from_utf8(sh_output.stdout).expect("failed to convert to string");
        assert_eq!(sh_str, "echo foo\\ \necho bar\n");

        let count = histutils_with_stdin(&["--count"], sh_str.as_bytes());
        assert!(count.status.success());
        assert_eq!(String::from_utf8_lossy(&count.stdout).trim(), "2");
    }

    #[test]
    fn lone_backslash_command_survives_roundtrip() {
        let fish_input = b"- cmd: \\\\\n  when: 100\n- cmd: echo bar\n  when: 200\n";

        let sh_output = histutils_with_stdin(&["--output-format", "sh"], fish_input);
        assert!(sh_output.status.success());
        let sh_str = String::from_utf8(sh_output.stdout).expect("failed to convert to string");
        assert_eq!(sh_str, "\\ \necho bar\n");

        let count = histutils_with_stdin(&["--count"], sh_str.as_bytes());
        assert!(count.status.success());
        assert_eq!(String::from_utf8_lossy(&count.stdout).trim(), "2");
    }

    #[test]
    fn truncated_trailing_backslash_survives_roundtrip() {
        // Truncation at 1024 bytes can land exactly on a backslash; the
        // written entry must not absorb the following command on re-read.
        let mut input = "a".repeat(1023);
        input.push('\\');
        input.push_str(&"b".repeat(100));
        input.push_str("\necho next\n");

        let sh_output = histutils_with_stdin(&["--output-format", "sh"], input.as_bytes());
        assert!(sh_output.status.success());
        let sh_str = String::from_utf8(sh_output.stdout).expect("failed to convert to string");

        let count = histutils_with_stdin(&["--count"], sh_str.as_bytes());
        assert!(count.status.success());
        assert_eq!(String::from_utf8_lossy(&count.stdout).trim(), "2");
    }
}

mod zsh {
    use super::*;

    #[test]
    fn count_zsh_history() {
        let data_file = test_data_file("zsh_common_history");

        let output = histutils(&["--count", &data_file]);

        assert!(output.status.success());
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert_eq!(stdout.trim(), "12");
    }

    #[test]
    fn zsh_invalid_utf8_handling() {
        let output = histutils_with_stdin(&["--count"], b": 123:0;echo hello\xFF\n: 124:0;ok\n");

        assert!(output.status.success());
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert_eq!(stdout.trim(), "2");

        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(stderr, ":1: invalid UTF-8\n: 123:0;echo hello\u{FFFD}\n");
    }

    #[test]
    fn zsh_invalid_utf8_file_handling() {
        let temp_file = TempFile::with_bytes(b": 123:0;echo \xFF\n: 124:0;ok\n");
        let temp_path = temp_file.path_str();
        let output = histutils(&["--count", temp_path]);

        assert!(output.status.success());
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert_eq!(stdout.trim(), "2");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            stderr,
            format!("{temp_path}:1: invalid UTF-8\n: 123:0;echo \u{FFFD}\n")
        );
    }

    #[test]
    fn zsh_bad_history_strip_null_byte() {
        let temp_file = TempFile::with_bytes(b": 1000000000:0;\0echo ok\n");
        let temp_path = temp_file.path_str();
        let output = histutils(&["--output-format", "zsh-extended", temp_path]);

        assert!(output.status.success());
        let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");
        assert_eq!(stdout, ": 1000000000:0;�echo ok\n");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            stderr,
            format!("{temp_path}:1: invalid null byte\n: 1000000000:0;\0echo ok\n")
        );
    }

    #[test]
    fn sh_to_zsh_alias_sets_timestamp() {
        let data_file = test_data_file("sh_history");
        let output = histutils(&["--output-format", "zsh", &data_file]);
        assert!(output.status.success());
        let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");
        assert_eq!(stdout.matches(": ").count(), 13);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            stderr,
            "warning: setting timestamp on entries without one; duplicates may be merged\n"
        );
    }

    #[test]
    fn merges_entries_with_duration_preference() {
        // Test that when merging duplicate entries, non-zero duration is preferred
        // regardless of which file it comes from

        let temp_file1 = TempFile::with_content(": 1000:5;echo hello\n: 2000:0;echo world\n");
        let temp_file2 = TempFile::with_content(": 1000:0;echo hello\n: 2000:3;echo world\n");

        let output = histutils(&[
            "--output-format",
            "zsh-extended",
            temp_file1.path_str(),
            temp_file2.path_str(),
        ]);

        assert!(output.status.success());
        let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");

        // Should deduplicate and keep the entry with non-zero duration from first file
        // and from second file, with entries sorted by timestamp
        let expected_output = ": 1000:5;echo hello\n: 2000:3;echo world\n";
        assert_eq!(stdout, expected_output);
    }

    #[test]
    fn lossless_fish_to_zsh() {
        let input_data = test_data_file("fish_common_history");
        let expected_output_str = test_data_str("zsh_common_history");

        let output = histutils(&["--output-format", "zsh-extended", &input_data]);
        let actual_output_str =
            String::from_utf8(output.stdout).expect("failed to convert to string");

        assert!(output.status.success());
        assert_eq!(actual_output_str, expected_output_str);
    }

    #[test]
    fn roundtrip_zsh_common_history() {
        let data_file = test_data_file("zsh_common_history");
        let input_str = test_data_str("zsh_common_history");

        let output = histutils(&["--output-format", "zsh-extended", &data_file]);
        let output_str = String::from_utf8(output.stdout).expect("failed to convert to string");

        assert!(output.status.success());
        assert_eq!(output_str, input_str);
    }

    #[test]
    fn roundtrip_zsh_fish_replacement_char() {
        let data_file = test_data_file("zsh_common_history");

        let fish_output = histutils(&["--output-format", "fish", &data_file]);
        assert!(fish_output.status.success());
        let fish_str = String::from_utf8(fish_output.stdout).expect("failed to convert to string");
        assert!(fish_str.contains("- cmd: echo �"));

        let zsh_output =
            histutils_with_stdin(&["--output-format", "zsh-extended"], fish_str.as_bytes());
        assert!(zsh_output.status.success());
        let zsh_str = String::from_utf8(zsh_output.stdout).expect("failed to convert to string");
        assert!(zsh_str.contains(": 1700000012:0;echo �"));
    }

    #[test]
    fn roundtrip_zsh_duration_history() {
        let data_file = test_data_file("zsh_duration_history");
        let input_str = test_data_str("zsh_duration_history");

        let output = histutils(&["--output-format", "zsh-extended", &data_file]);
        let output_str = String::from_utf8(output.stdout).expect("failed to convert to string");

        assert!(output.status.success());
        assert_eq!(output_str, input_str);
    }

    #[test]
    fn zsh_bad_history_count() {
        let data_file = test_data_file("zsh_bad_history");

        let output = histutils(&["--count", &data_file]);

        assert!(output.status.success());
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert_eq!(stdout.trim(), "1");
    }

    #[test]
    fn zsh_bad_history_to_zsh() {
        let data_file = test_data_file("zsh_bad_history");

        let output = histutils(&["--output-format", "zsh-extended", &data_file]);

        assert!(output.status.success());
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert_eq!(stdout, ": 100:1;ok\n");
    }

    #[test]
    fn zsh_bad_extended_headers() {
        let content = b": 123;0;cmd\n: :0;cmd\n: 1:0cmd\n: 1:;cmd\n";
        let temp_file = TempFile::with_bytes(content);
        let temp_path = temp_file.path_str();
        let output = histutils(&["--count", temp_path]);

        assert!(output.status.success());
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert_eq!(stdout.trim(), "0");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            stderr,
            format!(
                "{temp_path}:1: bad zsh extended header\n: 123;0;cmd\n{temp_path}:2: bad zsh extended header\n: :0;cmd\n{temp_path}:3: bad zsh extended header\n: 1:0cmd\n{temp_path}:4: bad zsh extended header\n: 1:;cmd\n"
            )
        );
    }

    #[test]
    fn zsh_skips_blank_commands_with_path() {
        let temp_file = TempFile::with_content(": 1:0;echo hello\n: 2:0;\t\t\n: 3:0;world\n");
        let temp_path = temp_file.path_str();
        let output = histutils(&["--count", temp_path]);

        assert!(output.status.success());
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert_eq!(stdout.trim(), "2");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            stderr,
            format!("{temp_path}:2: skipping blank command\n: 2:0;\t\t\n")
        );
    }

    #[test]
    fn detect_output_format_zsh() {
        let temp_file = TempFile::with_content(": 123:0;echo hello\n");

        let output = histutils(&[temp_file.path_str()]);

        assert!(output.status.success());
        let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");
        assert_eq!(stdout, ": 123:0;echo hello\n");
    }

    #[test]
    fn detect_output_format_zsh_multiple() {
        let temp_file1 = TempFile::with_content(": 1:0;echo foo\n");
        let temp_file2 = TempFile::with_content(": 2:0;echo bar\n");
        let temp_file3 = TempFile::with_content(": 3:0;echo baz\n");

        let output = histutils(&[
            temp_file1.path_str(),
            temp_file2.path_str(),
            temp_file3.path_str(),
        ]);

        assert!(output.status.success());
        let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");
        assert_eq!(stdout, ": 1:0;echo foo\n: 2:0;echo bar\n: 3:0;echo baz\n");
    }

    #[test]
    fn timestamp_sorting() {
        let temp_file1 = TempFile::with_content(": 3:0;three\n: 1:0;one\n: 2:0;two\n");
        let temp_file2 = TempFile::with_content(": 0:0;zero\n: 4:0;four\n");

        let output = histutils(&[temp_file1.path_str(), temp_file2.path_str()]);

        assert!(output.status.success());
        let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");
        assert_eq!(
            stdout,
            ": 0:0;zero\n: 1:0;one\n: 2:0;two\n: 3:0;three\n: 4:0;four\n",
        );
    }

    #[test]
    fn preserves_order_same_timestamp() {
        let temp_file1 = TempFile::with_content(": 100:0;first\n: 100:0;second\n: 100:0;third\n");
        let temp_file2 = TempFile::with_content(": 100:0;fourth\n: 100:0;fifth\n");

        let output = histutils(&[temp_file1.path_str(), temp_file2.path_str()]);

        assert!(output.status.success());
        let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");
        assert_eq!(
            stdout,
            ": 100:0;first\n: 100:0;second\n: 100:0;third\n: 100:0;fourth\n: 100:0;fifth\n",
        );
    }

    #[test]
    fn deduplicates_exact_matches() {
        let temp_file1 = TempFile::with_content(": 1:0;one\n: 1:0;one\n: 2:0;two\n");
        let temp_file2 = TempFile::with_content(": 1:0;one\n: 2:0;two\n: 3:0;three\n");

        let output = histutils(&[temp_file1.path_str(), temp_file2.path_str()]);

        assert!(output.status.success());
        let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");
        assert_eq!(stdout, ": 1:0;one\n: 2:0;two\n: 3:0;three\n");
    }

    #[test]
    fn fix_repairs_duplicated_header() {
        let temp_file = TempFile::with_content(": 1762201763:0;: 1747718589:5;lazyjj\n");
        let temp_path = temp_file.path_str();

        let output = histutils(&["--fix", "--output-format", "zsh-extended", temp_path]);

        assert!(output.status.success());
        let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");
        assert_eq!(stdout, ": 1747718589:5;lazyjj\n");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains("fixing corrupted header in command"));
        assert!(stderr.contains(temp_path));
    }

    #[test]
    fn fix_repairs_nested_duplicated_headers() {
        let temp_file = TempFile::with_content(": 100:0;: 1:0;: 1747718589:5;lazyjj\n");
        let temp_path = temp_file.path_str();

        let output = histutils(&["--fix", "--output-format", "zsh-extended", temp_path]);

        assert!(output.status.success());
        let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");
        assert_eq!(stdout, ": 1747718589:5;lazyjj\n");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains("fixing corrupted header in command"));
    }

    /// Runs `--fix` over zsh history files and returns stdout and stderr.
    fn fix_zsh(paths: &[&str]) -> (String, String) {
        let mut args = vec!["--fix", "--output-format", "zsh"];
        args.extend_from_slice(paths);
        let output = histutils(&args);
        assert!(output.status.success(), "{output:?}");
        (
            String::from_utf8(output.stdout).expect("failed to convert to string"),
            String::from_utf8_lossy(&output.stderr).into_owned(),
        )
    }

    // Copies of "cargo build --release" mangled by a concurrent writer.
    const SPLICED_HISTORY: &str = "\
: 1700000000:0;cargo build --release
: 1700000000:0;cargo build --relmake check
: 1700000000:0;cargo build --re
: 1700000000:0;cargo build --relea;jj
: 1700000000:0;cargo build --release: 1700000007:0;jj
: 1700000060:0;make check
";

    #[test]
    fn fix_collapses_spliced_variants() {
        let temp_file = TempFile::with_content(SPLICED_HISTORY);

        let (stdout, stderr) = fix_zsh(&[temp_file.path_str()]);

        assert_eq!(
            stdout,
            ": 1700000000:0;cargo build --release\n: 1700000060:0;make check\n"
        );
        assert_eq!(stderr, "dropped 4 corrupted entries\n");
    }

    #[test]
    fn fix_cleanup_is_idempotent() {
        let temp_file = TempFile::with_content(SPLICED_HISTORY);
        let (first, _) = fix_zsh(&[temp_file.path_str()]);
        let cleaned = TempFile::with_content(&first);

        let (second, stderr) = fix_zsh(&[cleaned.path_str()]);

        assert_eq!(second, first);
        assert_eq!(stderr, "");
    }

    #[test]
    fn fix_cleanup_ignores_input_order() {
        // Two variants tie on every measure but their text, so each machine
        // must pick the same one whichever file it lists first.
        let a = TempFile::with_content(
            ": 1700000000:0;cargo build --relmake check\n: 1700000060:0;make check\n",
        );
        let b = TempFile::with_content(": 1700000000:0;cargo build --release\n");

        let (forward, _) = fix_zsh(&[a.path_str(), b.path_str()]);
        let (backward, _) = fix_zsh(&[b.path_str(), a.path_str()]);

        assert_eq!(forward, backward);
        assert_eq!(
            forward,
            ": 1700000000:0;cargo build --release\n: 1700000060:0;make check\n"
        );
    }

    #[test]
    fn fix_drops_zero_filled_entries() {
        let temp_file =
            TempFile::with_bytes(b": 1788000000:0;echo ok\n: 1788000001:0;echo \0\0\0\0\0\0\n");

        let (stdout, stderr) = fix_zsh(&[temp_file.path_str()]);

        assert_eq!(stdout, ": 1788000000:0;echo ok\n");
        assert!(
            stderr.ends_with("dropped 1 corrupted entries\n"),
            "got {stderr}"
        );
    }

    #[test]
    fn fix_keeps_distinct_same_second_commands() {
        // History imported without timestamps shares one backfilled second.
        let input = "\
: 1700000500:0;cd ~/Documents
: 1700000500:0;cd ~/Downloads
: 1700000500:0;cd src
: 1700000500:0;make check; printf \"lint exit status: %s\\n\" \"$?\"
: 1700000500:0;make check; printf \"linter exit status: %s\\n\" \"$?\"
";
        let temp_file = TempFile::with_content(input);

        let (stdout, stderr) = fix_zsh(&[temp_file.path_str()]);

        assert_eq!(stdout, input);
        assert_eq!(stderr, "");
    }

    #[test]
    fn fix_keeps_commands_seen_at_other_timestamps() {
        let input = "\
: 1700000000:0;rg pass
: 1700000100:0;rg passthru
: 1700000100:0;rg pass
";
        let temp_file = TempFile::with_content(input);

        let (stdout, _) = fix_zsh(&[temp_file.path_str()]);

        assert_eq!(stdout, input);
    }

    #[test]
    fn fix_drops_lone_entries_with_timestamp_pieces() {
        let temp_file = TempFile::with_content(
            "\
: 1700000000:0;make check
: 1700000000:0;ls 1700000:0;jj
: 1700000100:0;git st1699990000:0;jj
: 1700000200:0;cd: 17000
",
        );

        let (stdout, stderr) = fix_zsh(&[temp_file.path_str()]);

        assert_eq!(stdout, ": 1700000000:0;make check\n");
        assert_eq!(stderr, "dropped 3 corrupted entries\n");
    }

    #[test]
    fn fix_keeps_commands_with_timestamp_like_numbers() {
        let input = "\
: 1700000000:0;kill 17000
: 1700000000:0;curl localhost:1700/health
: 1700000000:0;date -r 1700000000
: 1700000100:0;echo 1700:
: 1700000200:0;echo 1700:
";
        let temp_file = TempFile::with_content(input);

        let (stdout, stderr) = fix_zsh(&[temp_file.path_str()]);

        assert_eq!(stdout, input);
        assert_eq!(stderr, "");
    }

    #[test]
    fn fix_leaves_untimestamped_entries_alone() {
        let input = "cargo build --re\ncargo build --release\n";
        let temp_file = TempFile::with_content(input);

        let output = histutils(&["--fix", "--output-format", "sh", temp_file.path_str()]);

        assert!(output.status.success());
        assert_eq!(String::from_utf8_lossy(&output.stdout), input);
    }

    #[test]
    fn zero_filled_first_line_is_still_zsh() {
        let temp_file = TempFile::with_bytes(b"\0\0\0\0\n: 1700000000:3;echo ok\n");

        let output = histutils(&["--output-format", "zsh", temp_file.path_str()]);

        assert!(output.status.success());
        assert_eq!(output.stdout, b": 1700000000:3;echo ok\n");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!stderr.contains("setting timestamp"), "got {stderr}");
    }

    #[test]
    fn fix_recovers_timestamp_for_sh_entries() {
        // In an sh history file the embedded header is the only record of
        // when the command ran; --fix should adopt it.
        let temp_file = TempFile::with_content("plain\n: 1747718589:5;lazyjj\n");
        let temp_path = temp_file.path_str();

        let output = histutils(&["--fix", "--output-format", "zsh-extended", temp_path]);

        assert!(output.status.success());
        let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");
        assert!(stdout.contains(": 1747718589:5;lazyjj\n"), "got {stdout}");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains("fixing corrupted header in command"));
    }

    #[test]
    fn skips_blank_commands() {
        let output =
            histutils_with_stdin(&["--count"], b": 1:0;echo hello\n: 2:0;\t\t\n: 3:0;world\n");

        assert!(output.status.success());
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert_eq!(stdout.trim(), "2");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(stderr, ":2: skipping blank command\n: 2:0;\t\t\n");
    }

    #[test]
    fn skips_future_timestamps() {
        let ts = 4_102_444_801_u64;
        let input = format!(": {ts}:0;echo hi\n");
        let output = histutils_with_stdin(&["--count"], input.as_bytes());

        assert!(output.status.success());
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert_eq!(stdout.trim(), "0");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            stderr,
            format!(":1: skipping distant future timestamp\n: {ts}:0;echo hi\n"),
        );
    }

    #[test]
    fn trailing_backslash_command_survives_roundtrip() {
        let fish_input = b"- cmd: echo foo\\\\\n  when: 100\n- cmd: echo bar\n  when: 200\n";

        let zsh_output = histutils_with_stdin(&["--output-format", "zsh-extended"], fish_input);
        assert!(zsh_output.status.success());
        let zsh_str = String::from_utf8(zsh_output.stdout).expect("failed to convert to string");
        assert_eq!(zsh_str, ": 100:0;echo foo\\ \n: 200:0;echo bar\n");

        // Both entries and their timestamps must survive a re-read.
        let roundtrip =
            histutils_with_stdin(&["--output-format", "zsh-extended"], zsh_str.as_bytes());
        assert!(roundtrip.status.success());
        let roundtrip_str =
            String::from_utf8(roundtrip.stdout).expect("failed to convert to string");
        assert_eq!(roundtrip_str, zsh_str);
    }
}

mod fish {
    use super::*;

    #[test]
    fn preserves_modern_metadata_and_escaped_paths() {
        let input = "- cmd: echo hi\n  added_when: 80\n  future_field: ignored\n  paths:\n    - C:\\\\tmp\\nfile\n  when: 100\n";
        let output = histutils_with_stdin(&["--output-format", "fish"], input.as_bytes());

        assert!(output.status.success());
        assert_eq!(
            output.stdout,
            b"- cmd: echo hi\n  when: 100\n  added_when: 80\n  paths:\n    - C:\\\\tmp\\nfile\n"
        );
    }

    #[test]
    fn merged_entries_keep_earliest_first_added_time() {
        let first = TempFile::with_content("- cmd: echo hi\n  when: 100\n  added_when: 70\n");
        let second = TempFile::with_content("- cmd: echo hi\n  added_when: 80\n  when: 100\n");
        let output = histutils(&[
            "--output-format",
            "fish",
            first.path_str(),
            second.path_str(),
        ]);

        assert!(output.status.success());
        assert_eq!(
            output.stdout,
            b"- cmd: echo hi\n  when: 100\n  added_when: 70\n"
        );
    }

    #[test]
    fn merged_reruns_keep_latest_when() {
        let first = TempFile::with_content("- cmd: echo hi\n  when: 100\n  added_when: 50\n");
        let second = TempFile::with_content("- cmd: echo hi\n  when: 200\n  added_when: 50\n");
        let output = histutils(&[
            "--output-format",
            "fish",
            first.path_str(),
            second.path_str(),
        ]);

        assert!(output.status.success());
        assert_eq!(
            output.stdout,
            b"- cmd: echo hi\n  when: 200\n  added_when: 50\n"
        );
    }

    #[test]
    fn preserves_same_timestamp_order_with_added_when() {
        let input = "- cmd: first\n  when: 100\n  added_when: 90\n- cmd: second\n  when: 100\n  added_when: 80\n";
        let output = histutils_with_stdin(&["--output-format", "fish"], input.as_bytes());

        assert!(output.status.success());
        assert_eq!(output.stdout, input.as_bytes());
    }

    #[test]
    fn merged_reruns_use_latest_occurrence_order() {
        let first = TempFile::with_content(
            "- cmd: a\n  when: 100\n  added_when: 50\n- cmd: d\n  when: 200\n",
        );
        let second = TempFile::with_content("- cmd: a\n  when: 200\n  added_when: 50\n");
        let output = histutils(&[
            "--output-format",
            "fish",
            first.path_str(),
            second.path_str(),
        ]);

        assert!(output.status.success());
        assert_eq!(
            output.stdout,
            b"- cmd: d\n  when: 200\n- cmd: a\n  when: 200\n  added_when: 50\n"
        );
    }

    #[test]
    fn merged_reruns_do_not_carry_older_duration() {
        let zsh = TempFile::with_content(": 50:999;echo hi\n");
        let fish = TempFile::with_content("- cmd: echo hi\n  when: 100\n  added_when: 50\n");
        let output = histutils(&[
            "--output-format",
            "zsh-extended",
            zsh.path_str(),
            fish.path_str(),
        ]);

        assert!(output.status.success());
        assert_eq!(output.stdout, b": 100:0;echo hi\n");
    }

    #[test]
    fn reads_fish_history() {
        let data_file = test_data_file("fish_common_history");

        let output = histutils(&["--count", &data_file]);

        assert!(output.status.success());
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert_eq!(stdout.trim(), "12");
    }

    #[test]
    fn lossy_fish_to_sh() {
        let input_data = test_data_file("fish_common_history");
        let expected_output_str = test_data_str("sh_history");

        let output = histutils(&["--output-format", "sh", &input_data]);
        let actual_output_str =
            String::from_utf8(output.stdout).expect("failed to convert to string");

        assert!(output.status.success());
        assert_eq!(actual_output_str, expected_output_str);
    }

    #[test]
    fn fish_invalid_utf8_handling() {
        let output = histutils_with_stdin(
            &["--count"],
            b"- cmd: echo hello\xFF\n  when: 123\n- cmd: ok\n  when: 124\n",
        );

        assert!(output.status.success());
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert_eq!(stdout.trim(), "2");

        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            stderr,
            ":1: invalid UTF-8\n- cmd: echo hello\u{FFFD}\n  when: 123\n"
        );
    }

    #[test]
    fn lossless_zsh_to_fish() {
        let input_data = test_data_file("zsh_common_history");
        let expected_output_str = test_data_str("fish_common_history");

        let output = histutils(&["--output-format", "fish", &input_data]);
        let actual_output_str =
            String::from_utf8(output.stdout).expect("failed to convert to string");

        assert!(output.status.success());
        assert_eq!(actual_output_str, expected_output_str);
    }

    #[test]
    fn roundtrip_fish_common_history() {
        let data_file = test_data_file("fish_common_history");
        let input_str = test_data_str("fish_common_history");

        let output = histutils(&["--output-format", "fish", &data_file]);
        let output_str = String::from_utf8(output.stdout).expect("failed to convert to string");

        assert!(output.status.success());
        assert_eq!(output_str, input_str);
    }

    #[test]
    fn roundtrip_fish_paths_history() {
        let data_file = test_data_file("fish_paths_history");
        let input_str = test_data_str("fish_paths_history");

        let output = histutils(&["--output-format", "fish", &data_file]);
        let output_str = String::from_utf8(output.stdout).expect("failed to convert to string");

        assert!(output.status.success());
        assert_eq!(output_str, input_str);
    }

    #[test]
    fn roundtrip_fish_zsh_replacement_char() {
        let data_file = test_data_file("fish_common_history");

        let zsh_output = histutils(&["--output-format", "zsh-extended", &data_file]);
        assert!(zsh_output.status.success());
        let zsh_str = String::from_utf8(zsh_output.stdout).expect("failed to convert to string");
        assert!(zsh_str.contains(": 1700000012:0;echo �"));

        let fish_output = histutils_with_stdin(&["--output-format", "fish"], zsh_str.as_bytes());
        assert!(fish_output.status.success());
        let fish_str = String::from_utf8(fish_output.stdout).expect("failed to convert to string");
        assert!(fish_str.contains("- cmd: echo �\n  when: 1700000012\n"));
    }

    #[test]
    fn detect_output_format_fish() {
        let temp_file = TempFile::with_content("- cmd: echo hello\n  when: 123\n");

        let output = histutils(&[temp_file.path_str()]);

        assert!(output.status.success());
        let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");
        assert_eq!(stdout, "- cmd: echo hello\n  when: 123\n");
    }

    #[test]
    fn detect_output_format_fish_multiple() {
        let temp_file1 = TempFile::with_content("- cmd: echo foo\n  when: 1\n");
        let temp_file2 = TempFile::with_content("- cmd: echo bar\n  when: 2\n");
        let temp_file3 = TempFile::with_content("- cmd: echo baz\n  when: 3\n");

        let output = histutils(&[
            temp_file1.path_str(),
            temp_file2.path_str(),
            temp_file3.path_str(),
        ]);

        assert!(output.status.success());
        let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");
        assert_eq!(
            stdout,
            "- cmd: echo foo\n  when: 1\n- cmd: echo bar\n  when: 2\n- cmd: echo baz\n  when: 3\n",
        );
    }

    #[test]
    fn bad_when() {
        let temp_file = TempFile::with_content("- cmd: echo\n  when: abc\n- cmd: ok\n  when: 1\n");
        let temp_path = temp_file.path_str();
        let output = histutils(&["--count", temp_path]);

        assert!(output.status.success());
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert_eq!(stdout.trim(), "1");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            stderr,
            format!("{temp_path}:1: parse int error\n- cmd: echo\n  when: abc\n")
        );
    }

    #[test]
    fn bad_property() {
        let temp_file = TempFile::with_content("- cmd: echo\n  who: 1\n- cmd: ok\n  when: 1\n");
        let temp_path = temp_file.path_str();
        let output = histutils(&["--count", temp_path]);

        assert!(output.status.success());
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert_eq!(stdout.trim(), "1");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            stderr,
            format!("{temp_path}:1: bad fish header\n- cmd: echo\n  who: 1\n")
        );
    }

    #[test]
    fn skips_blank_commands() {
        let temp_file = TempFile::with_content(
            "- cmd: echo hello\n  when: 1\n- cmd: \t\t\n  when: 2\n- cmd: world\n  when: 3\n",
        );
        let temp_path = temp_file.path_str();
        let output = histutils(&["--count", temp_path]);

        assert!(output.status.success());
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert_eq!(stdout.trim(), "2");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            stderr,
            format!("{temp_path}:3: skipping blank command\n- cmd: \t\t\n  when: 2\n")
        );
    }

    #[test]
    fn missing_when_stdin() {
        let input = b"- cmd: echo\n";
        let output = histutils_with_stdin(&["--count"], input);

        assert!(output.status.success());
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert_eq!(stdout.trim(), "0");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(stderr, ":1: bad fish header\n- cmd: echo\n");
    }

    #[test]
    fn skips_blank_commands_stdin() {
        let input = b"- cmd: echo\n  when: 1\n- cmd: \t\t\n  when: 2\n";
        let output = histutils_with_stdin(&["--count"], input);

        assert!(output.status.success());
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert_eq!(stdout.trim(), "1");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            stderr,
            ":3: skipping blank command\n- cmd: \t\t\n  when: 2\n",
        );
    }

    #[test]
    fn unescape_edge_cases() {
        let temp_file =
            TempFile::with_content("- cmd: echo \\q\n  when: 1\n- cmd: foo\\\n  when: 2\n");
        let output = histutils(&["--output-format", "sh", temp_file.path_str()]);

        assert!(output.status.success());
        let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");
        // A trailing backslash gains a disambiguating space so it does not
        // read back as a line continuation.
        assert_eq!(stdout, "echo \\q\nfoo\\ \n");
    }

    #[test]
    fn skips_future_timestamps() {
        let ts = 4_102_444_801_u64;
        let input = format!("- cmd: echo\n  when: {ts}\n");
        let output = histutils_with_stdin(&["--count"], input.as_bytes());

        assert!(output.status.success());
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert_eq!(stdout.trim(), "0");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            stderr,
            format!(":1: skipping distant future timestamp\n- cmd: echo\n  when: {ts}\n"),
        );
    }

    #[test]
    fn fix_repairs_embedded_zsh_header() {
        let temp_file =
            TempFile::with_content("- cmd: : 1747802716:0;restic version\n  when: 1762201763\n");
        let temp_path = temp_file.path_str();

        let output = histutils(&["--fix", "--output-format", "fish", temp_path]);

        assert!(output.status.success());
        let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");
        assert_eq!(stdout, "- cmd: restic version\n  when: 1762201763\n");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains("fixing corrupted header in command"));
        assert!(stderr.contains(temp_path));
    }

    #[test]
    fn merges_entries_prefers_first_paths() {
        // When merging duplicate entries, if both have paths, keep the first entry's paths.
        let temp_file1 =
            TempFile::with_content("- cmd: cargo build\n  when: 1000\n  paths:\n    - /tmp\n");
        let temp_file2 =
            TempFile::with_content("- cmd: cargo build\n  when: 1000\n  paths:\n    - /home\n");

        let output = histutils(&[
            "--output-format",
            "fish",
            temp_file1.path_str(),
            temp_file2.path_str(),
        ]);

        assert!(output.status.success());
        let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");
        // Should keep paths from the first file only
        assert!(stdout.contains("cargo build"));
        assert!(stdout.contains("paths:"));
        assert!(stdout.contains("- /tmp"));
        assert!(!stdout.contains("- /home"));
        // Should only have one entry
        assert_eq!(stdout.matches("cargo build").count(), 1);
    }

    #[test]
    fn merges_entries_with_richer_info() {
        let temp_file1 = TempFile::with_content(": 1000:5;echo hello\n");
        let temp_file2 =
            TempFile::with_content("- cmd: echo hello\n  when: 1000\n  paths:\n    - /tmp\n");

        let output = histutils(&[
            "--output-format",
            "fish",
            temp_file1.path_str(),
            temp_file2.path_str(),
        ]);

        assert!(output.status.success());
        let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");
        assert_eq!(
            stdout,
            "- cmd: echo hello\n  when: 1000\n  paths:\n    - /tmp\n"
        );
    }

    #[test]
    fn sh_to_fish_sets_timestamp() {
        let data_file = test_data_file("sh_history");
        let output = histutils(&["--output-format", "fish", &data_file]);
        assert!(output.status.success());
        let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");
        assert_eq!(stdout.matches("- cmd:").count(), 12);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            stderr,
            "warning: setting timestamp on entries without one; duplicates may be merged\n"
        );
    }

    #[test]
    fn fish_null_byte_warning() {
        let temp_file = TempFile::with_bytes(b"- cmd: echo\x00test\n  when: 1000000000\n");
        let temp_path = temp_file.path_str();

        let output = histutils(&["--output-format", "fish", temp_path]);

        assert!(output.status.success());
        let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");
        assert_eq!(stdout, "- cmd: echo�test\n  when: 1000000000\n");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            stderr,
            format!("{temp_path}:1: invalid null byte\n- cmd: echo\0test\n  when: 1000000000\n")
        );
    }

    #[test]
    fn non_utf8_path_keeps_entry() {
        let temp_file =
            TempFile::with_bytes(b"- cmd: ls\n  when: 100\n  paths:\n    - /tmp/\xff\n");

        let output = histutils(&["--output-format", "fish", temp_file.path_str()]);

        assert!(output.status.success());
        let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");
        assert_eq!(
            stdout,
            "- cmd: ls\n  when: 100\n  paths:\n    - /tmp/\u{FFFD}\n"
        );
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains("invalid UTF-8"), "got {stderr}");
    }

    #[test]
    fn null_byte_path_is_sanitized() {
        let temp_file =
            TempFile::with_bytes(b"- cmd: ls\n  when: 100\n  paths:\n    - /tmp/\x00\xff\n");

        let output = histutils(&["--output-format", "fish", temp_file.path_str()]);

        assert!(output.status.success());
        let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");
        assert_eq!(
            stdout,
            "- cmd: ls\n  when: 100\n  paths:\n    - /tmp/\u{FFFD}\u{FFFD}\n"
        );
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains("invalid null byte"), "got {stderr}");
    }
}

mod mixed {
    use super::*;

    #[test]
    fn backfilled_timestamps_sort_after_existing() {
        let sh = TempFile::with_content("plain one\nplain two\n");
        let zsh = TempFile::with_content(": 100:0;zsh old\n");

        let output = histutils(&[
            "--output-format",
            "zsh-extended",
            sh.path_str(),
            zsh.path_str(),
        ]);

        assert!(output.status.success());
        let stdout = String::from_utf8(output.stdout).expect("failed to convert to string");
        let lines: Vec<&str> = stdout.lines().collect();
        // Backfilled entries get the current time, so they must come last.
        assert_eq!(lines.len(), 3);
        assert_eq!(lines[0], ": 100:0;zsh old");
        assert!(lines[1].ends_with(";plain one"), "got {}", lines[1]);
        assert!(lines[2].ends_with(";plain two"), "got {}", lines[2]);
    }

    #[test]
    fn head_and_tail_pick_chronological_ends_on_mixed_input() {
        let sh = TempFile::with_content("plain one\nplain two\n");
        let zsh = TempFile::with_content(": 100:0;zsh old\n");

        let head = histutils(&[
            "--output-format",
            "zsh-extended",
            "--head",
            "1",
            sh.path_str(),
            zsh.path_str(),
        ]);
        assert!(head.status.success());
        let head_str = String::from_utf8(head.stdout).expect("failed to convert to string");
        assert_eq!(head_str, ": 100:0;zsh old\n");

        let tail = histutils(&[
            "--output-format",
            "zsh-extended",
            "--tail",
            "1",
            sh.path_str(),
            zsh.path_str(),
        ]);
        assert!(tail.status.success());
        let tail_str = String::from_utf8(tail.stdout).expect("failed to convert to string");
        assert!(tail_str.ends_with(";plain two\n"), "got {tail_str}");
    }

    #[test]
    fn output_format_mixed_error() {
        let temp_file1 = TempFile::with_content(": 1234567891:0;echo foo\n");
        let temp_file2 = TempFile::with_content("- cmd: echo bar\n  when: 1234567892\n");

        let output = histutils(&[temp_file1.path_str(), temp_file2.path_str()]);

        assert!(!output.status.success());
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            stderr,
            "usage: --output-format= required when multiple input formats are given\n",
        );
    }

    #[test]
    fn same_file_input_output_safe() {
        let mut input_str = String::new();
        for i in 1..=10_000 {
            writeln!(input_str, ": {}:0;echo command_{}", 1_000_000_000 + i, i).unwrap();
        }
        let temp_file = TempFile::with_content(&input_str);

        let output = histutils(&[
            "--output",
            temp_file.path_str(),
            "--output-format",
            "fish",
            temp_file.path_str(),
        ]);

        assert!(output.status.success());
        let output_str = std::fs::read_to_string(&temp_file.path).expect("failed to read file");
        assert!(output_str.starts_with("- cmd:"));
    }
}

//! Real process checks with disposable configuration, never the live database.
use std::ffi::{OsStr, OsString};
use std::io::Write;
use std::net::TcpListener;
use std::path::PathBuf;
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};

struct Fixture(PathBuf);

impl Fixture {
    fn new() -> Self {
        let path =
            PathBuf::from("/var/tmp").join(format!("mimir-startup-{}", uuid::Uuid::new_v4()));
        std::fs::create_dir(&path).unwrap();
        Self(path)
    }

    fn config(&self) -> PathBuf {
        self.0.join("config.toml")
    }

    fn run(&self, args: &[OsString]) -> Output {
        let mut child = Command::new(env!("CARGO_BIN_EXE_mimir-mcp"))
            .args(args)
            .env("MIMIR_CONFIG", self.config())
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let deadline = Instant::now() + Duration::from_secs(5);
        while child.try_wait().unwrap().is_none() {
            if Instant::now() >= deadline {
                child.kill().unwrap();
                let output = child.wait_with_output().unwrap();
                panic!("startup did not exit promptly for {args:?}: {output:?}");
            }
            std::thread::sleep(Duration::from_millis(10));
        }
        child.wait_with_output().unwrap()
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        std::fs::remove_dir_all(&self.0).unwrap();
    }
}

fn cases() -> Vec<(Vec<OsString>, i32)> {
    let mut cases = vec![];
    for flag in ["--help", "-h", "--version", "-V"] {
        cases.push((vec![flag.into()], 0));
    }
    for args in [
        vec!["--unknown"],
        vec!["unexpected"],
        vec!["--"],
        vec!["--help=anything"],
        vec!["--help", "unexpected"],
        vec!["unexpected", "--version"],
        vec!["--unknown", "--help"],
        vec!["--version", "--help"],
        vec!["--version", "--version"],
        vec![""],
    ] {
        cases.push((args.into_iter().map(OsString::from).collect(), 2));
    }
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStringExt;
        cases.push((vec![OsString::from_vec(vec![0xff])], 2));
    }
    cases
}

fn assert_arguments(fixture: &Fixture) {
    for (args, expected) in cases() {
        let output = fixture.run(&args);
        assert_eq!(output.status.code(), Some(expected), "{args:?}: {output:?}");
        if expected == 0 {
            assert!(output.stderr.is_empty(), "{args:?}: {output:?}");
            let stdout = String::from_utf8(output.stdout).unwrap();
            if args[0] == OsStr::new("--version") || args[0] == OsStr::new("-V") {
                assert_eq!(
                    stdout.trim(),
                    concat!("mimir-mcp ", env!("CARGO_PKG_VERSION"))
                );
            } else {
                assert!(stdout.contains("Usage: mimir-mcp"), "{stdout}");
                assert!(stdout.contains("--help") && stdout.contains("--version"));
            }
        } else {
            assert!(output.stdout.is_empty(), "{args:?}: {output:?}");
            let stderr = String::from_utf8(output.stderr).unwrap();
            assert!(stderr.contains("Usage: mimir-mcp"), "{stderr}");
        }
    }
}

#[test]
fn arguments_exit_before_missing_or_malformed_configuration() {
    let fixture = Fixture::new();
    assert_arguments(&fixture);
    std::fs::write(fixture.config(), "this is deliberately invalid TOML = [").unwrap();
    assert_arguments(&fixture);
    // No arguments must still enter normal startup and report configuration errors.
    let output = fixture.run(&[]);
    assert_eq!(output.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&output.stderr).contains("error:"));
}

#[test]
fn arguments_never_connect_even_with_valid_database_configuration() {
    let fixture = Fixture::new();
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    listener.set_nonblocking(true).unwrap();
    let mut config = std::fs::File::create(fixture.config()).unwrap();
    writeln!(
        config,
        "config_version=1\n[logging]\ndirectory='/tmp/mimir-fixture-logs'\n[database]\nhost = '127.0.0.1'\nport = {}\nuser = 'unused'\ndbname = 'unused'\nssl_mode = 'disable'",
        listener.local_addr().unwrap().port()
    )
    .unwrap();
    assert_arguments(&fixture);
    assert_eq!(
        listener.accept().unwrap_err().kind(),
        std::io::ErrorKind::WouldBlock
    );
}

mod protocol {
    use super::*;
    use serde_json::{json, Value};
    const DATES: [&str; 5] = [
        "2026-07-28",
        "2025-11-25",
        "2025-06-18",
        "2025-03-26",
        "2024-11-05",
    ];

    // Exercise the actual stdio process with no reachable PostgreSQL server.
    fn exchange(lines: Vec<Value>) -> Vec<Value> {
        let fixture = Fixture::new();
        std::fs::write(fixture.config(),format!(
            "config_version=1\n[logging]\ndirectory='{0}/logs'\n[database]\nhost='{0}/offline'\nport=5432\nuser='unused'\ndbname='unused'\n",fixture.0.display())).unwrap();
        let mut child = Command::new(env!("CARGO_BIN_EXE_mimir-mcp"))
            .env("MIMIR_CONFIG", fixture.config())
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        for line in lines {
            writeln!(child.stdin.as_mut().unwrap(), "{line}").unwrap();
        }
        let output = child.wait_with_output().unwrap();
        assert!(output.status.success(), "{output:?}");
        let log = fixture.0.join("logs/mimir.log");
        if log.exists() {
            assert!(!std::fs::read_to_string(log)
                .unwrap()
                .contains("unknown method"));
        }
        String::from_utf8(output.stdout)
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect()
    }

    fn request(id: i32, method: &str, params: Value) -> Value {
        json!({"jsonrpc":"2.0","id":id,"method":method,"params":params})
    }

    fn handshake(v: &str) -> Value {
        request(
            0,
            "initialize",
            json!({"protocolVersion":v,"capabilities":{},"clientInfo":{"name":"test","version":"1"}}),
        )
    }

    fn ready() -> Value {
        json!({"jsonrpc":"2.0","method":"notifications/initialized"})
    }

    fn modern(id: i32, method: &str, mut params: Value) -> Value {
        params["_meta"] = json!({"io.modelcontextprotocol/protocolVersion":DATES[0],"io.modelcontextprotocol/clientCapabilities":{}});
        request(id, method, params)
    }

    #[test]
    fn handshake_revisions_keep_their_own_error_contract() {
        for date in &DATES[1..] {
            let r = exchange(vec![
                handshake(date),
                request(1, "ping", json!({})),
                request(2, "tools/list", json!({})),
                ready(),
                request(3, "tools/list", json!({})),
                request(4, "tools/call", json!({"name":"learning_capabilities"})),
                request(
                    5,
                    "tools/call",
                    json!({"name":"list_beliefs","arguments":{"limit":0}}),
                ),
                request(6, "tools/call", json!({"name":"unknown"})),
                handshake(date),
            ]);
            assert_eq!(r.len(), 8);
            assert_eq!(r[0]["result"]["protocolVersion"], *date);
            assert_eq!(r[1]["result"], json!({}));
            assert_eq!(r[2]["error"]["code"], -32600);
            assert_eq!(r[3]["result"]["tools"].as_array().unwrap().len(), 34);
            assert!(r[4]["result"]["content"][0]["text"].is_string());
            if *date == "2025-11-25" {
                assert_eq!(r[5]["result"]["isError"], true)
            } else {
                assert_eq!(r[5]["error"]["code"], -32602);
                assert_eq!(r[5]["error"]["data"]["path"], json!(["limit"]))
            }
            assert_eq!(r[6]["error"]["code"], -32602);
            assert_eq!(r[7]["error"]["code"], -32600);
        }
    }

    #[test]
    fn direct_requests_discovery_and_retry_preserve_legacy_state() {
        let mut bad = modern(0, "tools/list", json!({}));
        bad["params"]["_meta"]["io.modelcontextprotocol/protocolVersion"] = json!("future");
        let r = exchange(vec![
            bad,
            modern(1, "tools/list", json!({})),
            request(2, "tools/list", json!({})),
            modern(3, "server/discover", json!({})),
            handshake("future"),
            ready(),
            modern(4, "tools/call", json!({"name":"learning_capabilities"})),
            request(5, "tools/list", json!({})),
            modern(
                6,
                "tools/call",
                json!({"name":"list_beliefs","arguments":{"limit":0}}),
            ),
            modern(7, "tools/call", json!({"name":"missing"})),
            modern(8, "tools/list", json!({"cursor":"unknown"})),
            request(
                9,
                "server/discover",
                json!({"_meta":{"io.modelcontextprotocol/protocolVersion":DATES[0]}}),
            ),
        ]);
        assert_eq!(r.len(), 11);
        assert_eq!(r[0]["error"]["code"], -32022);
        assert_eq!(
            r[0]["error"]["data"],
            json!({"requested":"future","supported":DATES})
        );
        for i in [1, 3] {
            assert_eq!(r[i]["result"]["resultType"], "complete");
            assert_eq!(r[i]["result"]["ttlMs"], 0);
            assert_eq!(r[i]["result"]["cacheScope"], "private");
        }
        assert_eq!(r[2]["error"]["code"], -32602);
        assert_eq!(r[3]["result"]["supportedVersions"], json!(DATES));
        assert_eq!(r[3]["result"]["capabilities"], json!({"tools":{}}));
        assert_eq!(r[4]["result"]["protocolVersion"], "2025-11-25");
        assert_eq!(r[5]["result"]["resultType"], "complete");
        assert_eq!(r[6]["result"]["tools"], r[1]["result"]["tools"]);
        assert!(r[6]["result"].get("resultType").is_none());
        assert_eq!(r[7]["result"]["isError"], true);
        for reply in &r[8..] {
            assert_eq!(reply["error"]["code"], -32602)
        }
    }

    #[test]
    fn march_batches_keep_order_and_suppress_notifications() {
        let call = json!({"jsonrpc":"2.0","id":"1","method":"tools/call","params":{"name":"learning_capabilities"}});
        let batch = json!([
            call,
            ready(),
            request(1, "ping", json!({})),
            [],
            request(2, "missing", json!({}))
        ]);
        for date in &DATES[1..] {
            let r = exchange(vec![
                handshake(date),
                ready(),
                json!([]),
                batch.clone(),
                json!([ready()]),
                request(3, "ping", json!({})),
            ]);
            assert_eq!(r[1]["error"]["code"], -32600);
            if *date == "2025-03-26" {
                assert_eq!(r.len(), 4);
                assert_eq!(r[2].as_array().unwrap().len(), 4);
                assert_eq!(r[2][0]["id"], "1");
                assert_eq!(r[2][1]["id"], 1);
                assert_eq!(r[2][2]["error"]["code"], -32600);
                assert_eq!(r[2][3]["error"]["code"], -32601);
            } else {
                assert_eq!(r.len(), 5);
                assert_eq!(r[2]["error"]["code"], -32600);
                assert_eq!(r[3]["error"]["code"], -32600);
            }
            assert_eq!(r.last().unwrap()["id"], 3);
        }
    }
}

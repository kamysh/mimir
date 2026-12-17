//! Actual CLI signals while a model request is active; fixture model and disposable database.
use std::{
    fs,
    os::unix::fs::PermissionsExt,
    process::{Child, Command, Stdio},
};
use uuid::Uuid;
#[allow(dead_code)]
#[path = "../../../tests/support/isolation.rs"]
mod isolation;
struct Owned(Child);
impl Drop for Owned {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

/// Process/file events instead of polling (issue #469 items 256/356/359/362/377).
#[cfg(target_os = "linux")]
fn wait_for_file(path: &std::path::Path) {
    use std::os::unix::ffi::OsStrExt;
    let dir = path.parent().unwrap();
    let name = path.file_name().unwrap().as_bytes();
    unsafe {
        let ifd = libc::inotify_init1(libc::IN_CLOEXEC);
        assert!(ifd >= 0, "inotify_init failed");
        let c_dir = std::ffi::CString::new(dir.as_os_str().as_bytes()).unwrap();
        let wd = libc::inotify_add_watch(ifd, c_dir.as_ptr(), libc::IN_CREATE | libc::IN_MOVED_TO);
        assert!(
            wd >= 0,
            "inotify_add_watch failed: {:?}",
            std::io::Error::last_os_error()
        );
        if path.exists() {
            libc::close(ifd);
            return;
        }
        let mut buf = [0u8; 4096];
        loop {
            let mut ready = libc::pollfd {
                fd: ifd,
                events: libc::POLLIN,
                revents: 0,
            };
            assert_eq!(
                libc::poll(&mut ready, 1, 60_000),
                1,
                "fixture never started"
            );
            let n = libc::read(ifd, buf.as_mut_ptr() as *mut libc::c_void, buf.len());
            assert!(n > 0, "inotify read failed");
            let mut off = 0usize;
            while off + 16 <= n as usize {
                let ev = &*(buf.as_ptr().add(off) as *const libc::inotify_event);
                let len = ev.len as usize;
                if len > 0 && off + 16 + len <= n as usize {
                    let raw = std::slice::from_raw_parts(buf.as_ptr().add(off + 16), len);
                    let end = raw.iter().position(|&b| b == 0).unwrap_or(len);
                    if &raw[..end] == name {
                        libc::close(ifd);
                        return;
                    }
                }
                off += 16 + len;
            }
        }
    }
}

#[cfg(target_os = "linux")]
fn wait_for_exit(pid: u32) {
    unsafe {
        let fd = libc::syscall(libc::SYS_pidfd_open, pid as libc::c_int, 0) as libc::c_int;
        if fd < 0 {
            assert_eq!(
                *libc::__errno_location(),
                libc::ESRCH,
                "pidfd_open({pid}) failed"
            );
            return;
        }
        let mut pollfd = libc::pollfd {
            fd,
            events: libc::POLLIN,
            revents: 0,
        };
        assert_eq!(
            libc::poll(&mut pollfd, 1, 30_000),
            1,
            "pidfd poll failed for {pid}"
        );
        libc::close(fd);
    }
}
#[tokio::test]
#[ignore = "requires MIMIR_TEST_ROOT isolated fixture"]
async fn stop_signals_settle_watch_and_owned_children() {
    use mimir_core::{
        config::Config,
        learning::{Experience, ObservationSource, Outcome},
        MimirService,
    };
    let fixture = isolation::fixture();
    let base = fixture.root.join("config.toml");
    let core = Config::load_from_path(&base).unwrap();
    fixture.assert_database(&core.database);
    let service = MimirService::connect(&core).await.unwrap();
    for signal in [libc::SIGINT, libc::SIGTERM] {
        let project = format!("signal-{}", Uuid::new_v4().simple());
        let dir = fixture.root.join(&project);
        fs::create_dir(&dir).unwrap();
        fs::set_permissions(&dir, fs::Permissions::from_mode(0o700)).unwrap();
        let model = dir.join("model.sh");
        fs::write(
            &model,
            r#"#!/usr/bin/env bash
cat >/dev/null
sleep 600 & descendant=$!
dir=$(dirname "$0")
printf '%s\n' "$$" "$descendant" > "$dir/pids"
mv "$dir/pids" "$dir/model-pids"
wait
"#,
        )
        .unwrap();
        let mcp = dir.join("mcp.sh");
        fs::write(&mcp,format!("#!/usr/bin/env bash\necho $$ >> \"$(dirname \"$0\")/mcp-pids\"\nexec '{}' \"$@\"\n",fixture.mcp)).unwrap();
        for file in [&model, &mcp] {
            fs::set_permissions(file, fs::Permissions::from_mode(0o700)).unwrap();
        }
        let cfg = dir.join("config.toml");
        let mut settings: toml::Table =
            toml::from_str(&fs::read_to_string(&base).unwrap()).unwrap();
        settings["judge"]
            .as_table_mut()
            .unwrap()
            .insert("project".into(), project.clone().into());
        settings["judge"]
            .as_table_mut()
            .unwrap()
            .insert("mcp_command".into(), mcp.to_str().unwrap().into());
        settings["llm"]["command"] = model.to_str().unwrap().into();
        fs::write(&cfg, toml::to_string(&settings).unwrap()).unwrap();
        fs::set_permissions(&cfg, fs::Permissions::from_mode(0o600)).unwrap();
        service
            .create_experience(&Experience {
                id: (),
                project,
                context: "signal handling".into(),
                action: "stop the watcher".into(),
                outcome: Outcome::Success,
                source: ObservationSource::ToolResult,
                evidence: vec!["test fixture".into()],
                belief_ids: vec![],
                pattern_id: None,
                learning_items: vec![],
                source_records: vec![],
            })
            .await
            .unwrap();
        let mut child = Owned(
            Command::new(&fixture.mimir)
                .args(["judge", "watch", "--config"])
                .arg(&cfg)
                .arg("--state-dir")
                .arg(dir.join("state"))
                .stdout(Stdio::from(fs::File::create(dir.join("stdout")).unwrap()))
                .stderr(Stdio::from(fs::File::create(dir.join("stderr")).unwrap()))
                .spawn()
                .unwrap(),
        );
        wait_for_file(&dir.join("model-pids"));
        assert_eq!(unsafe { libc::kill(child.0.id() as i32, signal) }, 0);
        wait_for_exit(child.0.id());
        let status = child.0.wait().unwrap();
        assert!(status.success());
        for file in ["model-pids", "mcp-pids"] {
            for pid in fs::read_to_string(dir.join(file))
                .unwrap()
                .lines()
                .map(|s| s.parse::<u32>().unwrap())
            {
                wait_for_exit(pid);
            }
        }
    }
}

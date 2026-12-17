"""Drive the judge prototype in an isolated tmux server. Run from the repo root."""
import subprocess
import tempfile
import time
from pathlib import Path


def exercise(directory):
    def tm(*args):
        return subprocess.check_output(
            ["tmux", "-f", "/dev/null", "-S", str(directory / "socket"), *args], text=True)

    def expect(*parts):
        end = time.monotonic() + 5
        while True:
            time.sleep(.06)
            screen = tm("capture-pane", "-p")
            if all(part in screen for part in parts):
                print(screen, flush=True)
                break
            if time.monotonic() > end:
                raise AssertionError((parts, screen))

    def keys(*args):
        tm("send-keys", *args)

    tm("new-session", "-d", "-x", "80", "-y", "24", "sh")
    try:
        for flag in ("--fail-once", "--slow", ""):
            keys(f"python3 -B tools/judge-tui/judge.py {flag} && echo CLOSED", "Enter")
            expect("SIMULATION", "Why the judge stopped", "Proposed procedure")
            if flag == "--fail-once":
                keys("Why both checks?", "Tab")
                expect("Reproduction", "0aaadd75e")
                keys("Escape")
                time.sleep(.12)
                keys("Enter")
                expect("Judge is responding", "Esc cancel")
                expect("disconnected", "Why both checks?", "Enter retry")
                keys("Enter")
                expect("phase alone", "Procedure unchanged")
                keys("Focus on the test instead", "Enter")
                expect("Revised procedure", "stored deck")
                keys("Tab", "Tab")
                expect("Previous  /  1", "Current  /  2")
                tm("resize-window", "-x", "40", "-y", "12")
                expect("Current  /  2")
                keys("PageDown", "PageDown")
                expect("reload the", "current state.")
                keys("F2")
                expect("Reject skips lesson", "Procedure  /  2")
                keys("Escape")
                time.sleep(.12)
                tm("resize-window", "-x", "110", "-y", "32")
                expect("Revised procedure")
                keys("F2", "k")
                expect("Keep procedure.", "No live data changed")
                keys("Enter")
            elif flag == "--slow":
                keys("Narrow the scope", "Enter")
                expect("Esc cancel")
                keys("Escape")
                expect("no decision made", "Narrow the scope")
                tm("resize-window", "-x", "30", "-y", "9")
                expect("Resize")
                tm("resize-window", "-x", "80", "-y", "24")
                expect("Narrow the scope")
                keys("C-q")
            else:
                keys("F2", "r")
                expect("Reject procedure.", "No live data changed")
                keys("Enter")
            expect("\nCLOSED")
        print("Terminal checks passed")
    finally:
        tm("kill-server")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        exercise(Path(temp))

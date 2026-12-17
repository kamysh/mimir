#!/usr/bin/env python3
"""Mimir Judge interaction prototype. All responses and decisions are local."""
import argparse
import curses as c
import textwrap
import time
import unicodedata

BASE = ("When a status request finds an interrupted deck preparation, mark it failed "
        "only if its phase and timestamp still match the read. If the update misses, "
        "reload the current state.")
SCOPE = "For the deck status handler, "
NARROW = (SCOPE + "a delayed request must leave a newer retry alone. Match both the "
          "observed phase and timestamp before marking failure. Reload on a mismatch.")
TEST = ("Test the deck status handler by pausing a status request, retrying preparation, "
        "then resuming the old request. Verify both the response and the stored deck "
        "still show the new preparation.")
OPENING = [
    ("What happened", "A delayed status request marked a newer deck retry as failed. "
     "The fixed handler left the retry intact."),
    ("Why the judge stopped", "The judge was asked for a preview. Its tool said it would "
     "save immediately, so the judge stopped before calling it. No lesson was saved."),
    ("Proposed procedure  /  1", BASE),
    ("Judge", "The test covers this handler. Is this worth remembering for future deck fixes? "
     "Ask me about the evidence or suggest a change."),
]
EVIDENCE = [
    ("Source  /  revision 1", "d096b7d2-904a-482a-92ee-f70295ade501"),
    ("01   Reproduction", "Two HTTP status requests saw an interrupted preparation. "
     "One closed it. The host retried. In disposable PostgreSQL the delayed request "
     "then changed that newer preparation to failed."),
    ("02   Fix  /  0aaadd75e", "The conditional update checks the observed timestamp and phase. "
     "If it does not match, the handler reads the current record again."),
    ("03   Verification", "The delayed read returned preparing and the newer record survived. "
     "Snapshot integration, both shutdown settlement cases and the Agda observation check passed."),
    ("Limits", "This incident supports a procedure for the deck handler. No independent "
     "document passage was identified for a broader belief."),
    ("Judge attempt", "The model described the conflict between preview and saving twice. "
     "It made zero tool calls. That explains the missing submission."),
]


def respond(message, current):
    """Scripted turns exercise the interaction without contacting a provider."""
    q = message.casefold()
    if any(x in q for x in ("belief", "general", "every", "always")):
        return ("I have evidence for this handler only. A new belief needs an independently "
                "supporting document passage. I have none here. The procedure is still available.", None)
    if any(x in q for x in ("stop", "judge", "submit", "tool")):
        return ("The tool description promised an immediate write. I needed a preview. "
                "That conflict explains why I stopped. You do not need to repair the tool.", None)
    if any(x in q for x in ("narrow", "scope", "only", "specific")):
        return ("I made the scope explicit and named the retry that must be protected.", NARROW)
    if "test" in q and any(x in q for x in ("instead", "focus", "make", "remember", "suggest")):
        return ("I changed the lesson from implementation advice to a regression test.", TEST)
    if "original" in q:
        return ("Here is the original procedure.", BASE)
    if current == TEST and any(x in q for x in ("both", "why", "stored")):
        return ("A correct response alone could hide a damaged record. Checking the "
                "stored state too catches the stale write that broke the retry.", None)
    if any(x in q for x in ("phase", "timestamp", "both", "why", "retry")):
        return ("The retry can also be in the preparing phase. Checking phase alone can "
                "match that newer attempt. The observed timestamp distinguishes the two "
                "in this trace. A missed update means the old read is stale.", None)
    if any(x in q for x in ("evidence", "test", "proof", "how", "show")):
        return ("Before the fix the old request failed the new retry. After 0aaadd75e, "
                "both the HTTP response and stored record showed preparing. "
                "Open Evidence for the sequence.", None)
    return ("This demo has scripted replies. Try “Why both checks?”, “Narrow the scope”, "
            "“Focus on the test instead”, “New belief?” or “Restore original”.", None)


class Session:
    def __init__(self, fail_once=False, delay=1.1):
        self.chat = OPENING.copy()
        self.versions = [BASE]
        self.state = "reading"
        self.turn = 0
        self.fail_once = fail_once
        self.delay = delay
        self.message = ""
        self.cursor = 0
        self.notice = ""
        self.page = self.offset = 0

    def compose(self, text):
        self.message = text
        self.cursor = len(text)

    def send(self, now):
        if self.state not in ("reading", "failed") or not self.message.strip():
            return
        self.turn += 1
        self.started = now
        self.state = "waiting"
        self.page = self.offset = 0
        self.notice = ""

    def finish(self, turn, error=False):
        if self.state != "waiting" or turn != self.turn:
            return
        if error:
            self.state = "failed"
            return
        answer, lesson = respond(self.message, self.versions[-1])
        self.chat.extend([("You", self.message), ("Judge", answer)])
        if lesson and lesson != self.versions[-1]:
            self.versions.append(lesson)
            self.chat.append((f"Revised procedure  /  {len(self.versions)}", lesson))
            self.notice = "Updated · Tab to compare versions"
        elif lesson:
            self.notice = "Already showing that version"
        else:
            self.notice = "Procedure unchanged"
        self.compose("")
        self.state = "reading"
        self.page = self.offset = 0

    def tick(self, now):
        if self.state == "waiting" and now - self.started >= self.delay:
            self.finish(self.turn, self.fail_once)
            self.fail_once = False

    def blocks(self):
        if self.state in ("confirming", "done"):
            blocks = [(f"Procedure  /  {len(self.versions)}", self.versions[-1])]
            if self.state == "done":
                return blocks + [("Simulated decision", self.notice)]
            return blocks + [("Keep", "Remember this exact procedure for future use."),
                             ("Reject", "Learn nothing from this case. Keep the original incident."),
                             ("Go back", "Continue discussing or leave the case pending.")]
        if self.page == 1:
            return EVIDENCE
        if self.page == 2:
            items = [(f"Current  /  {len(self.versions)}", self.versions[-1])]
            if len(self.versions) == 1:
                items.append(("No revisions yet", "Try “Focus on the test instead”."))
            items.extend((f"Previous  /  {i}", self.versions[i-1])
                         for i in range(len(self.versions)-1, 0, -1))
            return items
        return self.chat

    def key(self, k, now, step):
        if k == "\x11":  # Ctrl-Q
            return False
        if k in (c.KEY_PPAGE, c.KEY_NPAGE, c.KEY_UP, c.KEY_DOWN):
            self.offset += {c.KEY_PPAGE: step, c.KEY_NPAGE: -step,
                            c.KEY_UP: 1, c.KEY_DOWN: -1}[k]
        elif self.state == "done":
            if k in ("\n", "\x1b"):
                return False
        elif k == "\x1b":
            if self.state != "reading":
                self.notice = "Back to discussion · no decision made"
                self.state = "reading"
                self.page = self.offset = 0
            elif self.page:
                self.page = self.offset = 0
            else:
                return False
        elif self.state == "confirming":
            if k in ("k", "r"):
                self.notice = ("Keep procedure." if k.lower() == "k" else "Reject procedure.") + " No live data changed."
                self.state = "done"
                self.offset = 0
        elif k == "\t":
            self.page = (self.page + 1) % 3
            self.offset = 0
        elif self.state == "waiting":
            pass
        elif k in ("\r", "\n", c.KEY_ENTER):
            self.send(now)
        elif self.state == "failed":
            pass
        elif k in (c.KEY_F2, "\x04"):
            if self.message:
                self.notice = "Unsent · Enter sends · Ctrl-U clears"
            else:
                self.state = "confirming"
                self.offset = 0
        elif k == c.KEY_LEFT:
            self.cursor = max(0, self.cursor - 1)
        elif k == c.KEY_RIGHT:
            self.cursor = min(len(self.message), self.cursor + 1)
        elif k in (c.KEY_HOME, "\x01"):
            self.cursor = 0
        elif k in (c.KEY_END, "\x05"):
            self.cursor = len(self.message)
        elif k == "\x15":
            self.compose("")
            self.notice = ""
        elif k in (c.KEY_BACKSPACE, "\x7f", "\b") and self.cursor:
            self.cursor -= 1
            self.message = self.message[:self.cursor] + self.message[self.cursor+1:]
        elif k == c.KEY_DC:
            self.message = self.message[:self.cursor] + self.message[self.cursor+1:]
        elif isinstance(k, str) and k.isprintable():
            self.message = self.message[:self.cursor] + k + self.message[self.cursor:]
            self.cursor += 1
            self.page = self.offset = 0
            self.notice = ""
        return True


def width(s):
    return sum(0 if unicodedata.combining(ch) else
               2 if unicodedata.east_asian_width(ch) in ("W", "F") else 1 for ch in s)


def clip(text, size):
    used = 0
    for i, ch in enumerate(text):
        used += width(ch)
        if used > size:
            return text[:i]
    return text


def wrap(text, size):
    for line in textwrap.wrap(text, size):
        while width(line) > size:
            part = clip(line, size)
            yield part
            line = line[len(part):]
        yield line


def render(screen, s, now):
    h, w = screen.getmaxyx()
    screen.erase()
    c.curs_set(0)
    bold = c.A_BOLD
    teal, gold, green = [c.color_pair(i) if c.has_colors() else bold for i in (1, 2, 3)]
    left = max(1, (w - 92) // 2)
    size = w - 2 * left

    def put(row, text, style=0, col=left):
        screen.addstr(row, col, clip(text, w - col - 1), style)

    if w < 40 or h < 12:
        if h > 1 and w > 2:
            put(0, "Resize to 40x12 · Ctrl-Q exits", bold, 0)
        screen.refresh()
        return 1
    put(0, "MIMIR  /  JUDGE", teal | bold)
    put(0, "SIMULATION", gold | bold, w - left - 10)
    deciding = s.state in ("confirming", "done")
    if deciding:
        put(1, "Deck retry   /   " + ("Decision" if s.state == "confirming" else "Finished"), bold)
    else:
        pos = left
        for i, label in enumerate(("Dialogue", "Evidence", "Changes")):
            put(1, f" {label} ", c.A_REVERSE | bold if i == s.page else c.A_DIM, pos)
            pos += len(label) + 3
        if size >= 56:
            put(1, "Deck retry   /   v1", c.A_DIM, w - left - 19)

    slots = h - 6
    lines = []
    for title, para in s.blocks():
        if lines and h >= 22:
            lines.append(("", 0))
        color = gold if title.startswith("Why") else green if title.startswith(
            ("Current", "Proposed", "Revised", "Procedure", "Keep")) else teal
        lines.append((title, bold | color))
        lines.extend((line, 0) for line in wrap(para, size - 2))
    # Chat follows the newest turn. Reference and decision pages start at the top.
    limit = max(0, len(lines) - slots)
    chat = not deciding and s.page == 0 and len(s.chat) > len(OPENING)
    s.offset = min(limit, max(0, s.offset)) if chat else max(-limit, min(0, s.offset))
    start = limit - s.offset if chat else -s.offset
    for row, (line, style) in enumerate(lines[start:start+slots], 3):
        put(row, line, style, left if style else left+1)
    bar = "─" * size
    if limit:
        tag = f" ↑↓ {start+1}–{start+slots}/{len(lines)} "
        bar = bar[:-len(tag)] + tag
    put(2, bar, c.A_DIM)
    compact = size < 65
    if compact and not s.notice and not s.page:
        status = "Try “Why both checks?”"
    status = s.notice or "Try “Why both checks?” or “Focus on the test instead”"
    if s.page:
        status = "Esc returns to the conversation"
    hints = ("Tab views  F2 decide  Esc back/quit" if compact else
             "Enter send   Tab views   ↑↓ scroll   F2 decide   Esc back/quit")
    if s.state == "confirming":
        put(h-3, "Keep this exact procedure?", bold | teal)
        put(h-2, "K  Keep      R  Reject      Esc  Back", bold)
        hints = "Reject skips lesson · incident stays"
    elif s.state == "done":
        put(h-3, s.notice, green)
        hints = "Enter close"
    else:
        if s.state == "waiting":
            elapsed = now - s.started
            status = "◐◓◑◒"[int(elapsed*6) % 4] + f" Judge is responding · {elapsed:.1f}s"
            hints = "Esc cancel   Tab views   Ctrl-Q quit"
        elif s.state == "failed":
            status = "Judge disconnected · message retained"
            hints = "Enter retry   Esc edit   Ctrl-Q quit"
        put(h-3, status, gold if s.state != "reading" else teal)
        put(h-2, "› ", bold | teal)
        before = s.message[:s.cursor]
        before = before[-size:]
        while width(before) > size - 4:
            before = before[1:]
        visible = before + s.message[s.cursor:]
        put(h-2, clip(visible, size-2) if visible else "Ask the judge…",
            0 if visible else c.A_DIM, left+2)
    put(h-1, hints, c.A_DIM)
    if s.state == "reading":
        screen.move(h-2, left+2+width(before))
        c.curs_set(1)
    screen.refresh()
    return slots - 1


def main(screen, session):
    c.raw()
    c.set_escdelay(30)
    if c.has_colors():
        c.use_default_colors()
        for i, color in enumerate((c.COLOR_CYAN, c.COLOR_YELLOW, c.COLOR_GREEN), 1):
            c.init_pair(i, color, -1)
    while True:
        now = time.monotonic()
        session.tick(now)
        step = render(screen, session, now)
        screen.timeout(100 if session.state == "waiting" else -1)
        try:
            key = screen.get_wch()
        except c.error:
            continue
        if screen.getmaxyx()[0] < 12 or screen.getmaxyx()[1] < 40:
            if key in ("\x11", "\x1b"):
                return
            continue
        if key == "\x03" or not session.key(key, time.monotonic(), step):
            return


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fail-once", action="store_true", help="Disconnect on first reply")
    parser.add_argument("--slow", action="store_true", help="Simulate a slow judge")
    args = parser.parse_args()
    try:
        c.wrapper(main, Session(args.fail_once, 15 if args.slow else 1.1))
    except KeyboardInterrupt:
        pass

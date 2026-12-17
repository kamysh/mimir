# Mimir Judge conversation prototype

Run `python3 tools/judge-tui/judge.py` from the Mimir worktree in a UTF-8
terminal with Python curses. The prototype uses a copy of the deck retry
incident and scripted replies. It never connects to Mimir or a model.
Closing it forgets the whole conversation and any decision.

- Type a question and press Enter. Try “Why both checks?”, “Narrow the scope”,
  “Focus on the test instead”, “Restore original”, or “New belief?”.
- Tab cycles through dialogue, evidence, and previous versions. Arrow keys
  and Page Up or Page Down scroll. Escape returns to the conversation.
- F2 (or Ctrl-D) displays the exact procedure. K simulates keeping it and
  R simulates rejecting the lesson while retaining the incident. Escape
  returns without deciding. Ctrl-Q exits anywhere.
- Use `--slow` to try cancelling with Escape or `--fail-once` to try retrying
  with Enter. Escape after a failure lets you edit the retained message.

Run `python3 -B tools/judge-tui/test_judge.py` for state tests and
`python3 -B tools/judge-tui/terminal_test.py` for a private tmux terminal test.
The interaction contract lives in `spec/Mimir/JudgeConversation.agda`.

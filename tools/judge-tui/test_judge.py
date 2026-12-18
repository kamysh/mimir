import unittest

from judge import BASE, NARROW, TEST, Session


class Conversation(unittest.TestCase):
    def setUp(self):
        self.s = Session()

    def send(self, msg):
        self.s.compose(msg)
        self.s.key("\n", 0, 5)

    def key(self, key):
        return self.s.key(key, 0, 5)

    def test_old_reply_before_and_after_retry(self):
        self.send("Narrow this")
        old = self.s.turn
        self.key("\x1b")
        self.s.finish(old)
        self.assertEqual(self.s.versions, [BASE])
        self.send("Focus on the test instead")
        self.s.finish(old)
        self.assertEqual(self.s.state, "waiting")
        self.s.tick(2)
        self.assertEqual(self.s.versions, [BASE, TEST])
        self.send("Why both?")
        self.s.tick(2)
        self.assertIn("damaged record", self.s.chat[-1][1])
        self.assertEqual(self.s.versions, [BASE, TEST])

    def test_failure_keeps_history_and_input(self):
        self.send("Narrow this")
        self.s.tick(2)
        self.s.fail_once = True
        self.send("Why?")
        self.s.tick(2)
        self.key("\x04")
        self.assertEqual(self.s.state, "failed")
        self.assertEqual(self.s.message, "Why?")
        self.assertEqual(self.s.versions, [BASE, NARROW])
        self.key("\n")
        self.s.tick(2)
        self.assertEqual(self.s.state, "reading")
        self.assertEqual(self.s.chat.count(("You", "Why?")), 1)

    def test_unsubmitted_text_and_waiting_block_decision(self):
        self.key("k")
        self.key("\x04")
        self.assertEqual(self.s.state, "reading")
        self.key("\n")
        self.key("\x04")
        self.assertEqual(self.s.state, "waiting")

    def test_only_explicit_choice_and_current_lesson(self):
        self.send("Narrow the scope")
        self.s.tick(2)
        self.key("\x04")
        self.key("\n")
        self.assertEqual(self.s.state, "confirming")
        self.key("\x1b")
        self.send("Focus on the test instead")
        self.s.tick(2)
        self.key("\x04")
        self.assertEqual(self.s.blocks()[0][1], TEST)
        self.key("k")
        self.assertEqual(self.s.state, "done")
        self.assertEqual(self.s.blocks()[0][1], TEST)

    def test_no_fabricated_belief(self):
        self.send("Make this a belief")
        self.s.tick(2)
        self.assertIn("passage", self.s.chat[-1][1])
        self.assertEqual(self.s.versions, [BASE])


if __name__ == "__main__":
    unittest.main()

"""Offline checkpoint-browser coverage fixtures."""
from pathlib import Path
from unittest import TestCase
from unittest.mock import patch

from check_checkpoint_folder_browser import check_browser, tracked_checkpoint_dirs


class BrowserTests(TestCase):
    def test_nested_historical_directories_and_receipts_not_counted(self):
        text = ("# Browser\n\nThere are (2 folders).\n\n## Jump to a problem\n"
                "| [First](first/) | [Original receipt](first/old/README.md) |\n"
                "| [Second](second/) | [Nested folder](second/historical/) |\n")
        self.assertEqual(check_browser(text, {"first", "second"}), [])

    def test_missing_extra_repeated_and_stale_count_fail(self):
        text = ("# Browser\nThere are (3 folders).\n## Jump to a problem\n"
                "[First](first/)\n[Duplicate](first/)\n[Unknown](unknown/)\n")
        result = check_browser(text, {"first", "second"})
        self.assertEqual(len(result), 4)
        for label in ("missing", "not current", "duplicate", "count"):
            self.assertTrue(any(label in error for error in result), result)

    def test_new_folder_does_not_hide_behind_frozen_nested_snapshot(self):
        text = ("# Browser\nThere are (1 folders).\n## Jump to a problem\n"
                "[First](first/) [Old snapshot](first/new-checkpoint/)\n")
        errors = check_browser(text, {"first", "new-checkpoint"})
        self.assertTrue(any("new-checkpoint" in error for error in errors))

    def test_git_tree_lookup_is_not_recursive(self):
        tree = (b"040000 tree " + b"1" * 40 + b"\tfirst\0"
                b"040000 tree " + b"2" * 40 + b"\tsecond\0")
        commit = "3" * 40
        with patch("subprocess.check_output", side_effect=[commit + "\n", tree]) as git:
            self.assertEqual(tracked_checkpoint_dirs(Path("/repository"), "HEAD"), {"first", "second"})
            args = git.call_args.args[0]
            self.assertIn("-d", args)
            self.assertNotIn("-r", args)
            self.assertEqual(args[-1], commit + ":research/checkpoints")

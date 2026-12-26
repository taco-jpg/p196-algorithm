"""Safety checks for the authorized, lease-protected branch retirement."""
import copy
from datetime import datetime, timezone
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest import mock

import retire_consolidated_branches as retire


MAIN_SHA = "1" * 40
OLD_SHA = "2" * 40
NEW_SHA = "3" * 40
ROW = {"name": "research/example", "head": OLD_SHA}
RECEIPT = {"schema_version": 1, "snapshot_main": MAIN_SHA, "branches": [ROW]}
REF_INDEPENDENT_RUN = {"id": 51596565690, "attempt": 1, "head_sha": OLD_SHA,
                 "path": ".github/workflows/organization-archive-serial-continuation.yml",
                 "head_branch": "maintenance/archive-parallel-20261223", "event": "push", "remote_write_target": "none"}


class ReceiptSafetyTests(unittest.TestCase):
    def test_rejects_unsafe_refs_before_any_git_operations(self):
        for name in ("--delete", "refs/../main", "research//x", "research/x.lock", "research/x.",
                     "research/.hidden", "research/@{0}", "research/x;touch-file", "HEAD", "a\nb"):
            data = copy.deepcopy(RECEIPT)
            data["branches"][0]["name"] = name
            # Exercise the original validator with all external commands mocked.
            with self.subTest(name=name), \
                    mock.patch.object(retire, "RETIREMENT_APPLY_PAUSED", False), \
                    mock.patch.object(retire, "command") as command:
                with self.assertRaises(retire.Refusal):
                    retire.execute(data, apply=True)
                command.assert_not_called()

    def test_rejects_duplicates_and_invalid_hashes(self):
        for rows in ([ROW, ROW], [{"name": ROW["name"], "head": "main"}]):
            with self.assertRaises(retire.Refusal):
                retire.validate_receipt({**RECEIPT, "branches": rows})

    def test_rejects_incomplete_or_duplicate_ref_independent_run_exceptions(self):
        for runs in ([{"id": 42}], [REF_INDEPENDENT_RUN, REF_INDEPENDENT_RUN], {"id": 42}):
            # Exercise the original validator with all external commands mocked.
            with self.subTest(runs=runs), \
                    mock.patch.object(retire, "RETIREMENT_APPLY_PAUSED", False), \
                    mock.patch.object(retire, "command") as command:
                with self.assertRaises(retire.Refusal):
                    retire.execute({**RECEIPT, "ref_independent_runs": runs}, apply=True)
                command.assert_not_called()

    def test_main_is_never_a_deletion_candidate(self):
        main = {"name": "main", "head": MAIN_SHA}
        self.assertEqual(retire.disposition(main, {"main": MAIN_SHA}, set(), MAIN_SHA), "retained_main")
        with self.assertRaises(retire.Refusal):
            retire.deletion_command([main])

    def test_only_exact_preserved_idle_tip_is_eligible(self):
        calls = []
        def ancestry(a, b):
            calls.append((a, b))
            return True
        self.assertEqual(retire.disposition(ROW, {}, set(), MAIN_SHA, ancestry), "already_absent")
        self.assertEqual(retire.disposition(ROW, {ROW["name"]: NEW_SHA}, set(), MAIN_SHA, ancestry), "skipped_changed_head")
        self.assertEqual(retire.disposition(ROW, {ROW["name"]: OLD_SHA}, {ROW["name"]}, MAIN_SHA, ancestry), "skipped_active_workflow")
        self.assertEqual(calls, [])
        self.assertEqual(retire.disposition(ROW, {ROW["name"]: OLD_SHA}, set(), MAIN_SHA, lambda *_: False), "skipped_not_preserved")
        self.assertEqual(retire.disposition(ROW, {ROW["name"]: OLD_SHA}, set(), MAIN_SHA, ancestry), "eligible")
        self.assertEqual(calls, [(OLD_SHA, MAIN_SHA)])

    def test_deletion_is_atomic_and_uses_an_explicit_lease_per_ref(self):
        second = {"name": "maintenance/example", "head": NEW_SHA}
        args = retire.deletion_command([ROW, second])
        self.assertEqual(args, [
            "git", "push", "--atomic", "--porcelain",
            f"--force-with-lease=refs/heads/research/example:{OLD_SHA}",
            f"--force-with-lease=refs/heads/maintenance/example:{NEW_SHA}",
            "origin", ":refs/heads/research/example", ":refs/heads/maintenance/example",
        ])
        self.assertNotIn("--force", args)

    def test_commands_never_use_a_shell_or_leak_captured_output(self):
        result = subprocess.CompletedProcess(["git"], 1, "secret-output", "secret-error")
        with mock.patch.object(retire.subprocess, "run", return_value=result) as run:
            with self.assertRaises(retire.Refusal) as failure:
                retire.command(["git", "push", "origin", ":refs/heads/research/example"])
            self.assertFalse(run.call_args.kwargs["shell"])
            self.assertIsInstance(run.call_args.args[0], list)
            self.assertNotIn("secret", str(failure.exception))

    def test_repository_guard_rejects_unrelated_or_misleading_hosts(self):
        for url in ("https://github.com.example/taco-jpg/p196-algorithm.git",
                    "https://github.com/another/repository.git",
                    "http://github.com/taco-jpg/p196-algorithm.git"):
            self.assertFalse(retire.expected_remote(url))
        self.assertTrue(retire.expected_remote("https://github.com/taco-jpg/p196-algorithm.git"))
        self.assertTrue(retire.expected_remote("git@github.com:taco-jpg/p196-algorithm.git"))


class RuntimeSafetyTests(unittest.TestCase):
    def run_cleanup(self, *, apply, head_views, busy_views=None, push_rc=0, receipt=None):
        commands = []
        def command(args, *, check=True):
            commands.append(args)
            if args[:2] == ["git", "rev-parse"]:
                return subprocess.CompletedProcess(args, 0, MAIN_SHA + "\n", "")
            if args[:2] == ["git", "push"]:
                return subprocess.CompletedProcess(args, push_rc, "", "")
            return subprocess.CompletedProcess(args, 0, "", "")
        # Unpause only the retained algorithm fixture; every external operation is mocked.
        # Dry-run cases retain the real default-on pause.
        with mock.patch.object(retire, "RETIREMENT_APPLY_PAUSED",
                               False if apply else retire.RETIREMENT_APPLY_PAUSED), \
                mock.patch.object(retire, "check_repository"), \
                mock.patch.object(retire, "command", side_effect=command), \
                mock.patch.object(retire, "ancestor", return_value=True), \
                mock.patch.object(retire, "remote_heads", side_effect=head_views), \
                mock.patch.object(retire, "active_branches", side_effect=busy_views or [set(), set()]):
            result = retire.execute(copy.deepcopy(RECEIPT if receipt is None else receipt), apply=apply)
        return result, commands

    def test_dry_run_never_pushes(self):
        result, calls = self.run_cleanup(apply=False, head_views=[{"main": MAIN_SHA, ROW["name"]: OLD_SHA}])
        self.assertEqual(result["branches"][0]["status"], "would_delete")
        self.assertFalse(any(args[:2] == ["git", "push"] for args in calls))

    def test_tip_move_between_plan_and_push_is_retained(self):
        result, calls = self.run_cleanup(apply=True, head_views=[
            {"main": MAIN_SHA, ROW["name"]: OLD_SHA},
            {"main": MAIN_SHA, ROW["name"]: NEW_SHA},
            {"main": MAIN_SHA, ROW["name"]: NEW_SHA},
        ])
        self.assertEqual(result["branches"][0]["status"], "skipped_changed_head")
        self.assertFalse(any(args[:2] == ["git", "push"] for args in calls))

    def test_new_active_workflow_between_plan_and_push_is_retained(self):
        result, calls = self.run_cleanup(apply=True, head_views=[
            {"main": MAIN_SHA, ROW["name"]: OLD_SHA},
            {"main": MAIN_SHA, ROW["name"]: OLD_SHA},
            {"main": MAIN_SHA, ROW["name"]: OLD_SHA},
        ], busy_views=[set(), {ROW["name"]}])
        self.assertEqual(result["branches"][0]["status"], "skipped_active_workflow")
        self.assertFalse(any(args[:2] == ["git", "push"] for args in calls))

    def test_main_move_stops_remaining_retirement(self):
        result, calls = self.run_cleanup(apply=True, head_views=[
            {"main": MAIN_SHA, ROW["name"]: OLD_SHA},
            {"main": NEW_SHA, ROW["name"]: OLD_SHA},
            {"main": NEW_SHA, ROW["name"]: OLD_SHA},
        ])
        self.assertEqual(result["branches"][0]["status"], "skipped_main_moved")
        self.assertFalse(any(args[:2] == ["git", "push"] for args in calls))

    def test_success_is_read_back_before_claiming_deletion(self):
        result, calls = self.run_cleanup(apply=True, head_views=[
            {"main": MAIN_SHA, ROW["name"]: OLD_SHA},
            {"main": MAIN_SHA, ROW["name"]: OLD_SHA},
            {"main": MAIN_SHA},
            {"main": MAIN_SHA},
        ])
        self.assertEqual(result["branches"][0]["status"], "deleted")
        self.assertEqual(result["status"], "complete")
        self.assertEqual(sum(args[:2] == ["git", "push"] for args in calls), 1)

    def test_rejected_push_is_not_retried_or_reported_as_deleted(self):
        refs = {"main": MAIN_SHA, ROW["name"]: OLD_SHA}
        result, calls = self.run_cleanup(apply=True, head_views=[refs, refs, refs, refs], push_rc=1)
        self.assertEqual(result["branches"][0]["status"], "not_deleted_push_rejected")
        self.assertEqual(result["status"], "partial")
        self.assertEqual(sum(args[:2] == ["git", "push"] for args in calls), 1)

    def test_unknown_ancestry_error_fails_closed(self):
        with mock.patch.object(retire, "command", return_value=subprocess.CompletedProcess([], 128, "", "")):
            with self.assertRaises(retire.Refusal):
                retire.ancestor(OLD_SHA, MAIN_SHA)

    def test_workflow_lookup_fails_closed_on_malformed_response(self):
        with mock.patch.object(retire, "command", return_value=subprocess.CompletedProcess([], 0, "not JSON\n", "")):
            with self.assertRaises(retire.Refusal):
                retire.active_branches()

    def test_current_cleanup_run_is_excluded_but_other_active_runs_remain(self):
        output = "\n".join(json.dumps(row) for row in [
            [42, 1, OLD_SHA, ".github/workflows/cleanup.yml", retire.CONSOLIDATION_BRANCH, "pull_request", "in_progress"],
            [43, 1, NEW_SHA, ".github/workflows/research.yml", ROW["name"], "push", "in_progress"],
        ])
        with mock.patch.dict(retire.os.environ, {"GITHUB_RUN_ID": "42"}), \
                mock.patch.object(retire, "command", return_value=subprocess.CompletedProcess([], 0, output, "")):
            self.assertEqual(retire.active_branches(), {ROW["name"]})

    def test_unrecorded_remote_branch_makes_dry_run_partial(self):
        refs = {"main": MAIN_SHA, ROW["name"]: OLD_SHA, "research/unrecorded": NEW_SHA}
        result, calls = self.run_cleanup(apply=False, head_views=[refs])
        self.assertEqual(result["status"], "partial")
        self.assertEqual(result["branches"][-1], {
            "name": "research/unrecorded", "head": NEW_SHA, "status": "skipped_unrecorded_branch",
        })
        self.assertFalse(any(args[:2] == ["git", "push"] for args in calls))

    def test_branch_created_during_cleanup_prevents_complete_status(self):
        refs = {"main": MAIN_SHA, ROW["name"]: OLD_SHA}
        result, calls = self.run_cleanup(apply=True, head_views=[
            refs, refs, {"main": MAIN_SHA}, {"main": MAIN_SHA, "research/new": NEW_SHA},
        ])
        self.assertEqual(result["status"], "partial")
        self.assertEqual(result["remaining_branches"], ["research/new"])
        self.assertEqual(result["branches"][-1]["status"], "skipped_unrecorded_branch")
        self.assertEqual(sum(args[:2] == ["git", "push"] for args in calls), 1)

    def test_reappeared_branch_is_not_reported_as_deleted(self):
        refs = {"main": MAIN_SHA, ROW["name"]: OLD_SHA}
        result, _ = self.run_cleanup(apply=True, head_views=[refs, refs, {"main": MAIN_SHA}, refs])
        self.assertEqual(result["status"], "partial")
        self.assertEqual(result["branches"][0]["status"], "skipped_reappeared_branch")


class RepairLeaseTests(unittest.TestCase):
    NOW = datetime(2026, 12, 24, 20, 30, tzinfo=timezone.utc)

    def lease(self, **changes):
        return {"head": OLD_SHA, "owner": 76, "event": 2424, "state": "active",
                "issued_at": "2026-12-24T20:00:00Z",
                "expires_at": "2026-12-24T21:00:00Z", **changes}

    def classify(self, lease):
        row = {**ROW, "active_repair_lease": lease}
        with mock.patch.object(retire, "datetime", wraps=datetime) as clock:
            clock.now.return_value = self.NOW
            return retire.disposition(row, {ROW["name"]: OLD_SHA}, set(), MAIN_SHA,
                                      lambda *_: True)

    def test_active_repair_survives_terminal_workflow_gap(self):
        self.assertEqual(self.classify(self.lease()), "retained_active_repair")

    def test_expired_released_and_mismatched_leases_restore_existing_policy(self):
        for lease in (self.lease(expires_at="2026-12-24T20:30:00Z"),
                      self.lease(state="released", release_event=2500),
                      self.lease(head=NEW_SHA)):
            with self.subTest(lease=lease):
                self.assertEqual(self.classify(lease), "eligible")

    def test_malformed_leases_fail_closed_for_their_branch(self):
        cases = [None, [], self.lease(owner=True), self.lease(event=0),
                 self.lease(state=[]), self.lease(head="main"),
                 self.lease(issued_at="2026-12-24Z"),
                 self.lease(expires_at="2026-12-24T23:00:00Z"),
                 self.lease(expires_at="2026-12-24T19:00:00Z"),
                 self.lease(state="released")]
        for lease in cases:
            with self.subTest(lease=lease):
                self.assertEqual(self.classify(lease), "retained_invalid_repair_lease")
                state, diagnostic = retire.repair_lease_state(
                    {**ROW, "active_repair_lease": lease}, now=self.NOW)
                self.assertEqual(state, "invalid")
                self.assertTrue(diagnostic)
        self.assertEqual(retire.disposition(ROW, {ROW["name"]: OLD_SHA}, set(),
                                           MAIN_SHA, lambda *_: True), "eligible")

    def run_mixed(self, lease):
        held = {**ROW, "active_repair_lease": lease}
        other = {"name": "research/unrelated-finished", "head": NEW_SHA}
        receipt = {**RECEIPT, "branches": [held, other]}
        before = {"main": MAIN_SHA, ROW["name"]: OLD_SHA, other["name"]: NEW_SHA}
        after = {"main": MAIN_SHA, ROW["name"]: OLD_SHA}
        with mock.patch.object(retire, "datetime", wraps=datetime) as clock:
            clock.now.return_value = self.NOW
            return RuntimeSafetyTests().run_cleanup(apply=True,
                head_views=[before, before, after, after], receipt=receipt)

    def test_valid_hold_does_not_block_unrelated_retirement_or_retry(self):
        result, calls = self.run_mixed(self.lease())
        self.assertEqual(result["status"], "deferred_active_repairs")
        self.assertEqual(result["branches"][0]["status"], "retained_active_repair")
        self.assertEqual(result["branches"][1]["status"], "deleted")
        pushes = [args for args in calls if args[:2] == ["git", "push"]]
        self.assertEqual(len(pushes), 1)
        self.assertNotIn(":refs/heads/" + ROW["name"], pushes[0])
        self.assertIn("--force-with-lease=refs/heads/research/unrelated-finished:" + NEW_SHA,
                      pushes[0])

    def test_invalid_hold_has_visible_branch_diagnostic_without_blocking_others(self):
        result, _ = self.run_mixed(self.lease(event=0))
        self.assertEqual(result["status"], "partial")
        self.assertEqual(result["branches"][0]["status"], "retained_invalid_repair_lease")
        self.assertTrue(result["branches"][0]["repair_lease_diagnostic"])
        self.assertEqual(result["branches"][1]["status"], "deleted")

    def test_expiry_does_not_bypass_ancestry_or_workflow_protection(self):
        row = {**ROW, "active_repair_lease": self.lease(expires_at="2026-12-24T20:30:00Z")}
        with mock.patch.object(retire, "datetime", wraps=datetime) as clock:
            clock.now.return_value = self.NOW
            self.assertEqual(retire.disposition(row, {ROW["name"]: OLD_SHA}, set(),
                MAIN_SHA, lambda *_: False), "skipped_not_preserved")
            self.assertEqual(retire.disposition(row, {ROW["name"]: OLD_SHA}, {ROW["name"]},
                MAIN_SHA, lambda *_: True), "skipped_active_workflow")

    def test_deferred_repair_cli_exits_successfully_without_retry_signal(self):
        with tempfile.TemporaryDirectory(prefix="p196-lease-cli-", dir="/tmp") as temporary:
            root = Path(temporary) / "checkout"
            root.mkdir()
            raw = json.dumps(RECEIPT) + "\n"
            (root / "receipt.json").write_text(raw)
            output = Path(temporary) / "result.json"
            result = {"status": "deferred_active_repairs"}
            with mock.patch.object(retire, "ROOT", root), \
                    mock.patch.object(retire, "command",
                        return_value=subprocess.CompletedProcess([], 0, raw, "")), \
                    mock.patch.object(retire, "execute", return_value=result):
                self.assertEqual(retire.main(["--receipt", "receipt.json", "--output", str(output)]), 0)
            self.assertEqual(json.loads(output.read_text()), result)


class RefIndependentRunTests(unittest.TestCase):
    def test_source_branch_publishers_cannot_receive_exception(self):
        for target in (None, 'source_branch', 'another_branch'):
            row = {**REF_INDEPENDENT_RUN, 'remote_write_target': target}
            with self.subTest(target=target), self.assertRaises(retire.Refusal):
                retire.ref_independent_run_keys([row])

    def test_reviewed_main_only_publisher_is_supported(self):
        row = {**REF_INDEPENDENT_RUN, 'remote_write_target': 'main'}
        self.assertEqual(len(retire.ref_independent_run_keys([row])), 1)

    def active(self, row, *, preserved=True, main_head=MAIN_SHA):
        output = json.dumps(row) + "\n"
        with mock.patch.dict(retire.os.environ, {"GITHUB_RUN_ID": "42"}), \
                mock.patch.object(retire, "command", return_value=subprocess.CompletedProcess([], 0, output, "")), \
                mock.patch.object(retire, "ancestor", return_value=preserved) as ancestry:
            result = retire.active_branches(ref_independent_runs=[REF_INDEPENDENT_RUN], main_head=main_head)
            ancestry.assert_called_once_with(REF_INDEPENDENT_RUN["head_sha"], main_head)
            return result

    def row(self):
        return [REF_INDEPENDENT_RUN[key] for key in ("id", "attempt", "head_sha", "path", "head_branch", "event")] + ["in_progress"]

    def test_exact_reviewed_attempt_with_preserved_source_is_excluded(self):
        self.assertEqual(self.active(self.row()), set())

    def test_nonancestor_ref_independent_source_remains_busy(self):
        self.assertEqual(self.active(self.row(), preserved=False), {REF_INDEPENDENT_RUN["head_branch"]})

    def test_any_changed_identity_field_keeps_the_run_busy(self):
        replacements = [51596565691, 2, NEW_SHA, ".github/workflows/other.yml", "research/other", "workflow_dispatch"]
        for index, value in enumerate(replacements):
            row = self.row()
            row[index] = value
            with self.subTest(index=index):
                self.assertEqual(self.active(row), {row[4]})

    def test_exception_requires_a_current_main_identity(self):
        with mock.patch.object(retire, "command") as command:
            with self.assertRaises(retire.Refusal):
                retire.active_branches(ref_independent_runs=[REF_INDEPENDENT_RUN])
            command.assert_not_called()


class MergedPullRequestTests(unittest.TestCase):
    def response(self):
        return {"merged": True,
                "base": {"ref": "main", "repo": {"full_name": retire.REPOSITORY}},
                "head": {"ref": retire.CONSOLIDATION_BRANCH, "sha": OLD_SHA,
                         "repo": {"full_name": retire.REPOSITORY}}}

    def invoke(self, data):
        with mock.patch.object(retire, "command", return_value=subprocess.CompletedProcess([], 0, json.dumps(data), "")) as command:
            result = retire.merged_pr_branch(42)
            self.assertIn(f"repos/{retire.REPOSITORY}/pulls/42", command.call_args.args[0])
            return result

    def test_accepts_only_the_exact_merged_consolidation_head(self):
        self.assertEqual(self.invoke(self.response()), {
            "name": retire.CONSOLIDATION_BRANCH, "head": OLD_SHA, "merged_pr": 42,
        })

    def test_unmerged_foreign_or_unrelated_pr_is_refused(self):
        cases = []
        data = self.response(); data["merged"] = False; cases.append(data)
        data = self.response(); data["base"]["ref"] = "release"; cases.append(data)
        data = self.response(); data["head"]["ref"] = "research/unrelated"; cases.append(data)
        data = self.response(); data["head"]["repo"]["full_name"] = "another/fork"; cases.append(data)
        data = self.response(); data["base"]["repo"]["full_name"] = "another/base"; cases.append(data)
        data = self.response(); data["head"]["sha"] = "main"; cases.append(data)
        data = self.response(); data["head"]["repo"] = None; cases.append(data)
        for data in cases:
            with self.subTest(data=data), self.assertRaises(retire.Refusal):
                self.invoke(data)

    def test_invalid_pr_number_cannot_reach_the_api(self):
        for number in (-1, 0, "42", True):
            with self.subTest(number=number), mock.patch.object(retire, "command") as command:
                with self.assertRaises(retire.Refusal):
                    retire.merged_pr_branch(number)
                command.assert_not_called()


class TemporaryApplyPauseTests(unittest.TestCase):
    def test_default_pause_refuses_before_validation_or_operations(self):
        self.assertIs(retire.RETIREMENT_APPLY_PAUSED, True)
        for merged_pr in (None, 488):
            with self.subTest(merged_pr=merged_pr), \
                    mock.patch.object(retire, "validate_receipt") as validation, \
                    mock.patch.object(retire, "check_repository") as repository, \
                    mock.patch.object(retire, "command") as command, \
                    mock.patch.object(retire, "merged_pr_branch") as pull_request, \
                    mock.patch.object(retire, "remote_heads") as heads, \
                    mock.patch.object(retire, "active_branches") as busy, \
                    mock.patch.object(retire, "deletion_command") as deletion:
                with self.assertRaisesRegex(
                        retire.Refusal, r"^Retirement apply is temporarily paused pending active-research ownership protection$"):
                    retire.execute(copy.deepcopy(RECEIPT), apply=True, merged_pr=merged_pr)
                for operation in (validation, repository, command, pull_request, heads, busy, deletion):
                    operation.assert_not_called()

    def test_cli_pause_retains_refused_receipt_and_exit_two(self):
        self.assertIs(retire.RETIREMENT_APPLY_PAUSED, True)
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary) / "checkout"
            root.mkdir()
            data = json.dumps(RECEIPT) + "\n"
            (root / "receipt.json").write_text(data, encoding="utf-8")
            output = Path(temporary) / "evidence" / "retirement.json"
            with mock.patch.object(retire, "ROOT", root), \
                    mock.patch.object(retire, "command",
                                      return_value=subprocess.CompletedProcess([], 0, data, "")) as command, \
                    mock.patch.object(retire, "check_repository") as repository, \
                    mock.patch("builtins.print") as printed:
                code = retire.main(["--receipt", "receipt.json", "--apply", "--merged-pr", "488",
                                    "--output", str(output)])
            result = json.loads(output.read_text(encoding="utf-8"))
            self.assertEqual(code, 2)
            self.assertEqual(result, {
                "schema_version": 1, "repository": retire.REPOSITORY, "status": "refused",
                "error": "Retirement apply is temporarily paused pending active-research ownership protection",
            })
            self.assertFalse(result["error"].startswith("Main moved"))
            command.assert_called_once_with(["git", "show", "HEAD:receipt.json"])
            repository.assert_not_called()
            printed.assert_called_once_with(json.dumps(
                {"status": result["status"], "error": result["error"]}, sort_keys=True))
            self.assertFalse(output.with_name(output.name + ".tmp").exists())


if __name__ == "__main__":
    unittest.main()

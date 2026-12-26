"""Real history/tree preservation and publication-race regression tests."""
import copy
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest import mock

import reconcile_consolidated_branches as reconcile


class HistoryDagTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="p196-reconcile-test-", dir="/tmp")
        self.addCleanup(self.temporary.cleanup)
        self.directory = Path(self.temporary.name)
        self.repo = self.directory / "repo"
        self.repo.mkdir()
        self.git("init", "-b", "main")
        self.git("config", "user.name", "Maintenance Test")
        self.git("config", "user.email", "maintenance@example.invalid")
        (self.repo / "accepted.lean").write_text("accepted main source\n")
        (self.repo / reconcile.RECEIPT).parent.mkdir(parents=True)
        (self.repo / reconcile.RECEIPT).write_text("{}\n")
        (self.repo / reconcile.HISTORY).write_text("# Earlier history\n")
        self.git("add", ".")
        self.git("commit", "-qm", "accepted main")
        self.base = self.git("rev-parse", "HEAD").stdout.strip()
        self.git("checkout", "-qb", "research/reduced")
        self.git("rm", "accepted.lean")
        (self.repo / "failed-candidate.lean").write_text("failed original source\n")
        self.git("add", ".")
        self.git("commit", "-qm", "reduced candidate tree")
        self.older = self.git("rev-parse", "HEAD").stdout.strip()
        (self.repo / "failed-candidate.lean").write_text("failed later source\n")
        self.git("commit", "-qam", "later candidate")
        self.newer = self.git("rev-parse", "HEAD").stdout.strip()
        self.git("checkout", "-q", "main")
        self.old = {"schema_version": 1, "repository": reconcile.retirement.REPOSITORY,
                    "snapshot_main": self.base, "initial_main": self.base,
                    "branches": [{"name": "research/reduced", "head": self.older,
                                  "observed_heads": [self.older], "review_note": "retain exact record"}],
                    "ref_independent_runs": []}
        self.root = mock.patch.object(reconcile, "ROOT", self.repo)
        self.root.start()
        self.addCleanup(self.root.stop)
        self.allowed = mock.patch.object(reconcile, "ALLOWED_PATHS", frozenset((reconcile.RECEIPT, reconcile.HISTORY)))
        self.allowed.start()
        self.addCleanup(self.allowed.stop)

    def git(self, *args, check=True):
        result = subprocess.run(["git", *args], cwd=self.repo, capture_output=True, text=True, shell=False)
        if check and result.returncode:
            self.fail(result.stderr)
        return result

    def candidate(self):
        heads = {"main": self.base, "research/reduced": self.newer}
        frozen = reconcile.receipt_heads(self.old) | set(heads.values())
        parents = [self.base, *sorted(frozen - reconcile.reachable(self.base))]
        revised = reconcile.updated_receipt(self.old, heads, self.base, parents, frozen)
        (self.repo / reconcile.RECEIPT).write_text(json.dumps(revised))
        (self.repo / reconcile.HISTORY).write_text(reconcile.history_document(revised))
        return reconcile.create_history_commit(self.base, frozen), revised, frozen

    def test_history_union_preserves_reduced_tree_without_activating_it(self):
        (candidate, parents, changes), revised, frozen = self.candidate()
        self.assertEqual(parents[0], self.base)
        self.assertTrue(frozen <= reconcile.reachable(candidate))
        self.assertEqual(self.git("show", f"{candidate}:accepted.lean").stdout, "accepted main source\n")
        self.assertNotEqual(self.git("cat-file", "-e", f"{candidate}:failed-candidate.lean", check=False).returncode, 0)
        self.assertEqual(self.git("show", f"{self.older}:failed-candidate.lean").stdout, "failed original source\n")
        self.assertEqual(set(changes), {reconcile.RECEIPT, reconcile.HISTORY})
        self.assertEqual(set(revised["branches"][0]["observed_heads"]), {self.older, self.newer})
        self.assertEqual(revised["branches"][0]["review_note"], "retain exact record")

    def test_prior_receipt_heads_survive_retirement_and_force_movement(self):
        prior = copy.deepcopy(self.old)
        prior["branches"][0]["head"] = self.newer
        prior["branches"][0]["observed_heads"].append(self.newer)
        prior["branches"].append({"name": "research/retired", "head": self.older})
        prior["ref_independent_runs"] = [{
            "id": 123, "attempt": 1, "head_sha": self.older,
            "path": ".github/workflows/reviewed.yml", "head_branch": "research/reduced",
            "event": "push", "remote_write_target": "main", "review": "exact reviewed attempt",
        }]
        frozen = reconcile.receipt_heads(prior)
        revised = reconcile.updated_receipt(prior, {"main": self.base, "research/reduced": self.base},
                                            self.base, [self.base, self.newer], frozen)
        self.assertTrue(reconcile.receipt_heads(prior) <= reconcile.receipt_heads(revised))
        rows = {row["name"]: row for row in revised["branches"]}
        self.assertEqual(set(rows["research/reduced"]["observed_heads"]), {self.base, self.older, self.newer})
        self.assertFalse(rows["research/retired"]["present_at_observation"])
        self.assertEqual(rows["research/retired"]["head"], self.older)
        self.assertEqual(revised["ref_independent_runs"], prior["ref_independent_runs"])

    def test_temporary_pr_branch_is_preserved_without_duplicate_cleanup_row(self):
        heads = {"main": self.base, reconcile.retirement.CONSOLIDATION_BRANCH: self.newer}
        self.assertEqual(reconcile.snapshot_changes(self.old, heads, self.newer), [])
        revised = reconcile.updated_receipt(self.old, heads, self.base, [self.base, self.newer],
                                            reconcile.receipt_heads(self.old) | {self.newer})
        self.assertIn(self.newer, revised["integration_observed_heads"])
        self.assertNotIn(reconcile.retirement.CONSOLIDATION_BRANCH, {row["name"] for row in revised["branches"]})
        with self.assertRaises(reconcile.Refusal):
            reconcile.snapshot_changes(self.old, heads, self.older)

    def test_active_source_change_cannot_enter_candidate(self):
        (self.repo / "accepted.lean").write_text("unauthorized source activation\n")
        with self.assertRaises(reconcile.Refusal):
            reconcile.create_history_commit(self.base, {self.base, self.older})

    def test_dry_run_does_not_fetch_create_worktree_run_gates_or_push(self):
        with mock.patch.object(reconcile, "check_clean_main", return_value=self.base), \
                mock.patch.object(reconcile, "require_no_open_main_prs"), \
                mock.patch.object(reconcile.retirement, "merged_pr_branch", return_value={"head": self.base}), \
                mock.patch.object(reconcile.retirement, "remote_heads", return_value={"main": self.base, "research/reduced": self.newer}), \
                mock.patch.object(reconcile, "receipt_heads", return_value={self.base, self.older}), \
                mock.patch.object(reconcile, "snapshot_changes", return_value=["research/reduced"]), \
                mock.patch.object(reconcile, "run_gates") as gates, \
                mock.patch.object(reconcile, "git", wraps=reconcile.git) as git:
            result = {}
            reconcile.reconcile(apply=False, merged_pr=1, output=self.directory / "result.json", result=result)
        self.assertEqual(result["status"], "dry_run")
        gates.assert_not_called()
        self.assertFalse(any(call.args[0] in {"fetch", "worktree", "push"} for call in git.call_args_list))
        self.assertEqual(self.git("status", "--porcelain").stdout, "")

    def test_expected_tip_hook_prevents_fast_forward_over_concurrent_main(self):
        (candidate, _, _), _, _ = self.candidate()
        remote = self.directory / "remote.git"
        self.git("init", "--bare", str(remote))
        self.git("remote", "add", "origin", str(remote))
        self.git("push", "origin", f"{self.base}:refs/heads/main")
        hooks = reconcile.expected_main_hook(self.directory / "hooks", self.base)
        # The competing main is already an ancestor of the union candidate.
        self.git("push", "origin", f"{self.newer}:refs/heads/main")
        pushed = self.git("-c", f"core.hooksPath={hooks}", "push", "--porcelain", "origin",
                          f"{candidate}:refs/heads/main", check=False)
        self.assertNotEqual(pushed.returncode, 0)
        self.assertEqual(self.git("ls-remote", "--heads", "origin", "main").stdout.split()[0], self.newer)

    def test_expected_tip_hook_allows_exact_base_publication(self):
        (candidate, _, _), _, _ = self.candidate()
        remote = self.directory / "remote.git"
        self.git("init", "--bare", str(remote))
        self.git("remote", "add", "origin", str(remote))
        self.git("push", "origin", f"{self.base}:refs/heads/main")
        hooks = reconcile.expected_main_hook(self.directory / "hooks", self.base)
        self.git("-c", f"core.hooksPath={hooks}", "push", "--porcelain", "origin",
                 f"{candidate}:refs/heads/main")
        self.assertEqual(self.git("ls-remote", "--heads", "origin", "main").stdout.split()[0], candidate)


class RepairLeasePreservationTests(unittest.TestCase):
    def test_refresh_preserves_lease_without_rebinding_it_to_another_head(self):
        main, old_head, new_head = "1" * 40, "2" * 40, "3" * 40
        name = "research/owned-repair"
        lease = {"head": old_head, "owner": 76, "event": 2424, "state": "active",
                 "issued_at": "2026-12-24T20:00:00Z", "expires_at": "2026-12-24T21:00:00Z"}
        original = {"schema_version": 1, "repository": reconcile.retirement.REPOSITORY,
                    "snapshot_main": main,
                    "branches": [{"name": name, "head": old_head, "active_repair_lease": lease}]}
        def git(*args, **kwargs):
            if args[0] == "rev-parse":
                return subprocess.CompletedProcess(args, 0, "4" * 40 + "\n", "")
            if args[0] == "rev-list":
                return subprocess.CompletedProcess(args, 0, "0\n", "")
            raise AssertionError(args)
        now = reconcile.retirement.datetime(2026, 12, 24, 20, 30,
                                             tzinfo=reconcile.retirement.timezone.utc)
        for current, expected_state in ((old_head, "active"), (new_head, "mismatched_head")):
            with self.subTest(current=current), \
                    mock.patch.object(reconcile, "reachable", return_value={main, old_head, new_head}), \
                    mock.patch.object(reconcile, "git", side_effect=git):
                revised = reconcile.updated_receipt(original, {"main": main, name: current},
                    main, [main, current], {main, old_head, new_head})
            row = revised["branches"][0]
            self.assertEqual(row["active_repair_lease"], lease)
            self.assertIsNot(row["active_repair_lease"], lease)
            self.assertEqual(reconcile.retirement.repair_lease_state(row, now=now)[0], expected_state)


class TemporaryRetirementWorkflowPauseTests(unittest.TestCase):
    def retirement_context(self, ref="refs/heads/main", event="workflow_run"):
        return {
            "GITHUB_ACTIONS": "true",
            "GITHUB_REPOSITORY": reconcile.retirement.REPOSITORY,
            "GITHUB_WORKFLOW_REF": (
                f"{reconcile.retirement.REPOSITORY}/.github/workflows/retire-consolidated-branches.yml@{ref}"),
            "GITHUB_EVENT_NAME": event,
        }

    def test_paused_retirement_workflow_refuses_before_repository_or_external_operations(self):
        self.assertIs(reconcile.retirement.RETIREMENT_APPLY_PAUSED, True)
        contexts = [
            self.retirement_context(),
            self.retirement_context("refs/heads/research/older-definition", "pull_request"),
            self.retirement_context("refs/tags/older-definition", "workflow_dispatch"),
        ]
        for context in contexts:
            with self.subTest(context=context), \
                    mock.patch.dict(reconcile.os.environ, context, clear=True), \
                    mock.patch.object(reconcile, "check_clean_main") as clean, \
                    mock.patch.object(reconcile, "require_no_open_main_prs") as pull_requests, \
                    mock.patch.object(reconcile, "git") as git, \
                    mock.patch.object(reconcile.retirement, "merged_pr_branch") as merged, \
                    mock.patch.object(reconcile.retirement, "remote_heads") as heads, \
                    mock.patch.object(reconcile, "run_gates") as gates, \
                    mock.patch.object(reconcile, "publish_candidate") as publish, \
                    mock.patch.object(reconcile.tempfile, "mkdtemp") as temporary, \
                    mock.patch.object(reconcile.subprocess, "run") as process:
                result = {}
                with self.assertRaisesRegex(
                        reconcile.Refusal, r"^Retirement workflow reconciliation apply is temporarily paused pending active-research ownership protection$"):
                    reconcile.reconcile(apply=True, merged_pr=488,
                                        output=Path("/tmp/unused-reconciliation.json"), result=result)
                self.assertEqual(result, {})
                for operation in (clean, pull_requests, git, merged, heads, gates,
                                  publish, temporary, process):
                    operation.assert_not_called()

    def test_cli_pause_retains_refused_receipt_and_exit_two(self):
        self.assertIs(reconcile.retirement.RETIREMENT_APPLY_PAUSED, True)
        with tempfile.TemporaryDirectory(prefix="p196-reconcile-pause-test-", dir="/tmp") as temporary:
            root = Path(temporary) / "checkout"
            root.mkdir()
            output = Path(temporary) / "evidence" / "reconciliation.json"
            with mock.patch.dict(reconcile.os.environ, self.retirement_context(), clear=True), \
                    mock.patch.object(reconcile, "ROOT", root), \
                    mock.patch.object(reconcile, "check_clean_main") as clean, \
                    mock.patch.object(reconcile, "run_gates") as gates, \
                    mock.patch.object(reconcile, "publish_candidate") as publish, \
                    mock.patch.object(reconcile.subprocess, "run") as process, \
                    mock.patch("builtins.print") as printed:
                code = reconcile.main(["--apply", "--merged-pr", "488", "--output", str(output)])
            result = json.loads(output.read_text(encoding="utf-8"))
            self.assertEqual(code, 2)
            self.assertEqual(result, {
                "schema_version": 1, "repository": reconcile.retirement.REPOSITORY,
                "mode": "apply", "status": "refused", "safe_retry": False,
                "error": "Retirement workflow reconciliation apply is temporarily paused pending active-research ownership protection",
            })
            for operation in (clean, gates, publish, process):
                operation.assert_not_called()
            printed.assert_called_once_with(json.dumps(
                {key: result[key] for key in ("status", "mode", "safe_retry", "error")}, sort_keys=True))
            self.assertFalse(output.with_name(output.name + ".tmp").exists())
            self.assertFalse(output.parent.joinpath(output.stem + "-evidence").exists())

    def test_manual_and_nonmatching_workflows_reach_original_preflight(self):
        self.assertIs(reconcile.retirement.RETIREMENT_APPLY_PAUSED, True)
        exact = self.retirement_context()
        contexts = [
            {},
            {**exact, "GITHUB_ACTIONS": "false"},
            {**exact, "GITHUB_REPOSITORY": "another/repository"},
            {**exact, "GITHUB_WORKFLOW_REF": (
                "another/repository/.github/workflows/retire-consolidated-branches.yml@refs/heads/main")},
            {**exact, "GITHUB_WORKFLOW_REF": (
                f"{reconcile.retirement.REPOSITORY}/.github/workflows/manual-history.yml@refs/heads/main"),
                "GITHUB_EVENT_NAME": "workflow_dispatch", "GITHUB_WORKFLOW": "Retire consolidated branch refs"},
            {**exact, "GITHUB_WORKFLOW_REF": (
                f"{reconcile.retirement.REPOSITORY}/.github/workflows/retire-consolidated-branches.yml-copy@refs/heads/main")},
            {**exact, "GITHUB_WORKFLOW_REF": (
                f"{reconcile.retirement.REPOSITORY}/.github/workflows/retire-consolidated-branches.yml@refs/")},
            {key: value for key, value in exact.items() if key != "GITHUB_WORKFLOW_REF"},
        ]
        for context in contexts:
            with self.subTest(context=context), \
                    mock.patch.dict(reconcile.os.environ, context, clear=True), \
                    mock.patch.object(reconcile, "check_clean_main",
                                      side_effect=reconcile.Refusal("original preflight reached")) as clean, \
                    mock.patch.object(reconcile, "require_no_open_main_prs") as pull_requests, \
                    mock.patch.object(reconcile.subprocess, "run") as process:
                with self.assertRaisesRegex(reconcile.Refusal, r"^original preflight reached$"):
                    reconcile.reconcile(apply=True, merged_pr=488,
                                        output=Path("/tmp/unused-reconciliation.json"), result={})
                clean.assert_called_once_with()
                pull_requests.assert_not_called()
                process.assert_not_called()

    def test_paused_workflow_dry_run_keeps_read_only_snapshot_behavior(self):
        self.assertIs(reconcile.retirement.RETIREMENT_APPLY_PAUSED, True)
        base, new = "a" * 40, "b" * 40
        old = {"snapshot_main": base}
        operations = {
            "check_clean_main": mock.Mock(return_value=base),
            "require_no_open_main_prs": mock.Mock(),
            "git": mock.Mock(return_value=subprocess.CompletedProcess([], 0, json.dumps(old), "")),
            "receipt_heads": mock.Mock(return_value={base}),
            "snapshot_changes": mock.Mock(return_value=["research/new"]),
            "reachable": mock.Mock(return_value={base}),
            "run_gates": mock.Mock(),
            "create_history_commit": mock.Mock(),
            "publish_candidate": mock.Mock(),
        }
        with mock.patch.dict(reconcile.os.environ, self.retirement_context(), clear=True), \
                mock.patch.multiple(reconcile, **operations), \
                mock.patch.object(reconcile.retirement, "merged_pr_branch", return_value={"head": base}), \
                mock.patch.object(reconcile.retirement, "remote_heads", return_value={"main": base, "research/new": new}), \
                mock.patch.object(reconcile.tempfile, "mkdtemp") as temporary, \
                mock.patch.object(reconcile.subprocess, "run") as process:
            result = {}
            reconcile.reconcile(apply=False, merged_pr=488,
                                output=Path("/tmp/unused-reconciliation.json"), result=result)
        self.assertEqual(result["status"], "dry_run")
        self.assertEqual(result["frozen_heads"], [base, new])
        self.assertEqual(result["new_ancestry_heads"], [new])
        operations["git"].assert_called_once_with("show", f"{base}:{reconcile.RECEIPT}")
        for name in ("run_gates", "create_history_commit", "publish_candidate"):
            operations[name].assert_not_called()
        temporary.assert_not_called()
        process.assert_not_called()

    def test_unpaused_workflow_requires_all_original_gates_before_publication(self):
        base, new, candidate = "a" * 40, "b" * 40, "c" * 40
        expected_commands = [
            [reconcile.sys.executable, "-B", "tools/research_catalog.py", "--write"],
            [reconcile.sys.executable, "-B", "-m", "unittest", "discover", "-s", "tools", "-p", "test_*.py"],
            *[[reconcile.sys.executable, "-B", f"tools/{name}.py", "--check"] for name in
              ("research_catalog", "check_references", "audit_checkpoints", "audit_preservation")],
            [reconcile.sys.executable, "-B", "tools/verify.py", "--changed", base],
        ]
        for failed_gate in (None, *range(len(expected_commands))):
            with self.subTest(failed_gate=failed_gate), \
                    tempfile.TemporaryDirectory(prefix="p196-reconcile-gates-test-", dir="/tmp") as temporary:
                directory = Path(temporary)
                owner = directory / "owned-worktree"
                worktree = owner / "checkout"
                (worktree / reconcile.RECEIPT).parent.mkdir(parents=True)
                output = directory / "result.json"
                evidence = directory / "result-evidence"
                hooks = evidence / "push-hooks"
                old = {"snapshot_main": base}
                observed = []
                custody = object()
                catalog = object()
                cleanup = {"complete": True, "failures": []}

                def gate_process(args, **kwargs):
                    observed.append(list(args))
                    code = 1 if len(observed) - 1 == failed_gate else 0
                    return subprocess.CompletedProcess(args, code, "", "")

                def catalog_process(context, args, log, *, timeout):
                    self.assertIs(context, catalog)
                    self.assertEqual(log, evidence / "gate-1.log")
                    self.assertEqual(timeout, 1500)
                    return gate_process(args)

                def history_candidate(*args, **kwargs):
                    self.assertEqual(observed, expected_commands)
                    return candidate, [base, new], [reconcile.RECEIPT, reconcile.HISTORY]

                def publish_result(base, candidate, result, output, hooks):
                    result.update(status="published")

                operations = {
                    "check_clean_main": mock.Mock(return_value=base),
                    "require_no_open_main_prs": mock.Mock(),
                    "git": mock.Mock(return_value=subprocess.CompletedProcess([], 0, json.dumps(old), "")),
                    "receipt_heads": mock.Mock(return_value={base}),
                    "snapshot_changes": mock.Mock(return_value=["research/new"]),
                    "reachable": mock.Mock(return_value={base}),
                    "updated_receipt": mock.Mock(return_value=old),
                    "history_document": mock.Mock(return_value="# Retained history\n"),
                    "expected_main_hook": mock.Mock(return_value=hooks),
                    "create_history_commit": mock.Mock(side_effect=history_candidate),
                    "publish_candidate": mock.Mock(side_effect=publish_result),
                }
                accounting_operations = {
                    "Custody": mock.Mock(return_value=custody),
                    "update_history": mock.Mock(),
                    "capture_catalog": mock.Mock(return_value=catalog),
                    "run_catalog": mock.Mock(side_effect=catalog_process),
                    "account_catalog": mock.Mock(),
                    "cleanup_decision": mock.Mock(return_value=cleanup),
                }
                result = {"safe_retry": False}
                # Only this fixture unpauses. Every Git/API/process boundary is mocked.
                # The retained migration accounting interface is mocked and asserted too.
                with mock.patch.dict(reconcile.os.environ, self.retirement_context(), clear=True), \
                        mock.patch.object(reconcile.retirement, "RETIREMENT_APPLY_PAUSED", False), \
                        mock.patch.multiple(reconcile, **operations), \
                        mock.patch.multiple(reconcile.accounting, **accounting_operations), \
                        mock.patch.object(reconcile.retirement, "merged_pr_branch", return_value={"head": base}), \
                        mock.patch.object(reconcile.retirement, "remote_heads", return_value={"main": base, "research/new": new}), \
                        mock.patch.object(reconcile.tempfile, "mkdtemp", return_value=str(owner)), \
                        mock.patch.object(reconcile.subprocess, "run", side_effect=gate_process) as process:
                    if failed_gate is None:
                        reconcile.reconcile(apply=True, merged_pr=488, output=output, result=result)
                    else:
                        with self.assertRaisesRegex(reconcile.Refusal,
                                                    rf"^Required maintenance gate {failed_gate + 1} failed$"):
                            reconcile.reconcile(apply=True, merged_pr=488, output=output, result=result)
                count = len(expected_commands) if failed_gate is None else failed_gate + 1
                self.assertEqual(observed, expected_commands[:count])
                self.assertEqual(process.call_args_list, [
                    mock.call(args, cwd=worktree, stdout=mock.ANY, stderr=subprocess.STDOUT,
                              text=True, shell=False, timeout=1500)
                    for args in expected_commands[1:count]
                ])
                accounting_operations["Custody"].assert_called_once_with(worktree, evidence, base)
                accounting_operations["update_history"].assert_called_once_with(
                    worktree, evidence / "history-accounting", base, {
                        reconcile.RECEIPT: (json.dumps(old, indent=2) + "\n").encode("utf-8"),
                        reconcile.HISTORY: b"# Retained history\n",
                    }, custody=custody)
                accounting_operations["capture_catalog"].assert_called_once_with(
                    worktree, evidence / "catalog-accounting", base, custody=custody)
                accounting_operations["run_catalog"].assert_called_once_with(
                    catalog, expected_commands[0], evidence / "gate-1.log", timeout=1500)
                if failed_gate == 0:
                    accounting_operations["account_catalog"].assert_not_called()
                else:
                    accounting_operations["account_catalog"].assert_called_once_with(catalog)
                accounting_operations["cleanup_decision"].assert_called_once_with(custody)
                self.assertEqual(result["worktree_custody"], cleanup)
                receipt = json.loads((evidence / "gates.json").read_text(encoding="utf-8"))
                self.assertEqual(receipt, {"gates": [
                    {"command": args, "returncode": int(index == failed_gate), "log": f"gate-{index + 1}.log"}
                    for index, args in enumerate(expected_commands[:count])
                ]})
                if failed_gate is None:
                    operations["create_history_commit"].assert_called_once_with(base, {base, new}, cwd=worktree)
                    operations["publish_candidate"].assert_called_once_with(base, candidate, result, output, hooks)
                    self.assertEqual(result["status"], "published")
                else:
                    operations["create_history_commit"].assert_not_called()
                    operations["publish_candidate"].assert_not_called()
                    self.assertNotEqual(result.get("status"), "published")
        self.assertIs(reconcile.retirement.RETIREMENT_APPLY_PAUSED, True)


class PublicationRaceTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="p196-publish-test-", dir="/tmp")
        self.addCleanup(self.temporary.cleanup)
        self.output = Path(self.temporary.name) / "result.json"
        self.base, self.candidate, self.other = "a" * 40, "b" * 40, "c" * 40

    def publish(self, advertisements, pushed, reachable=()):
        result = {}
        with mock.patch.object(reconcile.retirement, "remote_heads", side_effect=[{"main": head} for head in advertisements]), \
                mock.patch.object(reconcile, "require_no_open_main_prs"), \
                mock.patch.object(reconcile, "git", return_value=pushed) as git, \
                mock.patch.object(reconcile, "reachable", return_value=set(reachable)):
            reconcile.publish_candidate(self.base, self.candidate, result, self.output, Path("/tmp/owned-hooks"))
        return result, git

    def test_main_movement_before_push_is_safe_to_recompute(self):
        result, git = self.publish([self.other], subprocess.CompletedProcess([], 0))
        self.assertTrue(result["safe_retry"])
        git.assert_not_called()

    def test_publication_uses_normal_push_and_confirms_exact_remote_tip(self):
        result, git = self.publish([self.base, self.candidate], subprocess.CompletedProcess([], 0, "", ""))
        self.assertEqual(result["status"], "published")
        args = git.call_args.args
        self.assertIn("push", args)
        self.assertFalse(any(str(arg).startswith("--force") or str(arg).startswith("+") for arg in args))
        self.assertEqual(args[-1], f"{self.candidate}:refs/heads/main")

    def test_lost_push_response_without_publication_evidence_stops(self):
        result, _ = self.publish([self.base, self.base], subprocess.CompletedProcess([], 1, "", "connection lost"))
        self.assertEqual(result["status"], "publication_unknown")
        self.assertFalse(result["safe_retry"])

    def test_only_explicit_rejection_can_retry_after_main_changes(self):
        rejected = subprocess.CompletedProcess([], 1, "!\tsha:refs/heads/main\t[rejected] (fetch first)\n", "")
        result, _ = self.publish([self.base, self.other], rejected)
        self.assertTrue(result["safe_retry"])
        result, _ = self.publish([self.base, self.other], subprocess.CompletedProcess([], 1, "", "timeout"))
        self.assertFalse(result["safe_retry"])

    def test_lost_response_is_confirmed_only_by_actual_main_ancestry(self):
        result, _ = self.publish([self.base, self.other], subprocess.CompletedProcess([], 1, "", "lost"),
                                 reachable={self.base, self.candidate, self.other})
        self.assertEqual(result["status"], "published")
        self.assertEqual(result["observed_main"], self.other)


class PullRequestGuardTests(unittest.TestCase):
    def response(self, number=489, state="open", head_repository=None):
        repository = reconcile.retirement.REPOSITORY
        return json.dumps([number, state, "main", repository, head_repository or repository]) + "\n"

    def test_open_same_repository_pr_stops_before_history_preparation(self):
        response = subprocess.CompletedProcess([], 0, self.response(), "")
        # Keep exercising the retained PR guard when reconciliation is enabled.
        with mock.patch.object(reconcile.retirement, "RETIREMENT_APPLY_PAUSED", False), \
                mock.patch.object(reconcile, "check_clean_main", return_value="a" * 40), \
                mock.patch.object(reconcile, "command", return_value=response) as api, \
                mock.patch.object(reconcile, "git") as git:
            with self.assertRaisesRegex(reconcile.Refusal, "#489"):
                reconcile.reconcile(apply=True, merged_pr=488, output=Path("/tmp/unused.json"), result={})
        git.assert_not_called()
        self.assertIn("--paginate", api.call_args.args[0])

    def test_pr_opened_during_preparation_stops_the_final_push(self):
        empty = subprocess.CompletedProcess([], 0, "", "")
        # A later page contains the newly opened same-repository PR.
        late = subprocess.CompletedProcess([], 0,
            self.response(487, head_repository="another/repository") + self.response(), "")
        result = {"safe_retry": False}
        with mock.patch.object(reconcile, "command", side_effect=[empty, late]), \
                mock.patch.object(reconcile.retirement, "remote_heads", return_value={"main": "a" * 40}), \
                mock.patch.object(reconcile, "git") as git, \
                mock.patch.object(reconcile, "write_result") as write:
            reconcile.require_no_open_main_prs()
            with self.assertRaisesRegex(reconcile.Refusal, "#489"):
                reconcile.publish_candidate("a" * 40, "b" * 40, result,
                                             Path("/tmp/unused.json"), Path("/tmp/unused-hooks"))
        git.assert_not_called()
        write.assert_not_called()
        self.assertFalse(result["safe_retry"])

    def test_closed_and_fork_pull_requests_do_not_block(self):
        response = subprocess.CompletedProcess([], 0,
            self.response(state="closed") + self.response(490, head_repository="another/repository"), "")
        with mock.patch.object(reconcile, "command", return_value=response):
            reconcile.require_no_open_main_prs()

    def test_unknown_api_result_refuses_instead_of_assuming_no_open_pr(self):
        for value in ("not JSON", "null", '[489, [], "main", "taco-jpg/p196-algorithm", "taco-jpg/p196-algorithm"]'):
            with self.subTest(value=value), mock.patch.object(reconcile, "command",
                    return_value=subprocess.CompletedProcess([], 0, value, "")):
                with self.assertRaises(reconcile.Refusal):
                    reconcile.require_no_open_main_prs()
        with mock.patch.object(reconcile, "command", side_effect=reconcile.Refusal("gh operation failed")):
            with self.assertRaises(reconcile.Refusal):
                reconcile.require_no_open_main_prs()
        # Execute the real per-page filter: an empty object must not be erased
        # into the same empty output as the valid empty pull-request array.
        with mock.patch.object(reconcile, "command",
                return_value=subprocess.CompletedProcess([], 0, "", "")) as api:
            reconcile.require_no_open_main_prs()
        args = api.call_args.args[0]
        query = args[args.index("--jq") + 1]
        for page in ({}, None, "unexpected", 0, False):
            with self.subTest(api_page=page):
                filtered = subprocess.run(["jq", "-r", query], input=json.dumps(page),
                                          capture_output=True, text=True, shell=False)
                self.assertNotEqual(filtered.returncode, 0)
        empty = subprocess.run(["jq", "-r", query], input="[]",
                               capture_output=True, text=True, shell=False)
        self.assertEqual(empty.returncode, 0)
        self.assertEqual(empty.stdout, "")
        repository = reconcile.retirement.REPOSITORY
        page = [{"number": 489, "state": "open",
                 "base": {"ref": "main", "repo": {"full_name": repository}},
                 "head": {"repo": {"full_name": repository}}}]
        filtered = subprocess.run(["jq", "-r", query], input=json.dumps(page),
                                  capture_output=True, text=True, shell=False)
        self.assertEqual(filtered.returncode, 0)
        with mock.patch.object(reconcile, "command", return_value=filtered):
            with self.assertRaisesRegex(reconcile.Refusal, "#489"):
                reconcile.require_no_open_main_prs()


if __name__ == "__main__":
    unittest.main()

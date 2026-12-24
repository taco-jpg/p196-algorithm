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


class PublicationRaceTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="p196-publish-test-", dir="/tmp")
        self.addCleanup(self.temporary.cleanup)
        self.output = Path(self.temporary.name) / "result.json"
        self.base, self.candidate, self.other = "a" * 40, "b" * 40, "c" * 40

    def publish(self, advertisements, pushed, reachable=()):
        result = {}
        with mock.patch.object(reconcile.retirement, "remote_heads", side_effect=[{"main": head} for head in advertisements]), \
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


if __name__ == "__main__":
    unittest.main()

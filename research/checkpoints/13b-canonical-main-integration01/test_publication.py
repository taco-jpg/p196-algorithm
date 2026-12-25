import copy
import os
import unittest
from unittest.mock import patch
import publication

class PublicationBoundaryTests(unittest.TestCase):
    def setUp(self):
        self.head = "a" * 40
        self.branch = "maintenance/example"
        self.env = {"GITHUB_EVENT_NAME": "push", "GITHUB_RUN_ATTEMPT": "1",
                    "GITHUB_REF": "refs/heads/" + self.branch, "GITHUB_SHA": self.head}
        self.event = {"created": True, "deleted": False, "before": "0" * 40,
                      "after": self.head}

    def test_actual_creation_context(self):
        publication.validate_context(self.event, self.env, self.branch)

    def test_later_push_and_rerun_are_blocked(self):
        for field, value in (("created", False), ("deleted", True),
                             ("before", "b" * 40), ("after", "c" * 40)):
            event = {**self.event, field: value}
            with self.subTest(field=field), self.assertRaises(RuntimeError):
                publication.validate_context(event, self.env, self.branch)
        for field, value in (("GITHUB_EVENT_NAME", "workflow_dispatch"),
                             ("GITHUB_RUN_ATTEMPT", "2"), ("GITHUB_REF", "refs/heads/main")):
            env = {**self.env, field: value}
            with self.subTest(field=field), self.assertRaises(RuntimeError):
                publication.validate_context(self.event, env, self.branch)

    def test_publication_cannot_stage_unreviewed_sources_or_policies(self):
        allowed = {"docs/catalog/summary.json", "research/example/actual/result.json"}
        publication.validate_allowed_delta(["docs/catalog/summary.json"], allowed)
        for path in ("tools/verify.py", "lean/P196/New.lean", ".github/workflows/verify.yml",
                     "docs/audit/preservation_changes.json"):
            with self.subTest(path=path), self.assertRaises(RuntimeError):
                publication.validate_allowed_delta([path], allowed)

    def test_incomplete_or_full_gate_cannot_be_promoted(self):
        spec = {"base": "b" * 40, "target_modules": [], "source_closure": {}}
        report = {"status": "passed", "mode": "changed", "base": spec["base"],
                  "source_commit": self.head, "errors": [],
                  "phases": {p: {"status": "passed"} for p in
                             ("rules", "build", "kernel_replay", "axioms")},
                  "requested_build_modules": [], "requested_audit_projects": [],
                  "source_modules_sha256": {}, "endpoint_audits": {}}
        wrapper = {"status": "PASS", "exit_code": 0, "objects": {}, "cpu_affinity": [0],
                   "virtual_memory_limit_bytes": 8589934592,
                   "per_process_cpu_limit_seconds": 1200,
                   "per_native_process_wall_limit_seconds": 1210,
                   "whole_gate_wall_limit_seconds": 19500}
        with patch.dict(os.environ, {"GITHUB_SHA": self.head}):
            publication.validate_report(report, wrapper, spec, {})
            for phase in report["phases"]:
                bad = copy.deepcopy(report)
                bad["phases"][phase]["status"] = "not-run"
                with self.subTest(phase=phase), self.assertRaises(RuntimeError):
                    publication.validate_report(bad, wrapper, spec, {})
            for field, value in (("mode", "full"), ("source_commit", "c" * 40),
                                 ("errors", ["interrupted"]), ("status", "incomplete")):
                bad = {**report, field: value}
                with self.subTest(field=field), self.assertRaises(RuntimeError):
                    publication.validate_report(bad, wrapper, spec, {})

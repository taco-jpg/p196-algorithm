#!/usr/bin/env python3
"""Bounded synthetic checkpoint/export tests; never invoke canonical audits or network."""
from pathlib import Path
import copy
import difflib
import importlib.util
import json
import tempfile
import types
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parent

def load(name, filename):
    path = ROOT / filename
    result = types.ModuleType(name)
    result.__file__ = str(path)
    exec(compile(path.read_bytes(), str(path), "exec"), result.__dict__)
    return result

U = load("unchanged_union_test_support", "test_union_accounting.py")
Q = load("tested_checkpoint_accounting", "checkpoint_output_accounting.py")
E = load("tested_success_export", "export_successful_outputs.py")
W, L, B = U.W, U.L, U.B

HUNK_SOURCE = "def exact_text_hunks(before,after):\n    \"\"\"Align complete lines, then express exact changes at original UTF-8 byte offsets.\"\"\"\n    before.decode('utf-8');after.decode('utf-8')\n    left,right=before.splitlines(keepends=True),after.splitlines(keepends=True)\n    offsets=[0]\n    for line in left:offsets.append(offsets[-1]+len(line))\n    hunks=[]\n    for tag,a,b,c,d in difflib.SequenceMatcher(None,left,right,autojunk=True).get_opcodes():\n        if tag!='equal':\n            hunks.append({'offset':offsets[a],'old':b''.join(left[a:b]).decode(),'new':b''.join(right[c:d]).decode()})\n    return hunks\n\n"
hunk_namespace = {"difflib": difflib}
exec(HUNK_SOURCE, hunk_namespace)
A = types.SimpleNamespace(exact_text_hunks=hunk_namespace["exact_text_hunks"], OUTPUTS=())
C = types.SimpleNamespace(post_baseline_origins=lambda value: {})


class CheckpointAndExportTests(unittest.TestCase):
    def generated(self):
        generated = {"manifest": Q.GENERATED_MANIFEST, "status": "verified", "exit_code": 0,
                     "verification_scope": "physical-current-tree",
                     "input_sha256": {Q.GENERATED_DIRECTORY + "/" + n: p["sha256"]
                                      for n, p in Q.GENERATED.items()}}
        result = {"schema_version": 2, "failure_count": 0, "migration_validation": "passed",
                  "generated_objects": [generated]}
        gate = {"returncode": 0, "timed_out": False, "owned_gate_cleanup_complete": True,
                "stop_signal_observed": None}
        fake = types.SimpleNamespace(REPO=Path("/synthetic-only"), parse=W.parse,
                                     need=W.need, identity=W.identity, mode_of=W.mode_of)
        def read(path, limit):
            raw = (W.encoded(result) if str(path).endswith("checkpoint_audit.json")
                   else b"manifest\tdeclared_path\tresolved_path\tsha256\tstatus\n")
            return raw, types.SimpleNamespace(st_mode=0o100644)
        fake.stable_read = read
        return fake, result, gate

    def test_actual_verified_record_accepts_exact_current_inputs(self):
        fake, result, gate = self.generated()
        self.assertEqual(Q.generated_receipt(fake, gate)["failure_count"], 0)

    def test_cached_record_cannot_substitute_for_actual_generated_execution(self):
        fake, result, gate = self.generated()
        result["generated_objects"][0]["status"] = "verified-cached"
        with self.assertRaises(ValueError):
            Q.generated_receipt(fake, gate)

    def test_generated_input_path_or_hash_drift_is_rejected(self):
        fake, result, gate = self.generated()
        result["generated_objects"][0]["input_sha256"]["wrong/path"] = "0" * 64
        with self.assertRaises(ValueError):
            Q.generated_receipt(fake, gate)

    def test_duplicate_generated_record_is_rejected(self):
        fake, result, gate = self.generated()
        result["generated_objects"] *= 2
        with self.assertRaises(ValueError):
            Q.generated_receipt(fake, gate)

    def test_failed_or_interrupted_writer_is_rejected(self):
        for key, value in (("returncode", 1), ("timed_out", True),
                           ("owned_gate_cleanup_complete", False), ("stop_signal_observed", 15)):
            fake, result, gate = self.generated()
            gate[key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                Q.generated_receipt(fake, gate)

    def test_nonzero_aggregate_failure_is_rejected(self):
        fake, result, gate = self.generated()
        result["failure_count"] = 1
        with self.assertRaises(ValueError):
            Q.generated_receipt(fake, gate)

    def account_fixture(self, before_row=False, bad_prior=False, empty_selected_array=False):
        temporary = tempfile.TemporaryDirectory(prefix="p196-checkpoint-test-")
        self.addCleanup(temporary.cleanup)
        root = Path(temporary.name)
        repo, out = root / "candidate", root / "evidence"
        repo.mkdir(); out.mkdir()
        original = b"original baseline\n"
        prior = b"earlier generated output\n" if before_row else original
        final = b"current generated output\n"
        baseline = {name: {"git_blob": W.identity(original)["git_blob"], "mode": "100644",
                           "bytes": len(original)} for name in Q.OUTPUTS}
        # The production adapter appends only to an existing nonempty edits array.
        # Keep a disjoint, fully reversible baseline owner in this owned fixture.
        unrelated_name = "research/synthetic-checkpoint/unrelated.txt"
        unrelated_original = b"unrelated baseline\n"
        unrelated_final = b"unrelated current\n"
        unrelated_row = {
            "path": unrelated_name, "old_blob": W.identity(unrelated_original)["git_blob"],
            "new_blob": W.identity(unrelated_final)["git_blob"],
            "old_sha256": W.identity(unrelated_original)["sha256"],
            "new_sha256": W.identity(unrelated_final)["sha256"],
            "old_bytes": len(unrelated_original), "new_bytes": len(unrelated_final),
            "old_mode": "100644", "new_mode": "100644",
            "reason": "Owned unrelated fixture row must remain exact.",
            "reference_policy": "live",
            "content_edits": A.exact_text_hunks(unrelated_original, unrelated_final),
            "unknown_policy": {"keep": ["unrelated", 11]}}
        baseline[unrelated_name] = {"git_blob": W.identity(unrelated_original)["git_blob"],
                                    "mode": "100644", "bytes": len(unrelated_original)}
        unrelated_file = repo / unrelated_name
        unrelated_file.parent.mkdir(parents=True)
        unrelated_file.write_bytes(unrelated_final)
        prior_rows = []
        if before_row:
            row = {"path": Q.OUTPUTS[0], "old_blob": W.identity(original)["git_blob"],
                   "new_blob": W.identity(prior)["git_blob"], "old_mode": "100644",
                   "new_mode": "100644", "reason": "Preserved historical reason.",
                   "reference_policy": "live", "content_edits": A.exact_text_hunks(original, prior),
                   "unknown_policy": {"keep": ["exact", 7]},
                   "generated_output_followups": [{"historical": True}]}
            prior_rows.append(row)
        raw_map = W.encoded({"schema_version": 1, "base_commit": W.BASE,
                             "moves": [],
                             "edits": ([] if empty_selected_array else [unrelated_row]) + prior_rows,
                             "new_files": []})
        path = repo / W.MAP; path.parent.mkdir(parents=True); path.write_bytes(raw_map)
        observed, captured = {}, {"map": raw_map, "outputs": {},
                                  "record": {"identity": W.identity(b"synthetic-capture")}}
        observed[unrelated_name] = {**W.identity(unrelated_final), "mode": "100644"}
        for index, name in enumerate(Q.OUTPUTS):
            body = prior if index == 0 else original
            file = repo / name; file.parent.mkdir(parents=True, exist_ok=True); file.write_bytes(final)
            row = prior_rows[0] if index == 0 and before_row else None
            captured["outputs"][name] = {"original": original, "prior": body,
                                         "before": row, "meta": None}
            observed[name] = {**W.identity(body), "mode": "100644"}
        observed[W.MAP] = {**W.identity(raw_map), "mode": "100644"}
        if bad_prior:
            captured["outputs"][Q.OUTPUTS[0]]["before"] = {"path": "different-owner"}
        changes = {"REPO": repo, "OUT": out, "RETAINING": False, "STOP_SIGNAL": None}
        with mock.patch.multiple(W, **changes), mock.patch.object(W, "git", return_value=b""), \
             mock.patch.object(W, "replace_map", side_effect=lambda old, new: path.write_bytes(new)):
            successor, updated, receipt = Q.account(
                W, captured, baseline, observed, U.load("actual_map_donor", "donor/maintenance_preservation_map.py"),
                L, A, U.strict_migration(), C, B, {"synthetic_unit_test": True})
        result = json.loads(successor)
        self.assertEqual([row for row in result["edits"] if row["path"] == unrelated_name],
                         [unrelated_row])
        self.assertEqual(unrelated_file.read_bytes(), unrelated_final)
        return original, final, result, receipt, prior_rows

    def test_two_generated_outputs_gain_complete_baseline_inverse(self):
        original, final, result, receipt, _ = self.account_fixture()
        self.assertEqual(len(result["edits"]), 3)
        generated_rows = [row for row in result["edits"] if row["path"] in Q.OUTPUTS]
        self.assertEqual(len(generated_rows), 2)
        self.assertEqual({row["path"] for row in generated_rows}, set(Q.OUTPUTS))
        for row in generated_rows:
            self.assertEqual(U.strict_migration().restore_edits(final, row["content_edits"]), original)
            self.assertEqual(L.forward(original, row["content_edits"]), final)
        self.assertEqual(receipt["file"], "checkpoint-custody/accounting-receipt.json")
        with self.assertRaisesRegex(ValueError, "Expected nonempty selected record array"):
            self.account_fixture(empty_selected_array=True)

    def test_existing_unknown_owner_metadata_and_followup_are_preserved(self):
        original, final, result, _, before = self.account_fixture(before_row=True)
        after = next(row for row in result["edits"] if row["path"] == Q.OUTPUTS[0])
        self.assertEqual(after["unknown_policy"], before[0]["unknown_policy"])
        self.assertEqual(after["reason"], before[0]["reason"])
        self.assertEqual(after["generated_output_followups"][0], {"historical": True})
        self.assertEqual(len(after["generated_output_followups"]), 2)
        self.assertEqual(U.strict_migration().restore_edits(final, after["content_edits"]), original)

    def test_stale_selected_checkpoint_owner_is_rejected(self):
        with self.assertRaises(ValueError):
            self.account_fixture(before_row=True, bad_prior=True)

    def eligible_fixture(self):
        request = {"action": "account-and-render", "candidate": {"commit": "a" * 40, "tree": "b" * 40}}
        outcome = {"schema": "p196.union-accounting.actual-outer-outcome.v1",
                   "returncode": 0, "actual_child_returncode": 0,
                   "process_started": True, "direct_child_reaped": True,
                   "interruption": None, "error": None}
        terminal = {"schema": "p196.complete-union-accounting.terminal.v1",
                    "status": "PASSED_ISOLATED_MAP_AND_CATALOG_ACCOUNTING_NOT_PUBLISHED",
                    "executed": True, "candidate": request["candidate"], "changed_paths": list(E.OUTPUTS),
                    "native_runs": 0, "publication_performed": False, "old_R_or_stage_execution_recreated": False,
                    "catalog_write_invocations": 1, "catalog_read_only_check_invocations": 1,
                    "checkpoint_write_invocations": 1, "checkpoint_output_count": 2,
                    "protected_HEAD_index_refs_config_unchanged": True,
                    "git_controls_unchanged_after_explicit_history_setup": True,
                    "all_other_source_bytes_and_modes_unchanged": True}
        return request, outcome, terminal

    def test_exact_seventeen_output_scope_is_disjoint_and_complete(self):
        self.assertEqual(len(E.OUTPUTS), 17)
        self.assertEqual(len(set(E.OUTPUTS)), 17)
        self.assertEqual(E.OUTPUTS[1:3], Q.OUTPUTS)
        self.assertEqual(E.OUTPUTS[0], W.MAP)
        self.assertEqual(len(E.OUTPUTS[3:]), 14)

    def test_export_requires_both_actual_worker_and_outer_success(self):
        request, outcome, terminal = self.eligible_fixture()
        self.assertTrue(E.eligible(None, request, outcome, terminal))
        for target, key, bad in ((outcome, "returncode", 1), (outcome, "actual_child_returncode", -9),
                                 (outcome, "direct_child_reaped", False),
                                 (terminal, "executed", False),
                                 (terminal, "checkpoint_write_invocations", 0)):
            before = target[key]; target[key] = bad
            with self.subTest(key=key):
                self.assertFalse(E.eligible(None, request, outcome, terminal))
            target[key] = before

    def test_export_rejects_missing_or_extra_output_path(self):
        request, outcome, terminal = self.eligible_fixture()
        terminal["changed_paths"] = list(E.OUTPUTS) + ["unreviewed.txt"]
        self.assertFalse(E.eligible(None, request, outcome, terminal))
        terminal["changed_paths"] = list(E.OUTPUTS[:-1])
        self.assertFalse(E.eligible(None, request, outcome, terminal))

    def test_false_boolean_cannot_substitute_for_actual_zero_exit(self):
        request, outcome, terminal = self.eligible_fixture()
        outcome["returncode"] = False
        self.assertFalse(E.eligible(None, request, outcome, terminal))

    def test_empty_full_blob_is_rejected_before_network(self):
        fake = types.SimpleNamespace(need=W.need, pin=W.identity, triple=W.triple)
        with mock.patch.object(E, "api", side_effect=AssertionError("network must not run")):
            with self.assertRaises(ValueError):
                E.upload(fake, b"", "not-a-real-token", {"path": W.MAP, "mode": "100644",
                         **W.identity(b"")}, 0, [])

    def test_whole_blob_readback_mismatch_is_rejected(self):
        raw = b"actual bounded synthetic map\n"
        fake = types.SimpleNamespace(need=W.need, pin=W.identity, triple=W.triple)
        expected = {"path": W.MAP, "mode": "100644", **W.identity(raw)}
        replies = [{"sha": expected["git_blob"]},
                   {"sha": expected["git_blob"], "encoding": "base64", "content": "d3JvbmcK"}]
        attempts = []
        with mock.patch.object(E, "api", side_effect=replies):
            with self.assertRaises(ValueError):
                E.upload(fake, raw, "not-a-real-token", expected, 0, attempts)
        self.assertTrue(attempts[0]["created"])
        self.assertFalse(attempts[0]["full_remote_readback"])

    def test_complete_blob_readback_records_exact_reusable_identity(self):
        raw = b"bounded exact body\n"
        fake = types.SimpleNamespace(need=W.need, pin=W.identity, triple=W.triple)
        expected = {"path": W.MAP, "mode": "100644", **W.identity(raw)}
        replies = [{"sha": expected["git_blob"]},
                   {"sha": expected["git_blob"], "encoding": "base64",
                    "content": E.base64.b64encode(raw).decode("ascii")}]
        attempts = []
        with mock.patch.object(E, "api", side_effect=replies):
            result = E.upload(fake, raw, "not-a-real-token", expected, 0, attempts)
        self.assertEqual(result["sha"], expected["git_blob"])
        self.assertTrue(attempts[0]["full_remote_readback"])


if __name__ == "__main__":
    unittest.main()

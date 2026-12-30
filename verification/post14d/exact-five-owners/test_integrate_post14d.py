#!/usr/bin/env python3
"""Eighteen owned, source-only tests; no repository, native, network or authority use."""
from pathlib import Path
import copy
import contextlib
import io
import json
import os
import tempfile
import unittest
from unittest import mock
import integrate_post14d as I

ROOT = Path(__file__).resolve().parent
E = I.literal_module(ROOT / "repair_physical_ledger.py", I.EXPORTER_PIN, "owned_fixed_exporter")
L = I.literal_module(ROOT / "physical_migration.py", I.LOADER_PIN, "owned_physical_loader")

def fixture():
    originals = {"old/moved.txt": b"root\n", "tools/direct.py": b"base\n", "docs/keep.txt": b"unchanged\n"}
    priors = {"new/moved.txt": b"stage14d\n", "tools/direct.py": b"prior\n", "tools/post.py": b"post14d\n"}
    nexts = {"new/moved.txt": b"later moved\n", "tools/direct.py": b"later direct\n", "tools/post.py": b"later post\n"}
    baseline = {p: {"mode": "100644", "git_blob": I.identity(b)["git_blob"]} for p, b in originals.items()}
    current = {"new/moved.txt": {"mode": "100644", "git_blob": I.identity(priors["new/moved.txt"])["git_blob"]},
               "tools/direct.py": {"mode": "100644", "git_blob": I.identity(priors["tools/direct.py"])["git_blob"]},
               "tools/post.py": {"mode": "100644", "git_blob": I.identity(priors["tools/post.py"])["git_blob"]},
               "docs/keep.txt": baseline["docs/keep.txt"]}
    move = {"old_path": "old/moved.txt", "new_path": "new/moved.txt", "old_blob": baseline["old/moved.txt"]["git_blob"],
            "new_blob": current["new/moved.txt"]["git_blob"], "old_mode": "100644", "new_mode": "100644",
            "reason": "Owned prior move.", "accepted_continuation": {"literal_old_receipt": True}}
    edits = []
    for old, path in (("old/moved.txt", "new/moved.txt"), ("tools/direct.py", "tools/direct.py")):
        edits.append({"path": path, "old_blob": baseline[old]["git_blob"], "new_blob": current[path]["git_blob"],
                      "reason": "Owned prior exact edit.", "content_edits": E.exact_hunk(originals[old], priors[path]),
                      "accepted_continuation": {"literal_old_status": "historical"}})
    doc = {"schema_version": 1, "base_commit": I.BASELINE, "legacy": {"status": "failed", "claims": ["literal"]},
           "moves": [move], "edits": edits,
           "new_files": [{"path": "tools/post.py", "blob": current["tools/post.py"]["git_blob"],
                          "mode": "100644", "bytes": len(priors["tools/post.py"]),
                          "sha256": I.identity(priors["tools/post.py"])["sha256"], "reason": "Owned prior addition."}],
           "accepted_generation_n_continuation": {"current_source": I.BASE, "selected_paths": 425}}
    original = (json.dumps(doc, ensure_ascii=False, indent=3) + "\n \t").encode()
    pairs, operations = [], []
    for path in nexts:
        before, after = priors[path], nexts[path]
        operations.append({"path": path, "stage": "owned", "action": "M", "mode": "100644",
                           "before": I.identity(before), "after": I.identity(after)})
        pairs.append({"path": path, "mode": "100644", "before": {"identity": I.identity(before), "complete_utf8": before.decode()},
                      "after": {"identity": I.identity(after), "complete_utf8": after.decode()}})
    new = b"literal archive addition\n"
    operations.append({"path": "docs/tail.txt", "stage": "owned", "action": "A", "mode": "100644",
                       "before": None, "after": I.identity(new), "original_path": "research/checkpoints/owned.txt",
                       "original_commit": "1" * 40})
    target = dict(current)
    for r in operations:
        target[r["path"]] = I.tuple_of(r["after"], r["mode"])
    payloads = {I.identity(b)["git_blob"]: b for b in originals.values()}
    return {"raw": original, "baseline": baseline, "current": current, "target": target,
            "operations": operations, "pairs": pairs, "payloads": payloads}

def compose(f):
    with tempfile.TemporaryDirectory() as d:
        return I.compose(E, L, Path(d), f["raw"], f["baseline"], f["current"], f["target"],
                         f["operations"], f["pairs"], lambda sha: f["payloads"][sha], {"owned_fixture": True})


def ownerless_fixture():
    f = fixture()
    doc = I.parsed(f["raw"])
    doc["new_files"] = []
    f["raw"] = I.encoded(doc)
    return f

@contextlib.contextmanager
def owned_exact_domain(f, extra=False):
    operation = copy.deepcopy(next(row for row in f["operations"] if row["path"] == "tools/post.py"))
    domain = {"tools/post.py": operation}
    if extra:
        domain["tools/unused.py"] = dict(operation, path="tools/unused.py")
    with mock.patch.object(I, "PREEXISTING_OWNER_LEDGER", I.identity(f["raw"])), \
         mock.patch.object(I, "PREEXISTING_OWNER_OPERATIONS", domain):
        yield

def owner_arguments(f):
    operation = copy.deepcopy(next(row for row in f["operations"] if row["path"] == "tools/post.py"))
    pair = next(row for row in f["pairs"] if row["path"] == "tools/post.py")
    return [I.identity(f["raw"]), operation, "tools/post.py", copy.deepcopy(f["baseline"]),
            copy.deepcopy(f["current"]), copy.deepcopy(f["target"]),
            pair["before"]["complete_utf8"].encode(), pair["after"]["complete_utf8"].encode(), None, None]

class Post14dIntegrationCases(unittest.TestCase):
    def test_01_all_three_ownership_classes_and_whole_inverses(self):
        f = fixture()
        r = compose(f)
        self.assertEqual(r["delta"], {"added": 1, "modified": 3, "deleted": 0})
        self.assertEqual(L.restore_edits(r["raw"], r["patches"]), f["raw"])
        self.assertEqual(E.forward(f["raw"], r["patches"]), r["raw"])
        doc = I.parsed(r["raw"])
        self.assertEqual(doc["moves"][0]["accepted_continuation"], {"literal_old_receipt": True})
        self.assertEqual(doc["edits"][0]["accepted_continuation"], {"literal_old_status": "historical"})
        self.assertEqual(len(doc["new_files"]), 2)
        for pair in r["pairs"]:
            before, after = pair["before"]["complete_utf8"].encode(), pair["after"]["complete_utf8"].encode()
            self.assertEqual(E.forward(before, pair["forward"]), after)
            self.assertEqual(L.restore_edits(after, pair["forward"]), before)

    def test_02_all_unselected_bytes_and_statuses_are_literal(self):
        f = fixture()
        r = compose(f)
        before, after = f["raw"], r["raw"]
        cursor, position = 0, 0
        for h in r["patches"]:
            old, new = h["old"].encode(), h["new"].encode()
            gap = before[cursor:h["offset"]]
            self.assertEqual(after[position:position+len(gap)], gap)
            position += len(gap)
            self.assertEqual(after[position:position+len(new)], new)
            position += len(new)
            cursor = h["offset"] + len(old)
        self.assertEqual(after[position:], before[cursor:])
        self.assertEqual(I.parsed(after)["legacy"], I.parsed(before)["legacy"])

    def test_03_mutated_complete_source_pair_refuses(self):
        f = fixture()
        f["pairs"][0]["after"]["complete_utf8"] += "x"
        with self.assertRaises(I.Refusal):
            compose(f)

    def test_04_unlisted_tree_change_refuses(self):
        f = fixture()
        f["target"]["docs/hidden.txt"] = {"mode": "100644", "git_blob": "f" * 40}
        with self.assertRaises(I.Refusal):
            compose(f)

    def test_05_addition_collision_and_duplicate_domain_refuse(self):
        f = fixture()
        f["operations"][-1]["path"] = "new/moved.txt"
        with self.assertRaises(I.Refusal):
            compose(f)
        f = fixture()
        f["operations"].append(copy.deepcopy(f["operations"][-1]))
        with self.assertRaises(I.Refusal):
            compose(f)

    def test_06_stale_historical_inverse_refuses(self):
        f = fixture()
        doc = I.parsed(f["raw"])
        doc["edits"][0]["content_edits"][0]["old"] += "corrupt"
        f["raw"] = I.encoded(doc)
        with self.assertRaises((I.Refusal, E.Refusal, ValueError)):
            compose(f)

    def test_07_immutable_and_unowned_changes_refuse(self):
        f = fixture()
        doc = I.parsed(f["raw"])
        doc["moves"][0]["immutable"] = True
        f["raw"] = I.encoded(doc)
        with self.assertRaises(I.Refusal):
            compose(f)
        f = fixture()
        doc = I.parsed(f["raw"])
        doc["new_files"] = []
        f["raw"] = I.encoded(doc)
        with self.assertRaises(I.Refusal):
            compose(f)

    def test_08_mode_and_baseline_identity_changes_refuse(self):
        f = fixture()
        f["target"]["tools/direct.py"]["mode"] = "100755"
        with self.assertRaises(I.Refusal):
            compose(f)
        f = fixture()
        f["payloads"][f["baseline"]["old/moved.txt"]["git_blob"]] = b"wrong"
        with self.assertRaises(I.Refusal):
            compose(f)

    def test_09_historical_approval_bytes_cannot_be_refreshed(self):
        original = I.encoded({"changes": [{"path": str(i), "current_sha256": "a" * 64} for i in range(227)]})
        I.authenticate(original, I.identity(original), "owned receipt")
        modified = original.replace(b"a" * 64, b"b" * 64, 1)
        with self.assertRaises(I.Refusal):
            I.authenticate(modified, I.identity(original), "owned receipt")
        f = fixture()
        r = compose(f)
        self.assertNotIn("docs/audit/preservation_changes.json", [x["path"] for x in r["accounting"]])

    def test_10_duplicate_json_and_invalid_patch_refuse(self):
        with self.assertRaises(I.Refusal):
            I.parsed(b'{"moves":[],"moves":[]}')
        f = fixture()
        r = compose(f)
        bad = copy.deepcopy(r["patches"])
        bad[0]["offset"] += 1
        with self.assertRaises((E.Refusal, ValueError)):
            E.forward(f["raw"], bad)

    def test_11_complete_stage_root_and_parent_directory_hashes(self):
        f = fixture()
        spec = {"source_base": {"tree": I.hierarchy_hash(f["current"])},
                "target": {"tree": I.hierarchy_hash(f["target"])},
                "stages": [{"stage": "owned", "operations": 4, "after_tree": I.hierarchy_hash(f["target"])}]}
        got = I.stage_roots(spec, f["current"], f["target"], f["operations"])
        self.assertEqual(got[-1]["after_tree"], spec["target"]["tree"])
        spec["stages"][0]["after_tree"] = "0" * 40
        with self.assertRaises(I.Refusal):
            I.stage_roots(spec, f["current"], f["target"], f["operations"])
        with self.assertRaises(I.Refusal):
            I.hierarchy_hash({"a": {"mode": "100644", "git_blob": "a" * 40},
                              "a/b": {"mode": "100644", "git_blob": "b" * 40}})

    def test_12_missing_actual_binding_and_unsafe_input_refuse(self):
        with self.assertRaises(I.Refusal):
            I.check_binding({"schema": "p196.post14d.actual-export-binding.v1", "status": "UNBOUND"}, {})

        # Complete current specification admission; the former null digest refuses.
        spec_raw = (ROOT / "post14d-spec.json").read_bytes()
        I.authenticate(spec_raw, I.SPEC_PIN, "owned current specification")
        actual_spec = I.parsed(spec_raw)
        actual_before = actual_spec["fixed_export"]["manifest_before"]
        self.assertEqual(I.complete_pin(actual_before), {
            "git_blob": "4d6ef631240fa14c08d230d0050d172d1078f41c",
            "bytes": 55123794,
            "sha256": "582515b8654816193598f11d3854243f49d81ce924ae9e4c5f3e4c8c684c9186"})
        former = dict(actual_before, sha256=None)
        with self.assertRaisesRegex(I.Refusal, "COMPLETE_PIN_DIGEST"):
            I.complete_pin(former)

        # Owned small bodies traverse the same binding then authenticate calls.
        owned_before = b"owned complete before ledger\\n"
        owned_after = b"owned complete after ledger\\n"
        owned_spec = copy.deepcopy(actual_spec)
        owned_spec["fixed_export"]["manifest_before"] = I.identity(owned_before)
        owned_spec["fixed_export"]["executed_after_identity"] = I.identity(owned_after)
        owned_pin = I.identity(b"owned fixture only; no actual DATA adoption\\n")
        outputs = {name: dict(owned_pin) for name in I.EXPORT_FILES}
        outputs["manifest.before.json"] = I.identity(owned_before)
        outputs["manifest.after.json"] = I.identity(owned_after)
        binding = {
            "schema": "p196.post14d.actual-export-binding.v1",
            "status": "ACCEPTED_COMPLETE_FIXED_14D_EXPORT_DATA",
            "specification": I.SPEC_PIN,
            "accepted_export_source": owned_spec["fixed_export"]["source"],
            "accepted_fixed_specification": owned_spec["fixed_export"]["specification"],
            "Root_export_DATA_adoption": owned_pin,
            "actual_export_candidate": None,
            "executed_candidate_plan": owned_spec["fixed_export"]["executed_plan"],
            "executed_source_receipt": owned_spec["fixed_export"]["executed_source_receipt"],
            "export_outputs": outputs,
            "execution_authority": None}
        self.assertIsNone(I.check_binding(binding, owned_spec))
        I.authenticate(owned_before, owned_spec["fixed_export"]["manifest_before"], "owned operative before admission")
        self.assertEqual(actual_spec, I.parsed(spec_raw))
        broken_spec = copy.deepcopy(owned_spec)
        broken_spec["fixed_export"]["manifest_before"]["sha256"] = None
        self.assertIsNone(I.check_binding(binding, broken_spec))
        with self.assertRaisesRegex(I.Refusal, "COMPLETE_PIN_DIGEST"):
            I.authenticate(owned_before, broken_spec["fixed_export"]["manifest_before"], "retained predecessor refusal")
        for field, value in (("sha256", None), ("sha256", "0" * 64),
                             ("git_blob", "0" * 40), ("bytes", len(owned_before) + 1)):
            broken = copy.deepcopy(binding)
            broken["export_outputs"]["manifest.before.json"][field] = value
            with self.assertRaises(I.Refusal):
                I.check_binding(broken, owned_spec)
                I.authenticate(owned_before, broken["export_outputs"]["manifest.before.json"], "owned corrupt before output")
        missing = copy.deepcopy(binding)
        del missing["export_outputs"]["manifest.before.json"]["sha256"]
        with self.assertRaisesRegex(I.Refusal, "COMPLETE_PIN_SHAPE"):
            I.check_binding(missing, owned_spec)
        missing = copy.deepcopy(binding)
        missing["Root_export_DATA_adoption"] = None
        with self.assertRaisesRegex(I.Refusal, "COMPLETE_PIN_SHAPE"):
            I.check_binding(missing, owned_spec)
        with tempfile.TemporaryDirectory() as d:
            fifo = Path(d) / "fifo"
            os.mkfifo(fifo)
            with self.assertRaises(I.Refusal):
                I.read_regular(fifo, 100)
            regular = Path(d) / "regular"
            regular.write_bytes(b"x")
            link = Path(d) / "link"
            link.symlink_to(regular)
            with self.assertRaises(I.Refusal):
                I.read_regular(link)
            with self.assertRaises(I.Refusal):
                I.authenticate(b"x", {"bytes": 1, "git_blob": I.identity(b"x")["git_blob"]}, "incomplete")

    def test_13_bounded_failure_diagnostics_preserve_refusal_identity(self):
        # Exercise the operative main exception path with two distinct owned refusals.
        for label in ("COMPLETE_PIN_DIGEST", "PATH_ESCAPE"):
            with tempfile.TemporaryDirectory() as d:
                state = {"stage": "owned-diagnostic", "outputs": {}, "out": d,
                         "actual_export_authenticated": False, "repository_mutated": False,
                         "git_mutated": False, "native_commands": 0}
                output = io.StringIO()
                with mock.patch.object(I.argparse.ArgumentParser, "parse_args", return_value=object()), \
                     mock.patch.object(I, "install_limits"), \
                     mock.patch.object(I, "run", side_effect=I.Refusal(label)) as owned_run, \
                     mock.patch.object(I, "STATE", state), \
                     mock.patch.object(I.signal, "setitimer"), \
                     contextlib.redirect_stdout(output):
                    self.assertEqual(I.main(), 1)
                owned_run.assert_called_once()
                captured = json.loads(output.getvalue())
                retained = I.parsed((Path(d) / "failure.json").read_bytes())
                self.assertEqual(captured, retained)
                self.assertEqual(captured["status"], "FAILED")
                self.assertEqual(captured["exception_type"], "Refusal")
                self.assertEqual(captured["stage"], "owned-diagnostic")
                self.assertEqual(captured["diagnostic"]["code"], label)
                self.assertEqual(captured["diagnostic"]["message_identity"], I.identity(label.encode()))
                self.assertEqual(captured["outputs_completed"], {})
                self.assertIsNone(captured["current_acceptance"])
                self.assertIs(captured["repository_mutated"], False)
                self.assertIs(captured["refs_changed"], False)
                self.assertEqual(captured["native_commands"], 0)
                self.assertLess(len(I.encoded(captured)), 16384)
        private = "IDENTITY: owned-private-path https://invalid.example/?credential=do-not-print"
        record = I.failure_diagnostic(I.Refusal(private))
        self.assertEqual(record["code"], "IDENTITY:")
        self.assertEqual(record["message_identity"], I.identity(private.encode()))
        self.assertNotIn("owned-private-path", json.dumps(record))
        self.assertNotIn("do-not-print", json.dumps(record))
        self.assertIs(record["raw_message_published"], False)
        self.assertIs(record["traceback_published"], False)
        for error, expected in ((I.Refusal("PATH_ESCAPE_SUFFIX"), "unrecognized-reviewed-label"),
                                (I.Refusal("x" * 4097), "message-over-bound"),
                                (I.Refusal("\u00e9" * 3000), "message-over-bound"),
                                (I.Refusal("\ud800"), "message-invalid-utf8")):
            got = I.failure_diagnostic(error)
            self.assertIsNone(got["code"])
            self.assertEqual(got["message_status"], expected)
            if expected != "unrecognized-reviewed-label":
                self.assertIsNone(got["message_identity"])
        class NoString:
            def __str__(self):
                raise AssertionError("Diagnostic must not invoke arbitrary string conversion")
        self.assertEqual(I.failure_diagnostic(I.Refusal(NoString()))["message_status"],
                         "non-string-arguments")
        self.assertEqual(I.failure_diagnostic(E.Refusal("Identity mismatch: private-source"))["code"],
                         "Identity mismatch: ")
        self.assertEqual(I.failure_diagnostic(ValueError("Unsupported physical migration manifest schema"))["code"],
                         "Unsupported physical migration manifest schema")


    def test_14_exact_preexisting_owner_is_added_with_complete_inverse(self):
        f = ownerless_fixture()
        with owned_exact_domain(f):
            r = compose(f)
        self.assertEqual(L.restore_edits(r["raw"], r["patches"]), f["raw"])
        self.assertEqual(E.forward(f["raw"], r["patches"]), r["raw"])
        before_doc, after_doc = I.parsed(f["raw"]), I.parsed(r["raw"])
        self.assertEqual(after_doc["legacy"], before_doc["legacy"])
        row = next(x for x in after_doc["new_files"] if x["path"] == "tools/post.py")
        pair = next(x for x in r["pairs"] if x["path"] == "tools/post.py")
        self.assertEqual(row["preexisting_ownership"]["predecessor"], pair["before"]["identity"])
        self.assertEqual(row["preexisting_ownership"]["successor"], pair["after"]["identity"])
        self.assertEqual(row["blob"], pair["after"]["identity"]["git_blob"])
        self.assertEqual(row["preexisting_ownership"]["fixed14d_ledger"], I.identity(f["raw"]))
        self.assertTrue(row["preexisting_ownership"]["baseline_absent"])
        self.assertTrue(row["preexisting_ownership"]["prior_ledger_owner_absent"])
        self.assertIsNone(row["preexisting_ownership"]["native_acceptance"])
        self.assertIsNone(row["preexisting_ownership"]["canonical_gate_acceptance"])
        self.assertEqual(after_doc[I.KEY]["preexisting_ownership_admissions"], ["tools/post.py"])
        self.assertEqual(r["counts"]["new_files"], {"replaced": 0, "added": 2})
        self.assertEqual(L.restore_edits(pair["after"]["complete_utf8"].encode(), pair["forward"]),
                         pair["before"]["complete_utf8"].encode())

    def test_15_admission_requires_exact_ledger_operation_bodies_and_tree_tuples(self):
        f = ownerless_fixture()
        for mutation in ("ledger", "stage", "mode", "before", "after", "current", "target"):
            with self.subTest(mutation=mutation), owned_exact_domain(f):
                args = owner_arguments(f)
                if mutation == "ledger":
                    args[0]["sha256"] = "0" * 64
                elif mutation == "stage":
                    args[1]["stage"] = "unreviewed"
                elif mutation == "mode":
                    args[1]["mode"] = "100755"
                elif mutation == "before":
                    args[6] += b"corrupt"
                elif mutation == "after":
                    args[7] += b"corrupt"
                elif mutation == "current":
                    args[4]["tools/post.py"]["git_blob"] = "0" * 40
                else:
                    args[5]["tools/post.py"]["mode"] = "100755"
                with self.assertRaises(I.Refusal):
                    I.admit_exact_preexisting_owner(*args)

    def test_16_baseline_move_edit_and_alias_ownership_collisions_refuse(self):
        f = ownerless_fixture()
        for collision in ("baseline", "move", "edit", "alias"):
            with self.subTest(collision=collision), owned_exact_domain(f):
                args = owner_arguments(f)
                if collision == "baseline":
                    args[3]["tools/post.py"] = copy.deepcopy(args[4]["tools/post.py"])
                elif collision == "move":
                    args[8] = {"old_path": "tools/post.py"}
                elif collision == "edit":
                    args[9] = {"path": "tools/post.py"}
                else:
                    args[2] = "different/original.py"
                with self.assertRaisesRegex(I.Refusal, "PREEXISTING_OWNER_COLLISION"):
                    I.admit_exact_preexisting_owner(*args)

    def test_17_partial_exact_admission_domain_refuses(self):
        f = ownerless_fixture()
        with owned_exact_domain(f, extra=True):
            with self.assertRaisesRegex(I.Refusal, "PREEXISTING_COMPLETE_DOMAIN"):
                compose(f)

    def test_18_existing_owner_cannot_be_relabelled_as_a_new_admission(self):
        f = fixture()
        with owned_exact_domain(f):
            with self.assertRaisesRegex(I.Refusal, "PREEXISTING_COMPLETE_DOMAIN"):
                compose(f)


if __name__ == "__main__":
    unittest.main(verbosity=2)

"""Owned cases for exact optional row formatting; every authority value is synthetic.

These cases execute the real core/parser/writers over temporary or in-memory
fixtures. They neither select a repository transition nor grant native credit.
"""
import copy
import json
import subprocess
import tempfile
import unittest
from pathlib import Path

import public_manifest_rebind_core as C
import public_manifest_binding_cli as CLI
import maintenance_preservation_edits as L
import maintenance_preservation_map as B
import row_format_predecessor_core as OLD
import test_public_manifest_rebinding as F

TEST_REVIEW = L.ident(b"SYNTHETIC UNIT FIXTURE ONLY; NO ROOT OR NATIVE AUTHORITY\n")


def document():
    return {
        "schema_version": 1, "base_commit": C.BASE_COMMIT,
        "unrelated": {"status": "UNVERIFIED", "spacing": "  retained  "},
        "moves": [{"old_path": "old.txt", "new_path": "subject/file.txt",
                   "reason": "Exact fixture", "nested": {"items": [1, True, None]}}],
        "edits": [{"path": "subject/edit.txt", "reason": "Prior fixture",
                   "payload": "quote:\" slash:\\ newline:\n  two spaces  ",
                   "large": 900719925474099312345678901234567890}],
        "new_files": [{"path": "subject/extra.txt", "blob": "a" * 40,
                       "mode": "100644", "reason": "Original source."}],
    }


def scope():
    return {"inspected_commit": F.INSPECTED, "target_commit": "b" * 40,
            "current_inventory": L.ident(b"synthetic-current-inventory")}


def empty_appends():
    return {name: [] for name in C.COLLECTIONS}


def inspect(raw, replacements=None, appends=None):
    return C.inspect_row_formatting(raw, replacements or {},
                                    appends if appends is not None else empty_appends(),
                                    B, L, scope())


def select(inspection, selectors=None):
    chosen = selectors if selectors is not None else [
        {"collection": r["collection"], "index": r["index"]}
        for r in inspection["eligible_rows"]]
    result = C.propose_row_format_selection(inspection, chosen, L)
    result["selection_status"] = "ROOT_SELECTED_EXACT_ROW_FORMATTING"
    result["Root_review"] = copy.deepcopy(TEST_REVIEW)
    return result


def apply(raw, selected, replacements=None, appends=None):
    return C.splice_records(raw, replacements or {},
                            appends if appends is not None else empty_appends(),
                            B, L, formatting=selected, format_scope=scope())


def full_fixture():
    f = F.fixture()
    body = b"unchanged preserved addition\n"
    f["bodies"]["unchanged-note.txt"] = body
    f["document"]["new_files"].append({
        "path": "unchanged-note.txt", "blob": L.ident(body)["git_blob"],
        "mode": "100644", "reason": "Retained original note.",
        "annotation": {"spacing": "  original  ", "unverified": True}})
    F.refresh(f)
    return f


def derive(f, core=C, inspection=False):
    blobs = {L.ident(body)["git_blob"]: body for body in f["originals"].values()}
    payloads = []

    def emit(kind, name, original, prior, final, proof):
        record = {"kind": kind, "name": name, "original": original,
                  "prior": prior, "final": final, "proof": proof}
        payloads.append(record)
        return {"index": len(payloads) - 1, "proof": L.ident(L.enc(proof))}

    options = {"inspect_formatting": True} if inspection else {}
    result = core.derive(
        f["raw"], f["baseline"], f["inspected"], f["current"], f["context"],
        f["diagnostics"], f["baseline_anomalies"], f["relocations"], f["extensions"],
        blobs.__getitem__, f["bodies"].__getitem__, f["prior_additions"].__getitem__,
        B, L, F.P, F.A, emit, **options)
    return result, payloads


class OptionalRowFormattingTests(unittest.TestCase):
    def test_01_default_splice_bytes_and_evidence_equal_literal_predecessor(self):
        raw = L.enc(document())
        replacement = copy.deepcopy(document()["edits"][0])
        replacement["reason"] = "Authorized changed fixture."
        args = (raw, {("edits", 0): replacement}, empty_appends(), B, L)
        self.assertEqual(C.splice_records(*args), OLD.splice_records(*args))
        self.assertEqual(C.MAX_MANIFEST_BYTES, 100663296)

    def test_02_inspection_emits_no_map_and_selects_no_authority(self):
        raw = L.enc(document())
        report = inspect(raw)
        self.assertEqual(report["eligible_count"], 3)
        self.assertEqual(report["unformatted_result_bytes"], len(raw))
        self.assertFalse(report["candidate_map_emitted"])
        self.assertFalse(report["map_written"])
        self.assertFalse(report["production_derivation_complete"])
        self.assertIsNone(report["public_validator_result"])
        self.assertEqual(report["selection_status"], "UNSELECTED")
        self.assertNotIn("map", report)

    def test_03_selected_rows_preserve_every_decoded_value_and_whole_inverse(self):
        raw = L.enc(document())
        report = inspect(raw)
        chosen = select(report, [{"collection": "edits", "index": 0}])
        after, evidence = apply(raw, chosen)
        self.assertEqual(json.loads(after), json.loads(raw))
        self.assertEqual(F.inverse(after, evidence), raw)
        self.assertEqual(evidence["replacement_rows"], 0)
        self.assertEqual(evidence["formatting_rows"], 1)
        self.assertEqual(evidence["formatting_saving"], len(raw) - len(after))
        self.assertEqual([B.decoded(x) for x in B.events(raw)],
                         [B.decoded(x) for x in B.events(after)])
        self.assertEqual(len(evidence["forward"]), 1)
        self.assertEqual(evidence["forward"][0]["operation"], "format")

    def test_04_unicode_escapes_large_integer_and_field_order_are_literal(self):
        doc = document()
        doc["edits"][0]["unicode"] = "\u00e9\U0001f642"
        doc["edits"][0]["literal_escape"] = "\\u00e9\\n"
        raw = L.enc(doc)
        after, _ = apply(raw, select(inspect(raw)))
        self.assertEqual(json.loads(after), doc)
        self.assertIn(b"900719925474099312345678901234567890", after)
        self.assertIn('"unicode":"\u00e9\U0001f642"'.encode(), after)
        self.assertIn(b'"literal_escape":"\\\\u00e9\\\\n"', after)
        self.assertIn(b'  two spaces  ', after)
        old_row = next(e[3] for e in B.events(raw) if e[:3] == ("row", "edits", 0))
        new_row = next(e[3] for e in B.events(after) if e[:3] == ("row", "edits", 0))
        self.assertEqual(list(old_row), list(new_row))

    def test_05_semantic_replacement_guard_remains_effective(self):
        raw = L.enc(document())
        with self.assertRaisesRegex(ValueError, "Ineffective row replacement"):
            inspect(raw, {("edits", 0): document()["edits"][0]})
        with self.assertRaisesRegex(ValueError, "Ineffective row replacement"):
            C.splice_records(raw, {("edits", 0): document()["edits"][0]},
                             empty_appends(), B, L)

    def test_06_semantic_replacement_and_format_selection_cannot_overlap(self):
        raw = L.enc(document())
        selected = select(inspect(raw), [{"collection": "edits", "index": 0}])
        changed = copy.deepcopy(document()["edits"][0])
        changed["reason"] = "Separately changed"
        with self.assertRaises(ValueError):
            apply(raw, selected, {("edits", 0): changed})

    def test_07_duplicate_unknown_bool_and_out_of_range_selectors_refused(self):
        report = inspect(L.enc(document()))
        bad = [
            [{"collection": "edits", "index": 0}] * 2,
            [{"collection": "unknown", "index": 0}],
            [{"collection": "edits", "index": True}],
            [{"collection": "edits", "index": -1}],
            [{"collection": "edits", "index": 500}],
        ]
        for rows in bad:
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                C.propose_row_format_selection(report, rows, L)

    def test_08_reordered_selection_is_refused(self):
        report = inspect(L.enc(document()))
        rows = [{"collection": r["collection"], "index": r["index"]}
                for r in reversed(report["eligible_rows"])]
        with self.assertRaisesRegex(ValueError, "physically ordered"):
            C.propose_row_format_selection(report, rows, L)

    def test_09_unselected_or_missing_review_profile_is_refused(self):
        raw = L.enc(document())
        proposal = C.propose_row_format_selection(
            inspect(raw), [{"collection": "moves", "index": 0}], L)
        with self.assertRaisesRegex(ValueError, "Explicit Root"):
            apply(raw, proposal)
        proposal["selection_status"] = "ROOT_SELECTED_EXACT_ROW_FORMATTING"
        with self.assertRaisesRegex(ValueError, "Root review"):
            apply(raw, proposal)

    def test_10_changed_source_scope_semantic_plan_and_row_identities_refused(self):
        raw = L.enc(document())
        selected = select(inspect(raw))
        for field in ("source_map", "semantic_projection", "inspection_identity"):
            altered = copy.deepcopy(selected)
            altered[field]["git_blob"] = "0" * 40
            with self.subTest(field=field), self.assertRaises(ValueError):
                apply(raw, altered)
        for field, value in (("saving", selected["saving"] + 1),
                             ("row_count", float(selected["row_count"])),
                             ("maximum_manifest_bytes", 100663296.0)):
            altered = copy.deepcopy(selected)
            altered[field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                apply(raw, altered)
        altered = copy.deepcopy(selected)
        altered["scope"]["target_commit"] = "c" * 40
        with self.assertRaises(ValueError):
            apply(raw, altered)
        altered = copy.deepcopy(selected)
        altered["rows"][0]["before"]["git_blob"] = "0" * 40
        with self.assertRaises(ValueError):
            apply(raw, altered)

    def test_11_unrecognized_legacy_whitespace_is_not_admitted(self):
        raw = L.enc(document()).replace(b'"reason": "Exact fixture"',
                                        b'"reason" : "Exact fixture"', 1)
        report = inspect(raw)
        self.assertEqual(report["skipped_rows"]["unrecognized_legacy_preimage"], 1)
        with self.assertRaises(ValueError):
            C.propose_row_format_selection(report,
                [{"collection": "moves", "index": 0}], L)

    def test_12_already_compact_rows_are_not_reselected(self):
        raw = L.enc(document())
        after, _ = apply(raw, select(inspect(raw)))
        report = inspect(after)
        self.assertEqual(report["eligible_rows"], [])
        self.assertEqual(report["skipped_rows"]["already_compact"], 3)
        with self.assertRaises(ValueError):
            C.propose_row_format_selection(report,
                [{"collection": "moves", "index": 0}], L)

    def test_13_semantic_changes_and_appends_keep_independent_values_and_inverse(self):
        raw = L.enc(document())
        changed = copy.deepcopy(document()["edits"][0])
        changed["reason"] = "Authorized actual changed fixture"
        replacements = {("edits", 0): changed}
        appends = empty_appends()
        appends["new_files"].append({"path": "another.txt", "blob": "b" * 40,
                                    "mode": "100644", "reason": "Another fixture"})
        report = inspect(raw, replacements, appends)
        selected = select(report)
        after, proof = apply(raw, selected, replacements, appends)
        expected = document()
        expected["edits"][0] = changed
        expected["new_files"].extend(appends["new_files"])
        self.assertEqual(json.loads(after), expected)
        self.assertEqual(F.inverse(after, proof), raw)
        self.assertEqual(report["unformatted_result_bytes"] - selected["saving"], len(after))
        self.assertEqual(proof["replacement_rows"], 1)
        self.assertEqual(proof["appended_rows"]["new_files"], 1)

    def test_14_real_B_and_L_writers_accept_compact_preimages_and_restore_them(self):
        raw = L.enc(document())
        compact, _ = apply(raw, select(inspect(raw)))
        old = document()["edits"][0]
        new = copy.deepcopy(old)
        new["reason"] = "Supported later writer"
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "before.json").write_bytes(L.enc(old))
            (root / "after.json").write_bytes(L.enc(new))
            entry = lambda name, row: {"file": name, "identity": L.ident(L.enc(row))}
            overlay = {"base_commit": C.BASE_COMMIT, "operations": [{
                "operation": "replace", "collection": "edits",
                "selector": {"path": old["path"]},
                "before": entry("before.json", old), "after": entry("after.json", new)}]}
            for writer in (lambda: B.update(compact, overlay, root, L),
                           lambda: L.map_update(compact, overlay, root)):
                after, proof = writer()
                self.assertEqual(json.loads(after)["edits"][0], new)
                self.assertEqual(F.inverse(after, proof), compact)
                self.assertIn(L.render_row(new), after)

    def test_15_complete_derive_default_equals_literal_predecessor(self):
        f = full_fixture()
        current, current_payloads = derive(f)
        previous, previous_payloads = derive(f, core=OLD)
        self.assertEqual(current, previous)
        self.assertEqual(current_payloads, previous_payloads)

    def test_16_complete_derive_inspection_then_selected_format_has_same_semantics(self):
        f = full_fixture()
        inspection, inspected_payloads = derive(f, inspection=True)
        self.assertEqual(inspection["eligible_count"], 1)
        self.assertEqual(inspection["eligible_rows"][0]["collection"], "new_files")
        self.assertEqual(inspection["eligible_rows"][0]["index"], 1)
        plain, plain_payloads = derive(f)
        f["context"]["row_format_selection"] = select(inspection)
        selected, selected_payloads = derive(f)
        self.assertEqual(json.loads(selected["map"]), json.loads(plain["map"]))
        self.assertEqual(F.inverse(selected["map"], selected["map_evidence"]), f["raw"])
        self.assertEqual(selected["counts"], plain["counts"])
        self.assertEqual(selected["selected_discrepancy_closure"],
                         plain["selected_discrepancy_closure"])
        self.assertEqual(inspected_payloads, plain_payloads)
        self.assertEqual(selected_payloads, plain_payloads)
        self.assertFalse(inspection["production_derivation_complete"])

    def test_17_inspection_cannot_install_a_selection_or_bypass_upstream_owner_checks(self):
        f = full_fixture()
        report, _ = derive(f, inspection=True)
        f["context"]["row_format_selection"] = select(report)
        with self.assertRaisesRegex(ValueError, "Inspection cannot select"):
            derive(f, inspection=True)
        del f["context"]["row_format_selection"]
        f["document"]["moves"][0]["old_blob"] = "0" * 40
        F.refresh(f)
        with self.assertRaisesRegex(ValueError, "baseline identity"):
            derive(f, inspection=True)

    def test_18_current_inventory_identity_changes_refuse_prior_selection(self):
        raw = L.enc(document())
        selected = select(inspect(raw))
        changed_scope = scope()
        changed_scope["current_inventory"] = L.ident(b"different synthetic current inventory")
        with self.assertRaisesRegex(ValueError, "Exact measured"):
            C.splice_records(raw, {}, empty_appends(), B, L,
                             formatting=selected, format_scope=changed_scope)

    def test_19_exact_96MiB_boundary_and_one_excess_remain_enforced(self):
        raw = L.enc(document())
        saving = inspect(raw)["eligible_total_saving"]
        appends = empty_appends()
        row = {"path": "large-fixture.txt", "mode": "100644", "blob": "d" * 40,
               "reason": ""}
        overhead = len(C.render_compact_row(row, L))
        padding = C.MAX_MANIFEST_BYTES + saving - len(raw) - 2 - overhead
        self.assertGreater(padding, 0)
        row["reason"] = "x" * padding
        appends["new_files"] = [row]
        report = inspect(raw, appends=appends)
        self.assertFalse(report["unformatted_result_within_cap"])
        selected = select(report)
        after, proof = apply(raw, selected, appends=appends)
        self.assertEqual(len(after), 100663296)
        self.assertEqual(F.inverse(after, proof), raw)
        del after, proof, report, selected
        row["reason"] += "x"
        report = inspect(raw, appends=appends)
        with self.assertRaisesRegex(ValueError, "96 MiB"):
            apply(raw, select(report), appends=appends)

    def test_20_real_git_proposal_is_unselected_and_checkout_remains_literal(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            repo = root / "repo"
            repo.mkdir()
            def git(*args):
                return subprocess.run(["git", *args], cwd=repo, check=True,
                                      capture_output=True, timeout=30).stdout
            git("init", "-q")
            git("config", "user.name", "Synthetic format fixture")
            git("config", "user.email", "fixture@example.invalid")
            map_path = repo / C.MAP_PATH
            map_path.parent.mkdir(parents=True)
            raw = L.enc(document())
            map_path.write_bytes(raw)
            git("add", ".")
            git("commit", "-qm", "Synthetic row-format fixture")
            commit = git("rev-parse", "HEAD").decode().strip()
            tree = git("rev-parse", "HEAD^{tree}").decode().strip()
            probe = CLI.Evidence(root / "probe", repo)
            target = {"commit": commit, "tree": tree}
            current = CLI.tree(repo, target, probe, "actual")
            context = {"inspected_commit": F.INSPECTED, "target_commit": commit}
            report = C.inspect_row_formatting(raw, {}, empty_appends(), B, L,
                                              C.row_format_scope(context, current, L))
            report_path, rows_path = root / "inspection.json", root / "rows.json"
            report_path.write_bytes(L.enc(report))
            rows_path.write_bytes(L.enc([{"collection": "edits", "index": 0}]))
            evidence = CLI.Evidence(root / "proposal", repo)
            result = CLI.do_propose_format(
                repo, root, {"target": target, "context": context}, evidence,
                (C, None, B, L, None, None, {}), report_path, rows_path)
            proposal = json.loads((evidence.root / result["proposal"]["file"]).read_bytes())
            self.assertEqual(proposal["selection_status"], "UNSELECTED_EXACT_FORMAT_PROPOSAL")
            self.assertIsNone(proposal["Root_review"])
            self.assertFalse(result["map_written"])
            pairs = json.loads((evidence.root / "row-format-selected-pairs.json").read_bytes())
            self.assertIsNone(pairs["Root_review"])
            self.assertEqual(pairs["proposal"], CLI.identity(CLI.encode(proposal)))
            self.assertEqual(len(pairs["pairs"]), 1)
            one = pairs["pairs"][0]
            self.assertEqual((one["collection"], one["index"]), ("edits", 0))
            self.assertEqual(one["before"].encode(), L.render_row(document()["edits"][0]))
            self.assertEqual(one["after"].encode(), C.render_compact_row(document()["edits"][0], L))
            self.assertEqual(map_path.read_bytes(), raw)
            self.assertEqual(git("status", "--porcelain=v1", "-z", "--untracked-files=all"), b"")
            with self.assertRaisesRegex(ValueError, "Explicit Root"):
                C.splice_records(raw, {}, empty_appends(), B, L, formatting=proposal,
                                 format_scope=report["scope"])


if __name__ == "__main__":
    unittest.main(verbosity=2)

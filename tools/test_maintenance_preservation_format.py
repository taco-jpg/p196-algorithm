"""Dual-format selected preimages for maintained preservation-map writers.

All files are synthetic temporary fixtures. No Git, subprocess, network,
publication, native compiler, or production manifest is invoked by this suite.
The existing maintenance-accounting fixture supplies its unchanged real
composition/readback code with only its original local transport mocks.
"""
import copy
import json
from pathlib import Path
import tempfile
import unittest

import maintenance_preservation_edits as L
import maintenance_preservation_map as B
import maintenance_history_accounting as A
import test_maintenance_history_accounting as fixtures


class CompactWriterTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="p196-row-format-")
        self.addCleanup(self.temporary.cleanup)
        self.packet = Path(self.temporary.name)
        self.serial = 0
        self.base = "a" * 40
        self.before = {
            "path": "docs/generated.json", "old_blob": "b" * 40,
            "new_blob": "c" * 40, "old_mode": "100644", "new_mode": "100644",
            "reason": 'Preserve spaces, "quotes", and \\slashes\\; café.',
            "evidence": {"rows": [1, 2, True, None], "literal": "x \t y\nz"},
        }
        self.after = copy.deepcopy(self.before)
        self.after["new_blob"] = "d" * 40
        self.after["followups"] = [{"prior": "c" * 40, "current": "d" * 40}]
        self.other = {"path": "docs/untouched.json", "old_blob": "1" * 40,
                      "new_blob": "2" * 40, "reason": "Exact unrelated bytes"}
        self.move = {
            "old_path": "history/record.json", "new_path": "docs/history/record.json",
            "old_blob": "3" * 40, "new_blob": "4" * 40,
            "old_mode": "100644", "new_mode": "100644",
            "path_relocations": [{"from": "history/record.json",
                                  "to": "docs/history/record.json"}],
        }

    def descriptor(self, row):
        raw = L.enc(row)
        name = str(self.serial).zfill(3) + ".json"
        self.serial += 1
        (self.packet / name).write_bytes(raw)
        (self.packet / name).chmod(0o644)
        return {"file": name, "identity": L.ident(raw), "mode": "100644"}

    def operation(self, before, after, collection="edits", selector=None):
        if selector is None:
            key = "old_path" if collection == "moves" else "path"
            selector = {key: (before if before is not None else after)[key]}
        row = {"collection": collection, "selector": selector,
               "operation": "replace" if before is not None else "append",
               "after": self.descriptor(after)}
        if before is not None:
            row["before"] = self.descriptor(before)
        return row

    def overlay(self, *operations):
        return {"base_commit": self.base, "operations": list(operations)}

    def document(self):
        return {"schema_version": 1, "base_commit": self.base,
                "original_metadata": {"keep": [17, "space remains literal"]},
                "moves": [copy.deepcopy(self.move)],
                "edits": [copy.deepcopy(self.before), copy.deepcopy(self.other)],
                "new_files": [{"path": "docs/addition.json", "blob": "5" * 40,
                               "mode": "100644", "reason": "Keep raw record"}]}

    def compact(self, raw, row):
        old = L.render_row(row)
        self.assertEqual(raw.count(old), 1)
        return raw.replace(old, L.render_compact_row(row), 1)

    def run_writer(self, name, raw, overlay):
        if name == "B":
            return B.update(raw, overlay, self.packet, L)
        self.assertEqual(name, "L")
        return L.map_update(raw, overlay, self.packet)

    def replay(self, raw, spans):
        pieces, cursor = [], 0
        for span in spans:
            offset = span["offset"]
            before, after = span["before"].encode(), span["after"].encode()
            self.assertGreaterEqual(offset, cursor)
            self.assertEqual(raw[offset:offset + len(before)], before)
            pieces.extend((raw[cursor:offset], after))
            cursor = offset + len(before)
        return b"".join(pieces + [raw[cursor:]])

    def assert_inverse(self, before, after, evidence):
        self.assertEqual(self.replay(before, evidence["forward"]), after)
        self.assertEqual(self.replay(after, evidence["inverse"]), before)
        self.assertEqual(evidence["map_before"], L.ident(before))
        self.assertEqual(evidence["map_after"], L.ident(after))
        self.assertTrue(evidence["all_other_map_bytes_preserved"])
        self.assertTrue(evidence["full_inverse_exact"])
        self.assertTrue(evidence["decoded_update_matches_independent_expected_json"])

    def update_one(self, writer, compact):
        before = L.enc(self.document())
        if compact:
            before = self.compact(before, self.before)
        selected = L.render_compact_row(self.before) if compact else L.render_row(self.before)
        overlay = self.overlay(self.operation(self.before, self.after))
        after, evidence = self.run_writer(writer, before, overlay)
        self.assertEqual(after, before.replace(selected, L.render_row(self.after), 1))
        self.assertEqual(json.loads(after)["edits"], [self.after, self.other])
        self.assert_inverse(before, after, evidence)
        return before, after, evidence

    def test_01_legacy_renderer_is_literal(self):
        expected = ("    " + json.dumps(self.before, ensure_ascii=False, indent=2)
                    .replace("\n", "\n    ")).encode()
        self.assertEqual(L.render_row(self.before), expected)

    def test_02_compact_matches_defined_token_format(self):
        rows = [self.before, self.move,
                {"path": "δ/中.json", "value": ["\\\"", "\t\r\n ", "\\\\", {}, []],
                 "number": -1.25e-10}]
        for row in rows:
            with self.subTest(row=row):
                tokens = json.dumps(row, ensure_ascii=False, separators=(",", ":")).encode()
                expected = b"    {\n      " + tokens[1:-1] + b"\n    }"
                self.assertEqual(L.render_compact_row(row), expected)
                self.assertEqual(json.loads(expected), row)
                self.assertLessEqual(len(expected), len(L.render_row(row)))
                self.assertTrue(L.exact_row_preimage(expected, row))
                self.assertTrue(L.exact_row_preimage(L.render_row(row), row))

    def test_03_stream_parser_keeps_compact_values(self):
        raw = self.compact(L.enc(self.document()), self.before)
        rows = [event for event in B.events(raw) if event[:3] == ("row", "edits", 0)]
        self.assertEqual(len(rows), 1)
        self.assertEqual(rows[0][3], self.before)
        self.assertEqual(raw[rows[0][4]:rows[0][5]], L.render_compact_row(self.before))

    def test_04_stream_writer_accepts_compact_with_full_inverse(self):
        self.update_one("B", True)

    def test_05_whole_writer_accepts_compact_with_full_inverse(self):
        self.update_one("L", True)

    def test_06_stream_writer_legacy_output_is_unchanged(self):
        self.update_one("B", False)

    def test_07_whole_writer_legacy_output_is_unchanged(self):
        self.update_one("L", False)

    def test_08_mixed_move_and_edit_formats_remain_local(self):
        changed_move = copy.deepcopy(self.move)
        changed_move["new_blob"] = "6" * 40
        for writer in ("B", "L"):
            with self.subTest(writer=writer):
                raw = self.compact(L.enc(self.document()), self.before)
                overlay = self.overlay(
                    self.operation(self.before, self.after),
                    self.operation(self.move, changed_move, "moves"))
                after, evidence = self.run_writer(writer, raw, overlay)
                expected = raw.replace(L.render_compact_row(self.before),
                                       L.render_row(self.after), 1)
                expected = expected.replace(L.render_row(self.move),
                                            L.render_row(changed_move), 1)
                self.assertEqual(after, expected)
                self.assertEqual(json.loads(after)["moves"][0]["path_relocations"],
                                 self.move["path_relocations"])
                self.assert_inverse(raw, after, evidence)

    def test_09_later_update_and_two_complete_inverses(self):
        third = copy.deepcopy(self.after)
        third["new_blob"] = "7" * 40
        for writer in ("B", "L"):
            with self.subTest(writer=writer):
                original, first, first_evidence = self.update_one(writer, True)
                final, second_evidence = self.run_writer(
                    writer, first, self.overlay(self.operation(self.after, third)))
                self.assertEqual(final, first.replace(L.render_row(self.after),
                                                      L.render_row(third), 1))
                self.assert_inverse(first, final, second_evidence)
                self.assertEqual(self.replay(
                    self.replay(final, second_evidence["inverse"]),
                    first_evidence["inverse"]), original)

    def test_10_append_retains_legacy_output_and_compact_prior(self):
        added = {"path": "docs/later.json", "old_blob": "8" * 40,
                 "new_blob": "9" * 40, "reason": "Exact appended row"}
        for writer in ("B", "L"):
            with self.subTest(writer=writer):
                raw = self.compact(L.enc(self.document()), self.before)
                after, evidence = self.run_writer(
                    writer, raw, self.overlay(self.operation(None, added)))
                self.assertEqual(json.loads(after)["edits"],
                                 [self.before, self.other, added])
                self.assertIn(L.render_compact_row(self.before), after)
                self.assertIn(L.render_row(added), after)
                self.assert_inverse(raw, after, evidence)

    def test_11_identical_reuse_keeps_original_format(self):
        for writer in ("B", "L"):
            with self.subTest(writer=writer):
                raw = self.compact(L.enc(self.document()), self.before)
                after, evidence = self.run_writer(
                    writer, raw, self.overlay(self.operation(self.before, self.before)))
                self.assertEqual(after, raw)
                self.assertEqual(evidence["applied_operations"], 0)
                self.assertEqual(evidence["already_identical_operations"], 1)
                self.assert_inverse(raw, after, evidence)

    def test_12_noncanonical_spacing_refuses_without_output(self):
        compact = L.render_compact_row(self.before)
        variants = [compact.replace(b'":', b'": ', 1),
                    compact.replace(b"\n      ", b"\n       ", 1),
                    compact.replace(b",", b",\t", 1)]
        for writer in ("B", "L"):
            for bad in variants:
                with self.subTest(writer=writer, variant=bad):
                    raw = L.enc(self.document()).replace(L.render_row(self.before), bad, 1)
                    self.assertEqual(json.loads(raw), self.document())
                    with self.assertRaises(ValueError):
                        self.run_writer(writer, raw,
                                        self.overlay(self.operation(self.before, self.after)))

    def test_13_wrong_before_body_refuses(self):
        wrong = copy.deepcopy(self.before)
        wrong["new_blob"] = "f" * 40
        for writer in ("B", "L"):
            with self.subTest(writer=writer):
                raw = self.compact(L.enc(self.document()), self.before)
                with self.assertRaises(ValueError):
                    self.run_writer(writer, raw,
                                    self.overlay(self.operation(wrong, self.after)))

    def test_14_equal_but_reordered_before_is_not_exact_preimage(self):
        reordered = dict(reversed(list(self.before.items())))
        self.assertEqual(reordered, self.before)
        for writer in ("B", "L"):
            with self.subTest(writer=writer):
                raw = self.compact(L.enc(self.document()), self.before)
                with self.assertRaises(ValueError):
                    self.run_writer(writer, raw,
                                    self.overlay(self.operation(reordered, self.after)))

    def test_15_duplicate_selected_rows_refuse(self):
        doc = self.document()
        doc["edits"].insert(1, copy.deepcopy(self.before))
        raw = L.enc(doc)
        raw = raw.replace(L.render_row(self.before), L.render_compact_row(self.before), 1)
        for writer in ("B", "L"):
            with self.subTest(writer=writer):
                with self.assertRaises(ValueError):
                    self.run_writer(writer, raw,
                                    self.overlay(self.operation(self.before, self.after)))

    def test_16_wrong_baseline_refuses(self):
        for writer in ("B", "L"):
            with self.subTest(writer=writer):
                raw = self.compact(L.enc(self.document()), self.before)
                overlay = self.overlay(self.operation(self.before, self.after))
                overlay["base_commit"] = "f" * 40
                with self.assertRaises(ValueError):
                    self.run_writer(writer, raw, overlay)

    def test_17_changed_packet_bytes_refuse(self):
        for writer in ("B", "L"):
            with self.subTest(writer=writer):
                raw = self.compact(L.enc(self.document()), self.before)
                operation = self.operation(self.before, self.after)
                (self.packet / operation["after"]["file"]).write_bytes(b'{"changed":true}\n')
                with self.assertRaises(ValueError):
                    self.run_writer(writer, raw, self.overlay(operation))

    def test_18_single_line_compact_is_not_the_selected_format(self):
        single = b"    " + json.dumps(
            self.before, ensure_ascii=False, separators=(",", ":")).encode()
        raw = L.enc(self.document()).replace(L.render_row(self.before), single, 1)
        self.assertEqual(json.loads(raw), self.document())
        for writer in ("B", "L"):
            with self.subTest(writer=writer):
                with self.assertRaises(ValueError):
                    self.run_writer(writer, raw,
                                    self.overlay(self.operation(self.before, self.after)))

    def test_19_literal_escapes_and_unicode_survive_update(self):
        self.assertIn("café", self.before["reason"])
        for writer in ("B", "L"):
            with self.subTest(writer=writer):
                before, after, _ = self.update_one(writer, True)
                self.assertEqual(json.loads(before)["edits"][0]["reason"],
                                 json.loads(after)["edits"][0]["reason"])
                self.assertEqual(json.loads(before)["edits"][0]["evidence"],
                                 json.loads(after)["edits"][0]["evidence"])

    def test_20_whole_writer_retains_legacy_empty_row_behavior(self):
        doc = {"base_commit": self.base, "moves": [], "edits": [{}], "new_files": []}
        raw = L.enc(doc)
        changed = {"path": "docs/empty-row-now-bound.json"}
        after, evidence = self.run_writer(
            "L", raw, self.overlay(self.operation({}, changed, selector={})))
        expected = copy.deepcopy(doc)
        expected["edits"] = [changed]
        self.assertEqual(json.loads(after), expected)
        self.assert_inverse(raw, after, evidence)
        with self.assertRaises(ValueError):
            L.render_compact_row({})

    def test_21_whole_locator_rejects_cross_format_ambiguity(self):
        doc = self.document()
        doc["new_files"].append(copy.deepcopy(self.before))
        raw = L.enc(doc)
        raw = raw.replace(L.render_row(self.before), L.render_compact_row(self.before), 1)
        with self.assertRaises(ValueError):
            L.map_update(raw, self.overlay(self.operation(self.before, self.after)), self.packet)


class CompactAccountingIntegrationTests(unittest.TestCase):
    def fixture(self):
        case = fixtures.MaintenanceAccountingTests(
            methodName="test_live_update_preserves_originals_metadata_and_external_images")
        self.addCleanup(case.doCleanups)
        case.setUp()
        return case

    def compact_map(self, case):
        raw = (case.repo / A.MAP).read_bytes()
        selected = [event for event in B.events(raw)
                    if event[0] == "row" and event[1] in ("moves", "edits")
                    and event[3].get("path") != "docs/unrelated.md"]
        for event in reversed(selected):
            raw = raw[:event[4]] + L.render_compact_row(event[3]) + raw[event[5]:]
        case.put(A.MAP, raw)
        case.seal_index()
        return raw

    def test_22_real_live_history_composition_accepts_compact(self):
        case = self.fixture()
        original_map = self.compact_map(case)
        before_images, index = case.images(), case.index
        finals = case.finals()
        output = case.directory / "compact-history"
        A.update_history(case.repo, output, case.base, finals)
        current_map = (case.repo / A.MAP).read_bytes()
        evidence = json.loads((output / "accounting/map-splices-and-inverse.json").read_bytes())
        self.assertEqual(A.replay(current_map, evidence["inverse"], L), original_map)
        self.assertEqual(case.index, index)
        view = case.reader()
        for path, original in A.LIVE.items():
            self.assertEqual((case.repo / path).read_bytes(), finals[path])
            self.assertEqual(view.read_before(original), case.originals[original])
        for path in A.OUTPUTS:
            self.assertEqual(case.images()[path], before_images[path])
        self.assertIn(L.render_row(case.untouched), current_map)
        case.process.assert_not_called()

    def test_23_real_catalog_accounting_accepts_compact_and_closes_size(self):
        case = self.fixture()
        original_map = self.compact_map(case)
        state = A.capture_catalog(case.repo, case.directory / "compact-catalog", case.base)
        generated = case.rendered(len(original_map))
        def render(args, **kwargs):
            self.assertEqual(args, [A.sys.executable, "-B", "tools/research_catalog.py", "--write"])
            self.assertEqual(kwargs["timeout"], 1500)
            for path, raw in generated.items():
                case.put(path, raw)
            return A.subprocess.CompletedProcess(args, 0)
        case.process.side_effect = render
        A.run_catalog(state, [A.sys.executable, "-B", "tools/research_catalog.py", "--write"],
                      case.directory / "compact-catalog.log", timeout=1500)
        A.account_catalog(state)
        current_map = (case.repo / A.MAP).read_bytes()
        evidence = json.loads((state["out"] / "map-splices-and-inverse.json").read_bytes())
        self.assertEqual(A.replay(current_map, evidence["inverse"], L), original_map)
        self.assertEqual(A.csv_size_cell(
            (case.repo / A.CSV_PATH).read_bytes(), case.fields, A.MAP)[0], len(current_map))
        view = case.reader()
        for path in A.OUTPUTS:
            old = A.S.LEGACY_PATH if path == A.S.SOURCE_PATH else path
            self.assertEqual(view.read_before(old), case.originals[old])
        for path in A.OUTPUTS[1:]:
            self.assertEqual((case.repo / path).read_bytes(), generated[path])
        for path in A.LIVE:
            self.assertEqual((case.repo / path).read_bytes(), case.initial[path])
        receipt = json.loads((state["out"] / "map-size-composition.json").read_bytes())
        self.assertEqual(receipt["catalog_invocations"], 1)
        self.assertLessEqual(len(receipt["attempts"]), 3)
        self.assertTrue(receipt["other_thirteen_outputs_unchanged"])
        self.assertEqual(case.process.call_count, 1)

    def test_24_real_history_noncanonical_preimage_still_refuses(self):
        case = self.fixture()
        raw = self.compact_map(case)
        path = next(iter(A.LIVE))
        row = next(row for row in case.rows if row["path"] == path)
        compact = L.render_compact_row(row)
        self.assertEqual(raw.count(compact), 1)
        bad = compact.replace(b'":', b'": ', 1)
        case.put(A.MAP, raw.replace(compact, bad, 1))
        case.seal_index()
        before = case.images()
        with self.assertRaises(ValueError):
            A.update_history(case.repo, case.directory / "noncanonical-history",
                             case.base, case.finals())
        self.assertEqual(case.images(), before)
        case.process.assert_not_called()


if __name__ == "__main__":
    unittest.main()

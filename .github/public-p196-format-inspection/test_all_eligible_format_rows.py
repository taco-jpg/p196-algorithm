"""Finite selector-request cases; no actual map or formatting authority."""
import copy
import json
from pathlib import Path
import tempfile
import unittest

import select_all_eligible_format_rows as S


def fixture():
    source = S.identity(b"original raw map fixture\n" * 32)
    plan = {"schema": "p196.public-manifest-binding-cli.v1.plan",
            "target": {"commit": "1" * 40, "tree": "2" * 40},
            "inspected": {"commit": "3" * 40, "tree": "4" * 40},
            "limits": {"manifest_bytes": S.MAX_FILE, "tracked_paths": 124126,
                       "evidence_bytes": 2147483648},
            "context": {"map_before": source}}
    before = b'    {\n      "n": 1\n    }'
    after = b'    {\n      "n":1\n    }'
    rows = [{"collection": collection, "index": index, "offset": offset,
             "before": S.identity(before), "after": S.identity(after),
             "saving": len(before) - len(after)}
            for collection, index, offset in (("moves", 0, 10), ("edits", 1, 100),
                                               ("new_files", 0, 200))]
    inspection = {
        "schema": "p196.public-map.row-format-inspection.v1",
        "status": "MEASURED_UPSTREAM_DERIVATION_ONLY", "selection_status": "UNSELECTED",
        "source_map": source,
        "scope": {"inspected_commit": plan["inspected"]["commit"],
                  "target_commit": plan["target"]["commit"],
                  "current_inventory": S.identity(b"exact synthetic typed inventory")},
        "semantic_projection": S.identity(b"exact synthetic semantic projection"),
        "original_row_counts": {"moves": 1, "edits": 2, "new_files": 1},
        "eligible_rows": rows, "eligible_count": len(rows),
        "eligible_identity": S.identity(S.canonical(rows)),
        "eligible_total_saving": sum(row["saving"] for row in rows),
        "unformatted_result_bytes": 900,
        "maximum_manifest_bytes": S.MAX_FILE, "map_written": False,
        "candidate_map_emitted": False, "production_derivation_complete": False,
        "public_validator_result": None, "native_acceptance": False}
    cli = {"schema": "p196.public-manifest-binding-cli.v1.result",
           "status": "PASS", "operation": "inspect-format", "target": plan["target"],
           "plan": None, "inspection": {"file": "row-format-inspection.json", "identity": None},
           "entry_manifest": source, "before_manifest": source, "after_manifest": source,
           "map_written": False, "candidate_map_emitted": False,
           "production_derivation_complete": False, "public_validator": None,
           "native_acceptance": False, "remote_writes": 0, "private_operations": 0}
    return inspection, cli, plan


def inputs(inspection, cli, plan, *, refresh_rows=True):
    inspection, cli, plan = copy.deepcopy((inspection, cli, plan))
    if refresh_rows:
        inspection["eligible_count"] = len(inspection["eligible_rows"])
        inspection["eligible_identity"] = S.identity(S.canonical(inspection["eligible_rows"]))
        inspection["eligible_total_saving"] = sum(row["saving"] for row in inspection["eligible_rows"])
    inspection_raw, plan_raw = S.encoded(inspection), S.encoded(plan)
    cli["inspection"]["identity"] = S.identity(inspection_raw)
    cli["plan"] = S.identity(plan_raw)
    return inspection_raw, S.encoded(cli), plan_raw


class AllEligibleSelectorTests(unittest.TestCase):
    def test01_all_rows_in_exact_physical_order_remain_unselected(self):
        i, c, p = fixture()
        selectors, receipt = S.make_selectors(*inputs(i, c, p))
        self.assertEqual(json.loads(selectors), [{"collection": row["collection"], "index": row["index"]}
                                                for row in i["eligible_rows"]])
        r = json.loads(receipt)
        self.assertEqual(r["row_count"], 3)
        self.assertEqual(r["selectors"], S.identity(selectors))
        self.assertEqual(r["saving"], 3)
        self.assertEqual(r["projected_result_bytes"], 897)
        self.assertTrue(r["projected_within_cap"])
        for key in ("Root_review", "formatting_authority", "production_activation"):
            self.assertIsNone(r[key])
        for key in ("map_written", "candidate_map_emitted", "native_acceptance"):
            self.assertIs(r[key], False)

        # Exercise the unchanged real parser/inspector/proposal boundary as well
        # as the synthetic receipt refusal fixtures used by the other methods.
        import public_manifest_rebind_core as C
        import maintenance_preservation_map as B
        import maintenance_preservation_edits as L
        raw_map = L.enc({"base_commit": "3" * 40, "moves": [{"old": "a", "new": "b"}],
                         "edits": [{"path": "b", "values": [1, 2, 3]}],
                         "new_files": [{"path": "c", "reason": "exact  spaces"}]})
        scope = i["scope"]
        real = C.inspect_row_formatting(raw_map, {}, {}, B, L, scope)
        p["context"]["map_before"] = S.identity(raw_map)
        for field in ("entry_manifest", "before_manifest", "after_manifest"):
            c[field] = p["context"]["map_before"]
        raw_i, raw_c, raw_p = inputs(real, c, p)
        exact_selectors, exact_receipt = S.make_selectors(raw_i, raw_c, raw_p)
        proposal = C.propose_row_format_selection(
            json.loads(raw_i), json.loads(exact_selectors), L)
        self.assertEqual(proposal["rows"], real["eligible_rows"])
        self.assertEqual(proposal["row_count"], 3)
        self.assertEqual(proposal["inspection_identity"], S.identity(raw_i))
        self.assertEqual(proposal["saving"], json.loads(exact_receipt)["saving"])
        self.assertEqual(proposal["selection_status"], "UNSELECTED_EXACT_FORMAT_PROPOSAL")
        self.assertIsNone(proposal["Root_review"])
        observed = []
        for event in B.events(raw_map):
            if event[0] == "row":
                _, collection, index, row, start, end = event
                self.assertEqual(raw_map[start:end], L.render_row(row))
                self.assertEqual(json.loads(raw_map[start:end]),
                                 json.loads(C.render_compact_row(row, L)))
                observed.append({"collection": collection, "index": index})
        self.assertEqual(json.loads(exact_selectors), observed)

    def test02_changed_complete_inspection_without_receipt_pin_refuses(self):
        raw, receipt, plan = inputs(*fixture())
        changed = json.loads(raw)
        changed["eligible_rows"][0]["offset"] += 1
        with self.assertRaisesRegex(ValueError, "EXACT_SAME_RUN"):
            S.make_selectors(S.encoded(changed), receipt, plan)

    def test03_changed_complete_plan_without_receipt_pin_refuses(self):
        raw, receipt, plan = inputs(*fixture())
        changed = json.loads(plan)
        changed["qualification"] = "different selected bytes"
        with self.assertRaisesRegex(ValueError, "EXACT_SAME_RUN"):
            S.make_selectors(raw, receipt, S.encoded(changed))

    def test04_wrong_target_or_current_scope_refuses(self):
        for where in ("receipt", "scope"):
            with self.subTest(where=where):
                i, c, p = fixture()
                if where == "receipt":
                    c["target"] = {**p["target"], "commit": "5" * 40}
                else:
                    i["scope"]["target_commit"] = "5" * 40
                with self.assertRaises(ValueError):
                    S.make_selectors(*inputs(i, c, p))

    def test05_wrong_raw_map_or_semantic_identity_refuses(self):
        for where in ("map", "semantic"):
            with self.subTest(where=where):
                i, c, p = fixture()
                if where == "map":
                    i["source_map"] = S.identity(b"different raw map")
                else:
                    i["semantic_projection"]["bytes"] = True
                with self.assertRaises(ValueError):
                    S.make_selectors(*inputs(i, c, p))

    def test06_duplicate_json_keys_and_malformed_exact_rows_refuse(self):
        with self.assertRaisesRegex(ValueError, "DUPLICATE_JSON_KEY"):
            S.strict(b'{"x":1,"x":2}')
        with self.assertRaisesRegex(ValueError, "NONFINITE_JSON_CONSTANT"):
            S.strict(b'{"x":NaN}')
        for mutation in ("extra", "boolean_index", "string_offset", "extra_pin"):
            with self.subTest(mutation=mutation):
                i, c, p = fixture()
                row = i["eligible_rows"][0]
                if mutation == "extra":
                    row["unexpected"] = None
                elif mutation == "boolean_index":
                    row["index"] = False
                elif mutation == "string_offset":
                    row["offset"] = "10"
                else:
                    row["before"]["extra"] = 0
                with self.assertRaises(ValueError):
                    S.make_selectors(*inputs(i, c, p))

    def test07_duplicate_or_reordered_physical_rows_refuse(self):
        for mutation in ("duplicate", "reordered", "outside_source"):
            with self.subTest(mutation=mutation):
                i, c, p = fixture()
                if mutation == "duplicate":
                    i["eligible_rows"][1]["collection"] = "moves"
                    i["eligible_rows"][1]["index"] = 0
                elif mutation == "reordered":
                    i["eligible_rows"].reverse()
                else:
                    i["eligible_rows"][-1]["offset"] = p["context"]["map_before"]["bytes"]
                with self.assertRaises(ValueError):
                    S.make_selectors(*inputs(i, c, p))

    def test08_failed_or_mutating_inspection_cannot_supply_selectors(self):
        for field, value in (("status", "FAILED"), ("map_written", True),
                             ("candidate_map_emitted", True), ("native_acceptance", True),
                             ("production_derivation_complete", True), ("remote_writes", True)):
            with self.subTest(field=field):
                i, c, p = fixture()
                c[field] = value
                with self.assertRaises(ValueError):
                    S.make_selectors(*inputs(i, c, p))

    def test09_empty_eligible_domain_refuses_without_invented_rows(self):
        i, c, p = fixture()
        i["eligible_rows"] = []
        with self.assertRaisesRegex(ValueError, "COMPLETE_NONEMPTY"):
            S.make_selectors(*inputs(i, c, p))

    def test10_inexact_counts_hashes_or_savings_refuse(self):
        for mutation in ("count", "digest", "aggregate", "row_saving", "negative_projection"):
            with self.subTest(mutation=mutation):
                i, c, p = fixture()
                if mutation == "count":
                    i["eligible_count"] = True
                elif mutation == "digest":
                    i["eligible_identity"]["git_blob"] = "0" * 40
                elif mutation == "aggregate":
                    i["eligible_total_saving"] += 1
                elif mutation == "row_saving":
                    i["eligible_rows"][0]["saving"] += 1
                    i["eligible_identity"] = S.identity(S.canonical(i["eligible_rows"]))
                    i["eligible_total_saving"] += 1
                else:
                    i["unformatted_result_bytes"] = 1
                with self.assertRaises(ValueError):
                    S.make_selectors(*inputs(i, c, p, refresh_rows=False))

    def test11_real_file_reads_new_outputs_and_symlink_overwrite_refusals(self):
        with tempfile.TemporaryDirectory(prefix="format-selector-cases-") as name:
            root = Path(name)
            original = root / "input.json"
            original.write_bytes(b'{"exact":"original"}\n')
            before = original.read_bytes()
            self.assertEqual(S.read(original), before)
            output = root / "new.json"
            S.write_new(output, before)
            self.assertEqual(output.read_bytes(), before)
            with self.assertRaises(FileExistsError):
                S.write_new(output, b"changed")
            link = root / "link.json"
            link.symlink_to(original)
            with self.assertRaises(ValueError):
                S.read(link)
            with self.assertRaises(FileExistsError):
                S.write_new(link, b"changed")
            self.assertEqual(original.read_bytes(), before)
            self.assertEqual(output.read_bytes(), before)

    def test12_over_cap_projection_stays_reported_without_authority(self):
        i, c, p = fixture()
        i["unformatted_result_bytes"] = S.MAX_FILE + i["eligible_total_saving"] + 1
        _, raw = S.make_selectors(*inputs(i, c, p))
        receipt = json.loads(raw)
        self.assertEqual(receipt["maximum_manifest_bytes"], 100663296)
        self.assertEqual(receipt["projected_result_bytes"], 100663297)
        self.assertIs(receipt["projected_within_cap"], False)
        self.assertIsNone(receipt["Root_review"])
        self.assertIsNone(receipt["production_activation"])


if __name__ == "__main__":
    unittest.main()

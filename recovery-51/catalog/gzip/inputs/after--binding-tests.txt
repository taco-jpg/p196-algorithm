"""Owned, offline cases for public manifest reconciliation and family binding.

All repositories and payloads below are temporary fixtures. These tests invoke
the unchanged public preservation primitives; no original network or native
verification is requested.
"""
import copy
import base64
import contextlib
import gzip
import json
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import public_manifest_rebind_core as C
import public_manifest_binding_cli as CLI
import public_generated_manifest_binding as G
import maintenance_preservation_edits as L
import maintenance_preservation_map as B
import maintenance_history_accounting as A
import physical_migration as P
import checkpoint_history as CH
import origin_predecessor_core as O

INSPECTED = "869a38e8edb46b7d79802296fa0acb639d7a11a6"
NEXT = "a" * 40


def tuple_for(body, mode="100644"):
    return {"mode": mode, "type": "blob", "git_blob": L.ident(body)["git_blob"],
            "bytes": len(body)}


def row_blob(row, collection):
    return row["blob"] if collection == "new_files" else row["new_blob"]


def fixture():
    originals = {"old/moved.txt": b"line=1\npayload\n", "same.txt": b"same\n",
                 "retire.txt": b"retired\n", "new-edit.txt": b"before\n"}
    previous = b"line=2\npayload\n"
    current = {
        "subject/moved.txt": b"line=3\npayload\n", "same.txt": originals["same.txt"],
        "archive/retired.txt": originals["retire.txt"], "new-edit.txt": b"after\n",
        "reference.txt": b"new note\n", "research/new.json": b'{"found":true}\n',
    }
    original = originals["old/moved.txt"]
    move = {"old_path": "old/moved.txt", "new_path": "subject/moved.txt",
            "old_blob": L.ident(original)["git_blob"],
            "new_blob": L.ident(previous)["git_blob"],
            "old_mode": "100644", "new_mode": "100644",
            "old_bytes": len(original), "new_bytes": len(previous),
            "new_sha256": L.ident(previous)["sha256"], "reason": "Fixture move",
            "historical_annotation": {"retained": True}}
    edit = {"path": "subject/moved.txt", "old_blob": move["old_blob"],
            "new_blob": move["new_blob"], "content_edits": A.exact_text_hunks(original, previous),
            "old_bytes": len(original), "new_bytes": len(previous),
            "new_sha256": L.ident(previous)["sha256"], "reason": "Fixture prior edit"}
    prior_addition = b"old note\n"
    addition = {"path": "reference.txt", "blob": L.ident(prior_addition)["git_blob"],
                "mode": "100644", "bytes": len(prior_addition),
                "sha256": L.ident(prior_addition)["sha256"], "reason": "Fixture addition"}
    document = {"schema_version": 1, "base_commit": C.BASE_COMMIT,
                "preview": True, "unrelated_history": {"verdict": "UNVERIFIED"},
                "moves": [move], "edits": [edit], "new_files": [addition]}
    result = {
        "document": document, "originals": originals, "bodies": current,
        "prior_additions": {L.ident(prior_addition)["git_blob"]: prior_addition},
        "extensions": [],
        "baseline_anomalies": [
            {"old_path": "retire.txt", "current_path": "retire.txt"},
            {"old_path": "new-edit.txt", "current_path": "new-edit.txt"},
        ],
        "baseline": {p: tuple_for(b) for p, b in originals.items()},
    }
    refresh(result)
    result["relocations"] = [{
        "old_path": "retire.txt", "previous_path": "retire.txt",
        "new_path": "archive/retired.txt",
        "baseline": result["baseline"]["retire.txt"],
        "current": result["inspected"]["archive/retired.txt"],
    }]
    return result


def refresh(f, selected=None):
    raw = L.enc(f["document"])
    f["raw"] = raw
    f["inspected"] = {p: tuple_for(b) for p, b in f["bodies"].items()}
    f["inspected"][C.MAP_PATH] = tuple_for(raw)
    f["current"] = copy.deepcopy(f["inspected"])
    chosen = selected if selected is not None else [("moves", 0), ("edits", 0), ("new_files", 0)]
    f["diagnostics"] = []
    for collection, index in chosen:
        row = f["document"][collection][index]
        destination = row["new_path"] if collection == "moves" else row["path"]
        old = None if collection == "new_files" else "old/moved.txt"
        f["diagnostics"].append({
            "collection": collection, "index": index, "row_identity": L.ident(L.render_row(row)),
            "current_path": destination, "original_path": old,
            "expected_current": {"git_blob": row_blob(row, collection)},
            "actual_current": copy.deepcopy(f["inspected"].get(destination)),
        })
    old_owners = {"subject/moved.txt", "same.txt", "retire.txt", "new-edit.txt"}
    known_additions = {r["path"] for r in f["document"]["new_files"]}
    unowned = [{"path": p, **f["inspected"][p]} for p in sorted(f["inspected"])
               if p not in old_owners and p not in known_additions and p != C.MAP_PATH]
    f["context"] = {
        "map_before": L.ident(raw), "inspected_commit": INSPECTED, "target_commit": INSPECTED,
        "original_row_counts": {k: len(f["document"][k]) for k in C.COLLECTIONS},
        "observed_undeclared_count": len(unowned),
        "observed_undeclared_identity": L.ident(L.enc(unowned)),
    }


def run(f):
    blobs = {L.ident(b)["git_blob"]: b for b in f["originals"].values()}
    records = []

    def emit(kind, path, original, prior, final, proof):
        records.append({"kind": kind, "path": path, "original": original,
                        "prior": prior, "final": final, "proof": proof})
        return {"index": len(records) - 1, "kind": kind, "path": path,
                "proof": L.ident(L.enc(proof))}

    with patch.object(subprocess, "run", side_effect=AssertionError("No subprocess")), \
         patch.object(subprocess, "check_output", side_effect=AssertionError("No subprocess")):
        result = C.derive(
            f["raw"], f["baseline"], f["inspected"], f["current"], f["context"],
            f["diagnostics"], f["baseline_anomalies"], f["relocations"], f["extensions"],
            blobs.__getitem__, f["bodies"].__getitem__, f["prior_additions"].__getitem__,
            B, L, P, A, emit)
    result["owned_payload_records"] = records
    return result


def inverse(after, evidence):
    parts, cursor = [], 0
    for s in evidence["inverse"]:
        position, before, old = s["offset"], s["before"].encode(), s["after"].encode()
        if after[position:position + len(before)] != before:
            raise AssertionError("Inverse preimage")
        parts.extend((after[cursor:position], old))
        cursor = position + len(before)
    return b"".join(parts + [after[cursor:]])


def generated_fixture(family):
    f = fixture()
    raw = run(f)["map"]
    document = json.loads(raw)
    baseline, originals = copy.deepcopy(f["baseline"]), dict(f["originals"])
    priors, finals = {}, {}
    fields = ["path", "kind", "entry_type", "bytes", "sha256", "evidence_status"]
    for name in G.FAMILIES[family]:
        if name == G.CSV_PATH:
            old = (",".join(fields) + "\n" + C.MAP_PATH
                   + ",generated-input-binding,generated-input-binding,1,,migration-input-binding-metadata\n").encode()
            new = old
        elif name == G.COMPRESSED:
            old, new = b"\x1f\x8bfixture-old", b"\x1f\x8bfixture-new"
        else:
            old, new = b"old generated\n", b"new generated\n"
        priors[name] = {"body": old, "mode": "100644"}
        finals[name] = new
        if family == "catalog":
            baseline[name], originals[name] = tuple_for(old), old
        else:
            document["new_files"].append({
                "path": name, "blob": L.ident(old)["git_blob"], "mode": "100644",
                "bytes": len(old), "sha256": L.ident(old)["sha256"],
                "reason": "Fixture generated owner"})
    raw = L.enc(document)
    lookup = {L.ident(b)["git_blob"]: b for b in originals.values()}
    state = G.capture(raw, baseline, family, priors, f["context"],
                      lookup.__getitem__, C, B, L, P, A)
    generator = ("FILE_FIELDS = " + repr(fields) + "\n").encode()
    return state, finals, generator


class PublicManifestCases(unittest.TestCase):
    def refuses(self, f, match=None):
        with self.assertRaisesRegex((ValueError, UnicodeError, KeyError),
                                    match or "."):
            run(f)

    def test01_exact_initial_accounting(self):
        f = fixture()
        result = run(f)
        self.assertEqual(result["counts"], {"moves": 2, "edits": 2, "new_files": 2})
        self.assertEqual(result["current_file_count"], 7)
        self.assertEqual(result["new_declarations"], 1)
        self.assertEqual(len(result["selected_discrepancy_closure"]), 3)

    def test02_unchanged_public_validator_restores_every_original(self):
        f = fixture()
        result = run(f)
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            for name, body in {**f["bodies"], C.MAP_PATH: result["map"]}.items():
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(body)
                path.chmod(0o644)
            migration = P.PhysicalMigration(root, json.loads(result["map"]))
            migration._baseline = {p: (r["git_blob"], r["mode"], r["type"])
                                   for p, r in f["baseline"].items()}
            with patch.object(subprocess, "run", side_effect=AssertionError("No Git execution")):
                self.assertEqual(migration.validate(), [])
                for name, original in f["originals"].items():
                    self.assertEqual(migration.read_before(name), original)

    def test03_complete_map_inverse(self):
        f = fixture()
        result = run(f)
        self.assertEqual(inverse(result["map"], result["map_evidence"]), f["raw"])

    def test04_historical_headers_are_literal(self):
        f = fixture()
        result = json.loads(run(f)["map"])
        self.assertTrue(result["preview"])
        self.assertEqual(result["unrelated_history"], f["document"]["unrelated_history"])
        self.assertEqual(result["moves"][0]["historical_annotation"], {"retained": True})

    def test05_wrong_map_identity_refused(self):
        f = fixture()
        f["context"]["map_before"]["bytes"] += 1
        self.refuses(f, "Fixed original manifest identity")

    def test06_wrong_baseline_blob_refused(self):
        f = fixture()
        f["baseline"]["old/moved.txt"]["git_blob"] = "b" * 40
        self.refuses(f, "Move baseline")

    def test07_executable_mode_change_refused(self):
        f = fixture()
        f["inspected"]["same.txt"]["mode"] = "100755"
        f["current"]["same.txt"]["mode"] = "100755"
        self.refuses(f, "Current baseline owner")

    def test08_corrupt_existing_hunk_refused(self):
        f = fixture()
        f["document"]["edits"][0]["content_edits"][0]["old"] = "wrong\n"
        refresh(f)
        self.refuses(f, "Invalid exact forward hunk")

    def test09_removed_existing_hunk_refused(self):
        f = fixture()
        del f["document"]["edits"][0]["content_edits"]
        refresh(f)
        self.refuses(f, "explicit existing inverse")

    def test10_unselected_current_change_refused(self):
        f = fixture()
        f["bodies"]["same.txt"] = b"unselected\n"
        refresh(f)
        self.refuses(f, "Undeclared baseline update")

    def test11_wrong_diagnostic_row_identity_refused(self):
        f = fixture()
        f["diagnostics"][0]["row_identity"]["bytes"] += 1
        self.refuses(f, "Exact selected diagnostic row")

    def test12_wrong_actual_diagnostic_tuple_refused(self):
        f = fixture()
        f["diagnostics"][0]["actual_current"]["bytes"] += 1
        self.refuses(f, "Observed current diagnostic tuple")

    def test13_unsafe_path_refused(self):
        f = fixture()
        f["baseline"]["../escape"] = f["baseline"].pop("same.txt")
        self.refuses(f, "Unsafe repository path")

    def test14_missing_original_owner_refused(self):
        f = fixture()
        del f["current"]["same.txt"]
        self.refuses(f, "Complete public extension tree mismatch")

    def test15_wrong_prior_addition_payload_refused(self):
        f = fixture()
        blob = f["document"]["new_files"][0]["blob"]
        f["prior_additions"][blob] = b"wrong"
        self.refuses(f, "Exact whole predecessor addition")

    def test16_explicit_additive_extension(self):
        f = fixture()
        f["bodies"]["research/later.txt"] = b"later\n"
        entry = tuple_for(f["bodies"]["research/later.txt"])
        f["current"]["research/later.txt"] = entry
        f["extensions"] = [{"source_commit": INSPECTED, "target_commit": NEXT,
                            "operations": [{"operation": "A", "path": "research/later.txt",
                                            "before": None, "after": entry}]}]
        f["context"]["target_commit"] = NEXT
        result = run(f)
        self.assertEqual(result["new_declarations"], 2)
        self.assertEqual(result["current_file_count"], 8)

    def test17_explicit_metadata_extension(self):
        f = fixture()
        before = copy.deepcopy(f["current"]["reference.txt"])
        f["bodies"]["reference.txt"] = b"later note\n"
        after = tuple_for(f["bodies"]["reference.txt"])
        f["current"]["reference.txt"] = after
        f["extensions"] = [{"source_commit": INSPECTED, "target_commit": NEXT,
                            "operations": [{"operation": "M", "path": "reference.txt",
                                            "before": before, "after": after}]}]
        f["context"]["target_commit"] = NEXT
        self.assertEqual(len(run(f)["extension_versions"]), 1)

    def test18_undeclared_extension_refused(self):
        f = fixture()
        f["current"]["research/later.txt"] = tuple_for(b"later")
        self.refuses(f, "Complete public extension tree mismatch")

    def test19_extension_deletion_refused(self):
        f = fixture()
        f["extensions"] = [{"source_commit": INSPECTED, "target_commit": NEXT,
                            "operations": [{"operation": "D", "path": "same.txt",
                                            "before": f["current"]["same.txt"], "after": None}]}]
        f["context"]["target_commit"] = NEXT
        self.refuses(f, "No implicit public deletion")

    def test20_duplicate_extension_path_refused(self):
        f = fixture()
        entry = tuple_for(b"later")
        op = {"operation": "A", "path": "research/later.txt", "before": None, "after": entry}
        f["current"]["research/later.txt"] = entry
        f["extensions"] = [{"source_commit": INSPECTED, "target_commit": NEXT,
                            "operations": [op, copy.deepcopy(op)]}]
        f["context"]["target_commit"] = NEXT
        self.refuses(f, "Duplicate/self-map extension")

    def test21_wrong_extension_preimage_refused(self):
        f = fixture()
        f["extensions"] = [{"source_commit": INSPECTED, "target_commit": NEXT,
                            "operations": [{"operation": "M", "path": "reference.txt",
                                            "before": tuple_for(b"wrong"),
                                            "after": tuple_for(b"other")}]}]
        f["context"]["target_commit"] = NEXT
        self.refuses(f, "Extension modification preimage")

    def test22_unchanged_production_cap_and_bounded_refusal_model(self):
        f = fixture()
        self.assertEqual(C.MAX_MANIFEST_BYTES, 100663296)
        with patch.object(C, "MAX_MANIFEST_BYTES", len(f["raw"]) - 1):
            self.refuses(f, "Original map exceeds unchanged bound")
        self.assertEqual(C.MAX_MANIFEST_BYTES, 100663296)

    def test23_duplicate_diagnostic_selector_refused(self):
        f = fixture()
        f["diagnostics"].append(copy.deepcopy(f["diagnostics"][0]))
        self.refuses(f, "Duplicate diagnostic row")

    def test24_existing_addition_mode_change_refused(self):
        f = fixture()
        f["inspected"]["reference.txt"]["mode"] = "100755"
        f["current"]["reference.txt"]["mode"] = "100755"
        f["diagnostics"][2]["actual_current"]["mode"] = "100755"
        self.refuses(f, "Existing addition missing or mode changed")

    def test25_changed_target_without_complete_extension_refused(self):
        f = fixture()
        f["context"]["target_commit"] = NEXT
        self.refuses(f, "different target requires explicit extension")

    def test26_unchanged_relocated_payload_is_not_rewritten(self):
        f = fixture()
        result = run(f)
        row = next(r for r in result["owned_payload_records"] if r["path"] == "retire.txt")
        self.assertEqual(row["original"], row["prior"])
        self.assertEqual(row["prior"], row["final"])
        self.assertEqual(row["proof"]["original_to_current"], [])

    def test27_corrupt_complete_undeclared_census_refused(self):
        f = fixture()
        f["context"]["observed_undeclared_identity"]["sha256"] = "0" * 64
        self.refuses(f, "Complete original undeclared census")

    def test28_wrong_relocation_destination_refused(self):
        f = fixture()
        f["relocations"][0]["new_path"] = "archive/absent.txt"
        self.refuses(f, "Existing exact relocated destination")

    def test29_reference_family_exact_three_outputs(self):
        state, finals, generator = generated_fixture("references")
        result = G.close_family(state, finals, generator, C, B, L, P, A)
        self.assertEqual(len(result["after_output_pins"]), 3)
        self.assertEqual(inverse(result["map"], result["map_evidence"]), state["map"])

    def test30_generated_family_extra_output_refused(self):
        state, finals, generator = generated_fixture("references")
        finals["unexpected.txt"] = b"bad\n"
        with self.assertRaisesRegex(ValueError, "Exact complete generated"):
            G.close_family(state, finals, generator, C, B, L, P, A)

    def test31_generated_family_missing_output_refused(self):
        state, finals, generator = generated_fixture("references")
        del finals[G.REFERENCES[0]]
        with self.assertRaisesRegex(ValueError, "Exact complete generated"):
            G.close_family(state, finals, generator, C, B, L, P, A)

    def test32_unchanged_generated_family_keeps_map_exact(self):
        state, finals, generator = generated_fixture("references")
        priors = {s["path"]: s["prior"] for s in state["sources"]}
        result = G.close_family(state, priors, generator, C, B, L, P, A)
        self.assertEqual(result["map"], state["map"])

    def test33_checkpoint_family_exact_two_outputs(self):
        state, finals, generator = generated_fixture("checkpoints")
        result = G.close_family(state, finals, generator, C, B, L, P, A)
        self.assertEqual(len(result["after_output_pins"]), 2)

    def test34_catalog_exact_map_size_fixed_point(self):
        state, finals, generator = generated_fixture("catalog")
        result = G.close_family(state, finals, generator, C, B, L, P, A)
        size, _, _, _ = A.csv_size_cell(result["finals"][G.CSV_PATH],
                                        A.fields_from_generator(generator), C.MAP_PATH)
        self.assertEqual(size, len(result["map"]))
        self.assertLessEqual(len(result["size_corrections"]), 3)

    def test35_catalog_correction_preserves_other_thirteen_outputs(self):
        state, finals, generator = generated_fixture("catalog")
        result = G.close_family(state, finals, generator, C, B, L, P, A)
        for path in G.CATALOG:
            if path != G.CSV_PATH:
                self.assertEqual(result["finals"][path], finals[path])

    def test36_catalog_preserves_complete_map_inverse(self):
        state, finals, generator = generated_fixture("catalog")
        result = G.close_family(state, finals, generator, C, B, L, P, A)
        self.assertEqual(inverse(result["map"], result["map_evidence"]), state["map"])

    def test37_changed_csv_classification_refused(self):
        state, finals, generator = generated_fixture("catalog")
        finals[G.CSV_PATH] = finals[G.CSV_PATH].replace(b"generated-input-binding", b"other")
        with self.assertRaisesRegex(ValueError, "Map CSV classification"):
            G.close_family(state, finals, generator, C, B, L, P, A)

    def test38_changed_csv_hash_exclusion_refused(self):
        state, finals, generator = generated_fixture("catalog")
        finals[G.CSV_PATH] = finals[G.CSV_PATH].replace(
            b",1,,migration-input-binding-metadata", b",1,hash,migration-input-binding-metadata")
        with self.assertRaisesRegex(ValueError, "Map SHA exclusion"):
            G.close_family(state, finals, generator, C, B, L, P, A)

    def test39_whole_binary_generated_inverse_is_explicit(self):
        state, finals, generator = generated_fixture("catalog")
        result = G.close_family(state, finals, generator, C, B, L, P, A)
        selected = next(x for x in result["payload_patches"] if x["path"] == G.COMPRESSED)
        self.assertTrue(selected["original_to_current"]["inverse_exact"])
        self.assertTrue(selected["prior_to_current"]["forward_exact"])

    def test40_no_commands_in_generated_binder(self):
        state, finals, generator = generated_fixture("references")
        with patch.object(subprocess, "run", side_effect=AssertionError("No commands")), \
             patch.object(subprocess, "check_output", side_effect=AssertionError("No commands")):
            result = G.close_family(state, finals, generator, C, B, L, P, A)
        self.assertFalse(result["native_acceptance"])
        self.assertIsNone(result["public_validator_result"])

    def test41_metadata_only_baseline_size_is_repaired(self):
        f = fixture()
        f["bodies"]["subject/moved.txt"] = b"line=2\npayload\n"
        f["document"]["moves"][0]["new_bytes"] = 123
        refresh(f)
        result = json.loads(run(f)["map"])
        self.assertEqual(result["moves"][0]["new_bytes"], len(f["bodies"]["subject/moved.txt"]))

    def test42_metadata_only_baseline_sha_is_repaired(self):
        f = fixture()
        f["bodies"]["subject/moved.txt"] = b"line=2\npayload\n"
        f["document"]["moves"][0]["new_sha256"] = "0" * 64
        refresh(f)
        result = json.loads(run(f)["map"])
        self.assertEqual(result["moves"][0]["new_sha256"],
                         L.ident(f["bodies"]["subject/moved.txt"])["sha256"])

    def test43_metadata_only_addition_is_repaired(self):
        f = fixture()
        f["bodies"]["reference.txt"] = b"old note\n"
        f["document"]["new_files"][0]["bytes"] = 123
        f["document"]["new_files"][0]["sha256"] = "0" * 64
        refresh(f)
        result = json.loads(run(f)["map"])
        self.assertEqual(result["new_files"][0]["bytes"], len(b"old note\n"))
        self.assertEqual(result["new_files"][0]["sha256"], L.ident(b"old note\n")["sha256"])

    def test44_every_selected_row_has_exact_after_payload_closure(self):
        f = fixture()
        result = run(f)
        closure = result["selected_discrepancy_closure"]
        self.assertEqual({(r["collection"], r["index"]) for r in closure},
                         {(r["collection"], r["index"]) for r in f["diagnostics"]})
        for row in closure:
            self.assertTrue(row["resolved"])
            self.assertEqual(row["current"], L.ident(f["bodies"][row["current_path"]]))


class EvidenceTransportTests(unittest.TestCase):
    def test45_small_json_retains_the_exact_existing_file_format(self):
        with tempfile.TemporaryDirectory() as tmp:
            evidence = CLI.Evidence(Path(tmp) / "evidence", Path(tmp) / "repository")
            value = {"small": [1, 2], "qualified": False}
            saved = evidence.large_json("proof.json", value)
            raw = (evidence.root / "proof.json").read_bytes()
            self.assertEqual(raw, CLI.encode(value))
            self.assertEqual(saved, {"file": "proof.json", "identity": CLI.identity(raw),
                                     "mode": "100644"})
            self.assertEqual(evidence.rows, [saved])

    def test46_large_unicode_proof_has_an_exact_complete_part_inverse(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(CLI, "MAX_BLOB", 4096):
            evidence = CLI.Evidence(Path(tmp) / "evidence", Path(tmp) / "repository")
            value = {"proof": "\u03bb" * 6000, "rows": list(range(100))}
            raw = CLI.encode(value)
            evidence.large_json("proof.json", value)
            index = json.loads((evidence.root / "proof.json").read_bytes())
            self.assertEqual(index["schema"], CLI.SCHEMA + ".multipart-json")
            self.assertEqual(index["original_name"], "proof.json")
            self.assertTrue(index["complete_byte_inverse"])
            offset, pieces = 0, []
            for part in index["parts"]:
                body = (evidence.root / part["file"]).read_bytes()
                self.assertLessEqual(len(body), 4096)
                self.assertEqual(part["offset"], offset)
                self.assertEqual(CLI.identity(body), part["identity"])
                offset += len(body)
                pieces.append(body)
            reconstructed = b"".join(pieces)
            self.assertEqual(reconstructed, raw)
            self.assertEqual(json.loads(reconstructed), value)
            self.assertEqual(CLI.identity(reconstructed), index["whole"])
            self.assertEqual(evidence.bytes, sum(r["identity"]["bytes"] for r in evidence.rows))
            self.assertGreater(len(index["parts"]), 1)

    def test47_corrupted_written_part_is_refused_before_index_publication(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(CLI, "MAX_BLOB", 4096):
            evidence = CLI.Evidence(Path(tmp) / "evidence", Path(tmp) / "repository")
            original_write = evidence.write

            def corrupt_first(name, body):
                saved = original_write(name, body)
                if name.endswith(".parts/0000.bin"):
                    path = evidence.root / name
                    changed = bytearray(path.read_bytes())
                    changed[-1] ^= 1
                    path.write_bytes(changed)
                return saved

            with patch.object(evidence, "write", side_effect=corrupt_first):
                with self.assertRaisesRegex(ValueError, "Multipart evidence part readback"):
                    evidence.large_json("proof.json", {"proof": "x" * 9000})
            self.assertFalse((evidence.root / "proof.json").exists())
            self.assertTrue((evidence.root / "proof.json.parts/0000.bin").is_file())

    def test48_index_and_parts_share_the_unchanged_total_evidence_budget(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(CLI, "MAX_BLOB", 4096):
            evidence = CLI.Evidence(Path(tmp) / "evidence", Path(tmp) / "repository")
            evidence.write("existing.bin", b"saved")
            prior_rows, prior_bytes = list(evidence.rows), evidence.bytes
            value = {"proof": "x" * 9000}
            with patch.object(CLI, "MAX_EVIDENCE", prior_bytes + len(CLI.encode(value)) + 1):
                with self.assertRaisesRegex(ValueError, "Multipart evidence total including index"):
                    evidence.large_json("proof.json", value)
            self.assertEqual(evidence.rows, prior_rows)
            self.assertEqual(evidence.bytes, prior_bytes)
            self.assertEqual(sorted(p.name for p in evidence.root.iterdir()), ["existing.bin"])

    def test49_unsafe_proof_destination_is_refused_without_writes(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(CLI, "MAX_BLOB", 4096):
            evidence = CLI.Evidence(Path(tmp) / "evidence", Path(tmp) / "repository")
            with self.assertRaisesRegex(ValueError, "Safe relative path"):
                evidence.large_json("../outside.json", {"proof": "x" * 9000})
            self.assertEqual(evidence.rows, [])
            self.assertEqual(evidence.bytes, 0)
            self.assertFalse((Path(tmp) / "outside.json").exists())

    def test50_existing_evidence_is_never_overwritten(self):
        with tempfile.TemporaryDirectory() as tmp:
            evidence = CLI.Evidence(Path(tmp) / "evidence", Path(tmp) / "repository")
            value = {"original": True}
            evidence.json("proof.json", value)
            with self.assertRaises(FileExistsError):
                evidence.large_json("proof.json", {"replacement": True})
            self.assertEqual((evidence.root / "proof.json").read_bytes(), CLI.encode(value))
            self.assertEqual(len(evidence.rows), 1)

    def test51_exact_file_bound_and_first_oversize_byte_preserve_both_proofs(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(CLI, "MAX_BLOB", 4096):
            evidence = CLI.Evidence(Path(tmp) / "evidence", Path(tmp) / "repository")
            overhead = len(CLI.encode({"proof": ""}))
            exact = {"proof": "x" * (4096 - overhead)}
            overflow = {"proof": exact["proof"] + "x"}
            self.assertEqual(len(CLI.encode(exact)), 4096)
            self.assertEqual(len(CLI.encode(overflow)), 4097)
            evidence.large_json("exact.json", exact)
            evidence.large_json("overflow.json", overflow)
            self.assertEqual((evidence.root / "exact.json").read_bytes(), CLI.encode(exact))
            index = json.loads((evidence.root / "overflow.json").read_bytes())
            self.assertEqual(len(index["parts"]), 2)
            restored = b"".join((evidence.root / p["file"]).read_bytes() for p in index["parts"])
            self.assertEqual(restored, CLI.encode(overflow))
            self.assertEqual(CLI.identity(restored), index["whole"])


class LiteralRelocationTests(unittest.TestCase):
    @staticmethod
    def select(f, source="research/new.json", destination="research/digit-carry/new.json"):
        entry = copy.deepcopy(f["current"][source])
        body = f["bodies"].pop(source)
        del f["current"][source]
        f["bodies"][destination] = body
        f["current"][destination] = copy.deepcopy(entry)
        operation = {"operation": "R", "path": source, "destination": destination,
                     "before": copy.deepcopy(entry), "after": copy.deepcopy(entry)}
        f["extensions"] = [{"source_commit": INSPECTED, "target_commit": NEXT,
                            "operations": [operation]}]
        f["context"]["target_commit"] = NEXT
        return operation

    def test52_unowned_literal_relocation_preserves_complete_inverse(self):
        f = fixture()
        original = f["bodies"]["research/new.json"]
        operation = self.select(f)
        result = run(f)
        rows = {row["path"]: row for row in json.loads(result["map"])["new_files"]}
        self.assertNotIn(operation["path"], rows)
        self.assertEqual(rows[operation["destination"]]["blob"], L.ident(original)["git_blob"])
        self.assertEqual(result["extension_relocations"], [operation])
        self.assertEqual(inverse(result["map"], result["map_evidence"]), f["raw"])
        self.assertEqual(result["current_file_count"], len(f["current"]))
        self.assertTrue(result["all_original_paths_owned"])
        self.assertTrue(result["all_current_paths_accounted"])

    def test53_added_then_relocated_body_is_accounted_once(self):
        f = fixture()
        old, new = "research/later.json", "research/digit-carry/later.json"
        body = b'{"unique_later_result":true}\n'
        entry = tuple_for(body)
        f["bodies"][old], f["current"][old] = body, copy.deepcopy(entry)
        operation = self.select(f, old, new)
        following = "b" * 40
        f["extensions"] = [
            {"source_commit": INSPECTED, "target_commit": NEXT,
             "operations": [{"operation": "A", "path": old, "before": None,
                             "after": copy.deepcopy(entry)}]},
            {"source_commit": NEXT, "target_commit": following,
             "operations": [operation]},
        ]
        f["context"]["target_commit"] = following
        result = run(f)
        rows = json.loads(result["map"])["new_files"]
        self.assertEqual(sum(row["path"] == new for row in rows), 1)
        self.assertFalse(any(row["path"] == old for row in rows))
        self.assertEqual(next(row for row in rows if row["path"] == new)["blob"],
                         L.ident(body)["git_blob"])
        self.assertEqual(result["new_declarations"], 2)
        self.assertEqual(inverse(result["map"], result["map_evidence"]), f["raw"])

    def test54_relocation_cannot_smuggle_changed_content(self):
        f = fixture()
        operation = self.select(f)
        operation["after"] = tuple_for(b"changed mathematics\n")
        f["current"][operation["destination"]] = copy.deepcopy(operation["after"])
        f["bodies"][operation["destination"]] = b"changed mathematics\n"
        with self.assertRaisesRegex(ValueError, "preserve the complete tuple"):
            run(f)

    def test55_relocation_cannot_change_executable_mode(self):
        f = fixture()
        operation = self.select(f)
        operation["after"]["mode"] = "100755"
        f["current"][operation["destination"]]["mode"] = "100755"
        with self.assertRaisesRegex(ValueError, "preserve the complete tuple"):
            run(f)

    def test56_relocation_requires_the_exact_existing_source(self):
        for change in ("wrong-body", "missing-source", "wrong-size"):
            with self.subTest(change=change):
                f = fixture()
                operation = self.select(f)
                if change == "wrong-body":
                    operation["before"] = tuple_for(b"different prior body")
                elif change == "missing-source":
                    operation["path"] = "research/not-present.json"
                else:
                    operation["before"]["bytes"] += 1
                with self.assertRaisesRegex(ValueError, "relocation preimage"):
                    run(f)

    def test57_relocation_cannot_overwrite_any_destination(self):
        f = fixture()
        operation = self.select(f)
        operation["destination"] = "same.txt"
        with self.assertRaisesRegex(ValueError, "relocation destination"):
            run(f)

    def test58_unsafe_self_map_and_duplicate_destinations_are_refused(self):
        for change in ("unsafe", "self", "map", "duplicate"):
            with self.subTest(change=change):
                f = fixture()
                operation = self.select(f)
                if change == "unsafe":
                    operation["destination"] = "../outside.json"
                    expected = "Unsafe repository path"
                elif change == "self":
                    operation["destination"] = operation["path"]
                    expected = "relocation destination"
                elif change == "map":
                    operation["destination"] = C.MAP_PATH
                    expected = "relocation destination"
                else:
                    duplicate = {"operation": "A", "path": operation["destination"],
                                 "before": None, "after": copy.deepcopy(operation["after"])}
                    f["extensions"][0]["operations"].append(duplicate)
                    expected = "Duplicate/self-map extension"
                with self.assertRaisesRegex(ValueError, expected):
                    run(f)

    def test59_original_owner_cannot_be_implicitly_relocated(self):
        f = fixture()
        self.select(f, "same.txt", "research/digit-carry/same.txt")
        with self.assertRaisesRegex(ValueError, "Declared owner relocation"):
            run(f)

    def test60_existing_declared_addition_cannot_be_implicitly_relocated(self):
        f = fixture()
        self.select(f, "reference.txt", "research/digit-carry/reference.txt")
        with self.assertRaisesRegex(ValueError, "Declared owner relocation"):
            run(f)

    def test61_authoritative_map_contains_the_exact_prior_location(self):
        f = fixture()
        operation = self.select(f)
        result = run(f)
        row = next(r for r in json.loads(result["map"])["new_files"]
                   if r["path"] == operation["destination"])
        self.assertEqual(row["path_relocations"], [{
            "old_path": operation["path"], "new_path": operation["destination"],
            "source_commit": INSPECTED, "target_commit": NEXT,
            "mode": operation["before"]["mode"], "bytes": operation["before"]["bytes"],
            "git_blob": operation["before"]["git_blob"]}])
        self.assertIn(operation["path"].encode(), result["map"])
        self.assertEqual(inverse(result["map"], result["map_evidence"]), f["raw"])

    def test62_chained_literal_relocations_preserve_all_old_locations(self):
        f = fixture()
        first = self.select(f)
        middle, final = first["destination"], "research/digit-carry/final.json"
        entry = copy.deepcopy(f["current"].pop(middle))
        f["current"][final] = copy.deepcopy(entry)
        f["bodies"][final] = f["bodies"].pop(middle)
        following = "b" * 40
        second = {"operation": "R", "path": middle, "destination": final,
                  "before": copy.deepcopy(entry), "after": copy.deepcopy(entry)}
        f["extensions"].append({"source_commit": NEXT, "target_commit": following,
                                "operations": [second]})
        f["context"]["target_commit"] = following
        result = run(f)
        rows = json.loads(result["map"])["new_files"]
        row = next(r for r in rows if r["path"] == final)
        self.assertEqual([r["old_path"] for r in row["path_relocations"]],
                         [first["path"], middle])
        self.assertEqual([r["new_path"] for r in row["path_relocations"]],
                         [middle, final])
        self.assertEqual([r["source_commit"] for r in row["path_relocations"]],
                         [INSPECTED, NEXT])
        self.assertEqual([r["target_commit"] for r in row["path_relocations"]],
                         [NEXT, following])
        self.assertTrue(all(r["git_blob"] == entry["git_blob"] for r in row["path_relocations"]))
        self.assertFalse(any(r["path"] in (first["path"], middle) for r in rows))
        self.assertEqual(result["extension_relocations"], [first, second])
        self.assertEqual(inverse(result["map"], result["map_evidence"]), f["raw"])



class ReviewedBaselineRelocationTests(unittest.TestCase):
    @staticmethod
    def approve(f, original, operation, source=INSPECTED, target=NEXT):
        request = {"original_path": original, "source_commit": source,
                   "target_commit": target, "relocation": copy.deepcopy(operation)}
        f["context"].setdefault("baseline_extension_relocations", []).append(request)
        return request

    def validate_originals(self, f, result):
        self.assertEqual(inverse(result["map"], result["map_evidence"]), f["raw"])
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            for name, body in {**f["bodies"], C.MAP_PATH: result["map"]}.items():
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(body)
                path.chmod(0o644)
            migration = P.PhysicalMigration(root, json.loads(result["map"]))
            migration._baseline = {p: (r["git_blob"], r["mode"], r["type"])
                                   for p, r in f["baseline"].items()}
            with patch.object(subprocess, "run", side_effect=AssertionError("No Git execution")):
                self.assertEqual(migration.validate(), [])
                for name, original in f["originals"].items():
                    self.assertEqual(migration.read_before(name), original)

    def test63_explicit_baseline_move_keeps_original_bytes_and_ownership(self):
        f = fixture()
        operation = LiteralRelocationTests.select(f, "same.txt", "research/foundations/same.txt")
        self.approve(f, "same.txt", operation)
        result = run(f)
        document = json.loads(result["map"])
        row = next(r for r in document["moves"] if r["old_path"] == "same.txt")
        self.assertEqual(row["new_path"], operation["destination"])
        self.assertEqual(row["old_blob"], row["new_blob"])
        self.assertEqual(row["path_relocations"][0]["old_path"], "same.txt")
        self.assertFalse(any(r["path"] == operation["destination"] for r in document["new_files"]))
        self.validate_originals(f, result)

    def test64_existing_move_edit_and_authorship_survive_a_reviewed_move(self):
        f = fixture()
        before = copy.deepcopy(f["document"]["moves"][0])
        operation = LiteralRelocationTests.select(f, "subject/moved.txt", "research/foundations/moved.txt")
        self.approve(f, "old/moved.txt", operation)
        result = run(f)
        document = json.loads(result["map"])
        row = next(r for r in document["moves"] if r["old_path"] == "old/moved.txt")
        self.assertEqual(row["historical_annotation"], before["historical_annotation"])
        self.assertEqual(row["reason"], before["reason"])
        self.assertEqual(row["old_blob"], before["old_blob"])
        self.assertEqual(row["new_path"], operation["destination"])
        edit = next(r for r in document["edits"] if r["path"] == operation["destination"])
        self.assertEqual(P.restore_edits(f["bodies"][operation["destination"]],
                                        edit["content_edits"]), f["originals"]["old/moved.txt"])
        self.assertEqual(len(result["selected_discrepancy_closure"]), 3)
        self.validate_originals(f, result)

    def test65_chained_baseline_moves_require_both_exact_approvals(self):
        f = fixture()
        first = LiteralRelocationTests.select(f, "same.txt", "research/foundations/intermediate.txt")
        self.approve(f, "same.txt", first)
        middle, final, last = first["destination"], "research/foundations/final.txt", "b" * 40
        entry = f["current"].pop(middle)
        f["current"][final], f["bodies"][final] = copy.deepcopy(entry), f["bodies"].pop(middle)
        second = {"operation": "R", "path": middle, "destination": final,
                  "before": copy.deepcopy(entry), "after": copy.deepcopy(entry)}
        f["extensions"].append({"source_commit": NEXT, "target_commit": last, "operations": [second]})
        f["context"]["target_commit"] = last
        with self.assertRaisesRegex(ValueError, "Declared owner relocation"):
            run(f)
        self.approve(f, "same.txt", second, NEXT, last)
        result = run(f)
        row = next(r for r in json.loads(result["map"])["moves"] if r["old_path"] == "same.txt")
        self.assertEqual([(r["old_path"], r["new_path"]) for r in row["path_relocations"]],
                         [("same.txt", middle), (middle, final)])
        self.validate_originals(f, result)

    def test66_three_baseline_and_eighty_one_new_paths_accounted_exactly(self):
        f = fixture()
        for index in range(80):
            f["bodies"][f"research/later-{index}.json"] = ('{"ordinal":%d}\n' % index).encode()
        refresh(f)
        original_by_source = {"same.txt": "same.txt", "subject/moved.txt": "old/moved.txt",
                              "archive/retired.txt": "retire.txt"}
        sources = list(original_by_source) + ["research/new.json"] + [
            f"research/later-{index}.json" for index in range(80)]
        operations = []
        for index, source in enumerate(sources):
            destination = f"research/dynamics/retained-{index}.json"
            entry = f["current"].pop(source)
            f["current"][destination] = copy.deepcopy(entry)
            f["bodies"][destination] = f["bodies"].pop(source)
            operation = {"operation": "R", "path": source, "destination": destination,
                         "before": copy.deepcopy(entry), "after": copy.deepcopy(entry)}
            operations.append(operation)
            if source in original_by_source:
                self.approve(f, original_by_source[source], operation)
        f["extensions"] = [{"source_commit": INSPECTED, "target_commit": NEXT, "operations": operations}]
        f["context"]["target_commit"] = NEXT
        result = run(f)
        document = json.loads(result["map"])
        moved = {r["new_path"] for r in document["moves"]}
        added = {r["path"] for r in document["new_files"]}
        self.assertTrue({op["destination"] for op in operations[:3]} <= moved)
        self.assertTrue({op["destination"] for op in operations[3:]} <= added)
        self.assertFalse(moved & added)
        self.assertEqual(len(result["extension_relocations"]), 84)
        self.assertEqual(sum("path_relocations" in r for r in document["new_files"]), 81)
        self.assertEqual(result["current_file_count"], len(f["baseline"]) + len(added) + 1)
        self.validate_originals(f, result)

    def test67_changed_reviewed_selector_or_tuple_cannot_authorize_a_move(self):
        for change in ("owner", "source-commit", "target-commit", "before-size", "after-blob", "extra-field"):
            with self.subTest(change=change):
                f = fixture()
                op = LiteralRelocationTests.select(f, "same.txt", "research/foundations/same.txt")
                request = self.approve(f, "same.txt", op)
                if change == "owner":
                    request["original_path"] = "new-edit.txt"
                elif change == "source-commit":
                    request["source_commit"] = "c" * 40
                elif change == "target-commit":
                    request["target_commit"] = "d" * 40
                elif change == "before-size":
                    request["relocation"]["before"]["bytes"] += 1
                elif change == "after-blob":
                    request["relocation"]["after"]["git_blob"] = "e" * 40
                else:
                    request["unexpected"] = True
                with self.assertRaises(ValueError):
                    run(f)

    def test68_an_unowned_source_cannot_acquire_baseline_ownership(self):
        f = fixture()
        op = LiteralRelocationTests.select(f)
        self.approve(f, "same.txt", op)
        with self.assertRaisesRegex(ValueError, "does not own a baseline source"):
            run(f)

    def test69_existing_addition_still_cannot_use_baseline_authorization(self):
        f = fixture()
        op = LiteralRelocationTests.select(f, "reference.txt", "research/foundations/reference.txt")
        self.approve(f, "same.txt", op)
        with self.assertRaisesRegex(ValueError, "Declared owner relocation"):
            run(f)

    def test70_duplicate_and_unused_authorizations_are_rejected(self):
        f = fixture()
        op = LiteralRelocationTests.select(f, "same.txt", "research/foundations/same.txt")
        request = self.approve(f, "same.txt", op)
        f["context"]["baseline_extension_relocations"].append(copy.deepcopy(request))
        with self.assertRaisesRegex(ValueError, "Duplicate reviewed baseline relocation"):
            run(f)
        f["context"]["baseline_extension_relocations"].pop()
        unused = copy.deepcopy(request)
        unused["source_commit"], unused["target_commit"] = NEXT, "b" * 40
        f["context"]["baseline_extension_relocations"].append(unused)
        with self.assertRaisesRegex(ValueError, "Unmatched reviewed baseline relocation"):
            run(f)

    def test71_reviewed_relocation_does_not_bypass_tuple_or_complete_tree_checks(self):
        for change in ("content", "mode", "extra-file"):
            with self.subTest(change=change):
                f = fixture()
                op = LiteralRelocationTests.select(f, "same.txt", "research/foundations/same.txt")
                if change == "content":
                    op["after"] = tuple_for(b"changed source\n")
                    f["current"][op["destination"]] = copy.deepcopy(op["after"])
                    f["bodies"][op["destination"]] = b"changed source\n"
                elif change == "mode":
                    op["after"]["mode"] = "100755"
                    f["current"][op["destination"]]["mode"] = "100755"
                else:
                    f["current"]["research/unrecorded.txt"] = tuple_for(b"unrecorded\n")
                self.approve(f, "same.txt", op)
                with self.assertRaisesRegex(ValueError, "complete tuple|Complete public extension tree"):
                    run(f)

    def test72_existing_history_is_preserved_and_must_end_at_the_source(self):
        for endpoint in ("subject/moved.txt", "research/wrong.txt"):
            with self.subTest(endpoint=endpoint):
                f = fixture()
                history = [{"old_path": "research/prior-name.txt", "new_path": endpoint,
                            "source_commit": "c" * 40, "target_commit": "d" * 40,
                            "mode": "100644", "bytes": len(f["bodies"]["subject/moved.txt"]),
                            "git_blob": L.ident(f["bodies"]["subject/moved.txt"])["git_blob"]}]
                f["document"]["moves"][0]["path_relocations"] = copy.deepcopy(history)
                refresh(f)
                op = LiteralRelocationTests.select(f, "subject/moved.txt", "research/foundations/moved.txt")
                self.approve(f, "old/moved.txt", op)
                if endpoint != op["path"]:
                    with self.assertRaisesRegex(ValueError, "history predecessor"):
                        run(f)
                else:
                    result = run(f)
                    row = next(r for r in json.loads(result["map"])["moves"] if r["old_path"] == "old/moved.txt")
                    self.assertEqual(row["path_relocations"][:-1], history)
                    self.validate_originals(f, result)

    def test73_later_explicit_edit_preserves_original_baseline_and_move_tuple(self):
        f = fixture()
        op = LiteralRelocationTests.select(f, "same.txt", "research/foundations/same.txt")
        self.approve(f, "same.txt", op)
        destination, last = op["destination"], "b" * 40
        before = copy.deepcopy(f["current"][destination])
        f["bodies"][destination] = b"same\nreviewed annotation\n"
        after = tuple_for(f["bodies"][destination])
        f["current"][destination] = copy.deepcopy(after)
        f["extensions"].append({"source_commit": NEXT, "target_commit": last, "operations": [
            {"operation": "M", "path": destination, "before": before, "after": after}]})
        f["context"]["target_commit"] = last
        result = run(f)
        row = next(r for r in json.loads(result["map"])["moves"] if r["old_path"] == "same.txt")
        self.assertEqual(row["path_relocations"][0]["git_blob"], before["git_blob"])
        self.assertEqual(row["new_blob"], after["git_blob"])
        self.validate_originals(f, result)


    def test74_reviewed_tuple_byte_sizes_require_integers_without_boolean_or_float_coercion(self):
        for side in ("before", "after"):
            for value in (5.0, True):
                with self.subTest(side=side, value=value):
                    f = fixture()
                    op = LiteralRelocationTests.select(f, "same.txt", "research/foundations/same.txt")
                    request = self.approve(f, "same.txt", op)
                    self.assertEqual(op[side]["bytes"], 5)
                    request["relocation"][side]["bytes"] = value
                    with self.assertRaisesRegex(ValueError, "Unsupported tree tuple"):
                        run(f)



class ExtensionPriorAdditionCliTests(unittest.TestCase):
    """Actual do_derive plumbing; Lean source strings are never executed."""
    SOURCE_PATH = "lean/P196/Boundaries/Seam228/ClosingPrefix856TwelveEdges/Scalars.lean"
    PRIOR_BLOB = "6851b005884934ffde01ee5fe33cd9c1d48c751e"
    AFTER_BLOB = "5b17339740522845ecddc89794a175658e692fd6"
    PRIOR = "import Lean.Elab.Tactic.Omega\n\nnamespace N228ClosingPrefix856TwelveEdges.Finite\nset_option Elab.async false\nset_option maxHeartbeats 4000000\n\nprivate theorem head67_seven_checked : ∀ a : Fin 19, ∀ k : Fin 2,\n    (a.val+k.val)/10=1 →\n    (a.val+1)%10+(a.val+k.val)%10=7 → a.val=13 := by\n  decide +kernel\n\ntheorem head67_seven (a k : Nat) (ha : a≤18) (hk : k≤1)\n    (hg : (a+k)/10=1)\n    (hx : (a+1)%10+(a+k)%10=7) : a=13 :=\n  head67_seven_checked ⟨a,by omega⟩ ⟨k,by omega⟩ hg hx\n\nprivate theorem head66_thirteen_checked : ∀ a : Fin 19, ∀ k : Fin 2,\n    (a.val+1)%10+(7+(a.val+k.val)/10)=13 → a.val=5 ∨ a.val=14 := by\n  decide +kernel\n\ntheorem head66_thirteen (a k : Nat) (ha : a≤18) (hk : k≤1)\n    (hx : (a+1)%10+(7+(a+k)/10)=13) : a=5 ∨ a=14 :=\n  head66_thirteen_checked ⟨a,by omega⟩ ⟨k,by omega⟩ hx\n\nprivate theorem head65_fourteen_checked : ∀ a : Fin 19, ∀ k : Fin 2,\n    (a.val+k.val)/10=1 →\n    a.val%10+(a.val+k.val)%10=14 → a.val=17 := by\n  decide +kernel\n\ntheorem head65_fourteen (a k : Nat) (ha : a≤18) (hk : k≤1)\n    (hg : (a+k)/10=1)\n    (hx : a%10+(a+k)%10=14) : a=17 :=\n  head65_fourteen_checked ⟨a,by omega⟩ ⟨k,by omega⟩ hg hx\n\nprivate theorem head65_five_checked : ∀ a : Fin 19, ∀ k : Fin 2,\n    (a.val+k.val)/10=1 →\n    a.val%10+(a.val+k.val)%10=5 → a.val=12 ∧ k.val=1 := by\n  decide +kernel\n\ntheorem head65_five (a k : Nat) (ha : a≤18) (hk : k≤1)\n    (hg : (a+k)/10=1)\n    (hx : a%10+(a+k)%10=5) : a=12 ∧ k=1 :=\n  head65_five_checked ⟨a,by omega⟩ ⟨k,by omega⟩ hg hx\n\nprivate theorem head64_twelve_checked : ∀ a : Fin 19, ∀ k : Fin 2,\n    a.val%10+(3+(a.val+k.val)/10)=12 →\n    (a.val=9 ∧ k.val=0) ∨ a.val=18 := by\n  decide +kernel\n\ntheorem head64_twelve (a k : Nat) (ha : a≤18) (hk : k≤1)\n    (hx : a%10+(3+(a+k)/10)=12) :\n    (a=9 ∧ k=0) ∨ a=18 :=\n  head64_twelve_checked ⟨a,by omega⟩ ⟨k,by omega⟩ hx\n\n#print axioms head67_seven\n#print axioms head66_thirteen\n#print axioms head65_fourteen\n#print axioms head65_five\n#print axioms head64_twelve\nend N228ClosingPrefix856TwelveEdges.Finite\n".encode("utf-8")
    AFTER = "import Lean.Elab.Tactic.Omega\n\nnamespace N228ClosingPrefix856TwelveEdges.Finite\nset_option Elab.async false\nset_option maxHeartbeats 4000000\n\nprivate theorem head67_seven_checked : ∀ a : Fin 19, ∀ k : Fin 2,\n    (a.val+k.val)/10=1 →\n    (a.val+1)%10+(a.val+k.val)%10=7 → a.val=13 := by\n  decide +kernel\n\ntheorem head67_seven (a k : Nat) :\n    (ha : a≤18) →\n    (hk : k≤1) →\n    (hg : (a+k)/10=1) →\n    (hx : (a+1)%10+(a+k)%10=7) →\n    (a=13) := fun _ha hk hg hx =>\n  head67_seven_checked ⟨a,by omega⟩ ⟨k,by omega⟩ hg hx\n\nprivate theorem head66_thirteen_checked : ∀ a : Fin 19, ∀ k : Fin 2,\n    (a.val+1)%10+(7+(a.val+k.val)/10)=13 → a.val=5 ∨ a.val=14 := by\n  decide +kernel\n\ntheorem head66_thirteen (a k : Nat) (ha : a≤18) (hk : k≤1)\n    (hx : (a+1)%10+(7+(a+k)/10)=13) : a=5 ∨ a=14 :=\n  head66_thirteen_checked ⟨a,by omega⟩ ⟨k,by omega⟩ hx\n\nprivate theorem head65_fourteen_checked : ∀ a : Fin 19, ∀ k : Fin 2,\n    (a.val+k.val)/10=1 →\n    a.val%10+(a.val+k.val)%10=14 → a.val=17 := by\n  decide +kernel\n\ntheorem head65_fourteen (a k : Nat) :\n    (ha : a≤18) →\n    (hk : k≤1) →\n    (hg : (a+k)/10=1) →\n    (hx : a%10+(a+k)%10=14) →\n    (a=17) := fun _ha hk hg hx =>\n  head65_fourteen_checked ⟨a,by omega⟩ ⟨k,by omega⟩ hg hx\n\nprivate theorem head65_five_checked : ∀ a : Fin 19, ∀ k : Fin 2,\n    (a.val+k.val)/10=1 →\n    a.val%10+(a.val+k.val)%10=5 → a.val=12 ∧ k.val=1 := by\n  decide +kernel\n\ntheorem head65_five (a k : Nat) :\n    (ha : a≤18) →\n    (hk : k≤1) →\n    (hg : (a+k)/10=1) →\n    (hx : a%10+(a+k)%10=5) →\n    (a=12 ∧ k=1) := fun _ha hk hg hx =>\n  head65_five_checked ⟨a,by omega⟩ ⟨k,by omega⟩ hg hx\n\nprivate theorem head64_twelve_checked : ∀ a : Fin 19, ∀ k : Fin 2,\n    a.val%10+(3+(a.val+k.val)/10)=12 →\n    (a.val=9 ∧ k.val=0) ∨ a.val=18 := by\n  decide +kernel\n\ntheorem head64_twelve (a k : Nat) (ha : a≤18) (hk : k≤1)\n    (hx : a%10+(3+(a+k)/10)=12) :\n    (a=9 ∧ k=0) ∨ a=18 :=\n  head64_twelve_checked ⟨a,by omega⟩ ⟨k,by omega⟩ hx\n\n#print axioms head67_seven\n#print axioms head66_thirteen\n#print axioms head65_fourteen\n#print axioms head65_five\n#print axioms head64_twelve\nend N228ClosingPrefix856TwelveEdges.Finite\n".encode("utf-8")

    def exercise_cli(self, fault=None):
        self.assertEqual(L.ident(self.PRIOR)["git_blob"], self.PRIOR_BLOB)
        self.assertEqual(L.ident(self.AFTER)["git_blob"], self.AFTER_BLOB)
        f = fixture()
        f["document"]["new_files"].append({
            "path": self.SOURCE_PATH, "blob": self.PRIOR_BLOB,
            "mode": "100644", "bytes": len(self.PRIOR),
            "sha256": L.ident(self.PRIOR)["sha256"],
            "reason": "Previously declared source; later exact selected extension."})
        f["bodies"][self.SOURCE_PATH] = self.PRIOR
        refresh(f)
        before = copy.deepcopy(f["inspected"][self.SOURCE_PATH])
        f["bodies"][self.SOURCE_PATH] = self.AFTER
        f["current"][self.SOURCE_PATH] = tuple_for(self.AFTER)
        operation = {"operation": "M", "path": self.SOURCE_PATH,
                     "before": before, "after": tuple_for(self.AFTER)}
        if fault == "wrong-extension-preimage":
            operation["before"]["git_blob"] = "e" * 40
        f["extensions"] = [{"source_commit": INSPECTED, "target_commit": NEXT,
                            "operations": [operation]}]
        f["context"]["target_commit"] = NEXT
        retained = dict(f["prior_additions"])
        for index in range(13):
            raw = ("retained inspection fixture %02d\n" % index).encode()
            retained[L.ident(raw)["git_blob"]] = raw
        self.assertEqual(len(retained), 14)
        self.assertNotIn(self.PRIOR_BLOB, retained)
        self.assertFalse(any(r["current_path"] == self.SOURCE_PATH for r in f["diagnostics"]))
        baseline_selector = {"commit": C.BASE_COMMIT, "tree": "1" * 40}
        inspected_selector = {"commit": INSPECTED, "tree": "2" * 40}
        target_selector = {"commit": NEXT, "tree": "3" * 40}
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            repo, controls = root / "repo", root / "controls"
            repo.mkdir()
            controls.mkdir()
            for name, raw in {**f["bodies"], C.MAP_PATH: f["raw"]}.items():
                path = repo / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(raw)
                path.chmod(0o644)

            def save(name, value):
                raw = CLI.encode(value)
                path = controls / name
                path.write_bytes(raw)
                path.chmod(0o644)
                return {"file": name, "identity": CLI.identity(raw), "mode": "100644"}

            observations = [
                {**row, "baseline": copy.deepcopy(f["baseline"][row["old_path"]]),
                 "actual": copy.deepcopy(f["inspected"].get(row["current_path"]))}
                for row in f["baseline_anomalies"]]
            fixtures = {
                "stale_rows": save("stale.json", f["diagnostics"]),
                "baseline_observations": save("baseline.json", observations),
                "relocations": save("relocations.json", {
                    "baseline": baseline_selector, "inspected_target": inspected_selector,
                    "relocations": f["relocations"]}),
                "prior_additions": save("prior.json", {
                    "map_before": f["context"]["map_before"],
                    "sources": [{"identity": L.ident(raw), "complete_utf8": raw.decode()}
                                for raw in retained.values()]})}
            extension = save("extension.json", {
                "schema": CLI.SCHEMA + ".extension",
                "selection_status": "ROOT_SELECTED_PUBLIC_PHYSICAL_TRANSITION",
                "physical_adoption": {"fixture_only": True},
                "source": inspected_selector, "target": target_selector,
                "operations": [operation]})
            plan = {
                "baseline": baseline_selector, "inspected": inspected_selector,
                "target": target_selector, "baseline_files": len(f["baseline"]),
                "inspected_files": len(f["inspected"]), "fixtures": fixtures,
                "context": f["context"], "extensions": [extension]}
            objects = {L.ident(raw)["git_blob"]: raw for raw in f["originals"].values()}
            objects[self.PRIOR_BLOB] = self.PRIOR
            calls = []

            def local_git(selected_repo, argv, maximum=CLI.MAX_BLOB):
                self.assertEqual(selected_repo, repo)
                calls.append(list(argv))
                if argv == ["status", "--porcelain=v1", "-z", "--untracked-files=all"]:
                    return b""
                self.assertEqual(argv[:2], ["cat-file", "blob"])
                self.assertEqual(len(argv), 3)
                self.assertEqual(maximum, CLI.MAX_BLOB)
                self.assertIn(argv[2], objects)
                if argv[2] == self.PRIOR_BLOB:
                    if fault == "missing-local-object":
                        raise ValueError("Fixture selected local predecessor object unavailable")
                    if fault == "wrong-local-bytes":
                        return b"wrong predecessor bytes\n"
                return objects[argv[2]]

            def selected_tree(selected_repo, selected, evidence, label):
                self.assertEqual(selected_repo, repo)
                self.assertEqual(selected, plan[label if label != "target" else "target"])
                return copy.deepcopy(f[{"baseline": "baseline", "inspected": "inspected",
                                        "target": "current"}[label]])

            def selected_commit(selected_repo, selected):
                self.assertEqual(selected_repo, repo)
                self.assertIn(selected, (inspected_selector, target_selector))

            evidence = CLI.Evidence(root / "evidence", repo)
            error, outcome = None, None
            with patch.object(CLI, "git", side_effect=local_git), \
                    patch.object(CLI, "tree", side_effect=selected_tree), \
                    patch.object(CLI, "commit", side_effect=selected_commit), \
                    patch.object(subprocess, "run", side_effect=AssertionError("No process execution")):
                try:
                    outcome = CLI.do_derive(repo, controls, plan, evidence,
                                            (C, G, B, L, P, A, {}))
                except Exception as caught:
                    error = caught
            actual = (repo / C.MAP_PATH).read_bytes()
            proof_path = evidence.root / "map-forward-inverse.json"
            restored = inverse(actual, json.loads(proof_path.read_bytes())) if proof_path.exists() else None
            current_row = (next(row for row in json.loads(actual)["new_files"]
                                if row["path"] == self.SOURCE_PATH))
            return {
                "outcome": outcome, "error": error, "calls": calls,
                "before": f["raw"], "actual": actual, "restored": restored,
                "row": current_row, "retained_reference_blob": next(iter(f["prior_additions"])),
                "validator_written": (evidence.root / "public-validator.json").exists(),
                "after_map_written": (evidence.root / "after-map.json").exists(),
                "current_source": (repo / self.SOURCE_PATH).read_bytes(),
            }

    def test75_cli_loads_extension_modified_original_addition_outside_fourteen(self):
        result = self.exercise_cli()
        self.assertIsNone(result["error"], repr(result["error"]))
        self.assertTrue(result["outcome"]["map_written"])
        self.assertTrue(result["outcome"]["public_validator"]["passed"])
        self.assertEqual(result["row"]["blob"], self.AFTER_BLOB)
        self.assertEqual(result["restored"], result["before"])
        self.assertEqual(result["current_source"], self.AFTER)
        self.assertEqual(result["calls"].count(["cat-file", "blob", self.PRIOR_BLOB]), 1)
        self.assertNotIn(["cat-file", "blob", result["retained_reference_blob"]], result["calls"])

    def test76_cli_refuses_wrong_local_prior_bytes_before_map_installation(self):
        result = self.exercise_cli("wrong-local-bytes")
        self.assertIsInstance(result["error"], ValueError)
        self.assertRegex(str(result["error"]), "Exact whole predecessor addition Git object")
        self.assertEqual(result["actual"], result["before"])
        self.assertFalse(result["validator_written"])
        self.assertFalse(result["after_map_written"])
        self.assertEqual(result["current_source"], self.AFTER)
        self.assertEqual(result["calls"].count(["cat-file", "blob", self.PRIOR_BLOB]), 1)

    def test77_cli_does_not_substitute_current_bytes_for_a_missing_prior_object(self):
        result = self.exercise_cli("missing-local-object")
        self.assertIsInstance(result["error"], ValueError)
        self.assertRegex(str(result["error"]), "selected local predecessor object unavailable")
        self.assertEqual(result["actual"], result["before"])
        self.assertFalse(result["validator_written"])
        self.assertFalse(result["after_map_written"])
        self.assertEqual(result["current_source"], self.AFTER)
        self.assertEqual(result["calls"].count(["cat-file", "blob", self.PRIOR_BLOB]), 1)

    def test78_cli_requires_the_exact_extension_before_requesting_a_later_prior(self):
        result = self.exercise_cli("wrong-extension-preimage")
        self.assertIsInstance(result["error"], ValueError)
        self.assertRegex(str(result["error"]), "Extension modification preimage")
        self.assertEqual(result["actual"], result["before"])
        self.assertFalse(result["validator_written"])
        self.assertFalse(result["after_map_written"])
        self.assertNotIn(["cat-file", "blob", self.PRIOR_BLOB], result["calls"])



class CompactSelectedRowTests(unittest.TestCase):
    def appends(self):
        return {name: [] for name in C.COLLECTIONS}

    def row_event(self, raw, key):
        return next(event for event in B.events(raw)
                    if event[0] == "row" and event[1:3] == key)

    def replace_raw_row(self, raw, key, body):
        event = self.row_event(raw, key)
        return raw[:event[4]] + body + raw[event[5]:]

    def assert_literal_outside(self, before, after, evidence):
        old_cursor = new_cursor = delta = 0
        for splice in evidence["forward"]:
            offset = splice["offset"]
            old, new = splice["before"].encode(), splice["after"].encode()
            current = offset + delta
            self.assertEqual(after[new_cursor:current], before[old_cursor:offset])
            self.assertEqual(before[offset:offset + len(old)], old)
            self.assertEqual(after[current:current + len(new)], new)
            old_cursor, new_cursor = offset + len(old), current + len(new)
            delta += len(new) - len(old)
        self.assertEqual(after[new_cursor:], before[old_cursor:])
        self.assertEqual(inverse(after, evidence), before)

    def test79_compact_row_keeps_exact_values_types_and_streaming_envelope(self):
        row = {
            "path": "fixture/quoted.json", "blob": "a" * 40, "mode": "100644",
            "reason": "retain  spaces\tand\nline\rbreaks",
            "nested": {"text": "\" \\ / { } [ ] , : \u4e2d\u6587 \U0001f642",
                       "huge": 2 ** 80 + 1, "integer": 1, "float": 1.0,
                       "negative_zero": -0.0, "boolean": True, "null": None,
                       "array": [False, 0, "", {}, [], "\n    }\n"]}}
        actual = C.render_compact_row(row, L)
        scalar_json = json.dumps(row, ensure_ascii=False, separators=(",", ":")).encode()
        expected = b"    {\n      " + scalar_json[1:-1] + b"\n    }"
        self.assertEqual(actual, expected)
        self.assertLess(len(actual), len(L.render_row(row)))
        doc = {"schema_version": 1, "base_commit": C.BASE_COMMIT,
               "moves": [], "edits": [], "new_files": [row]}
        raw = L.enc(doc).replace(L.render_row(row), actual)
        event = self.row_event(raw, ("new_files", 0))
        self.assertEqual(raw[event[4]:event[5]], actual)
        decoded = event[3]["nested"]
        self.assertEqual(decoded, row["nested"])
        self.assertIs(type(decoded["integer"]), int)
        self.assertIs(type(decoded["float"]), float)
        self.assertIs(type(decoded["boolean"]), bool)
        self.assertEqual(decoded["negative_zero"].hex(), (-0.0).hex())
        self.assertEqual(decoded["huge"], 2 ** 80 + 1)

    def test80_actual_derive_compacts_selected_rows_and_preserves_untouched_bytes(self):
        f = fixture()
        body = b"unchanged fixture\n"
        extra = {"path": "untouched.txt", "blob": L.ident(body)["git_blob"],
                 "mode": "100644", "reason": "Unchanged complete historical row",
                 "history": {"spaces": " keep  every\nbyte ", "flags": [False, 0]}}
        f["document"]["new_files"].append(extra)
        f["bodies"]["untouched.txt"] = body
        refresh(f)
        old = self.row_event(f["raw"], ("new_files", 1))
        result = run(f)
        new = self.row_event(result["map"], ("new_files", 1))
        self.assertEqual(f["raw"][old[4]:old[5]], result["map"][new[4]:new[5]])
        for splice in result["map_evidence"]["forward"]:
            if splice["operation"] == "replace":
                self.assertEqual(splice["after"].encode(),
                                 C.render_compact_row(json.loads(splice["after"]), L))
        self.assert_literal_outside(f["raw"], result["map"], result["map_evidence"])

    def test81_second_exact_splice_reads_compact_preimage_and_restores_both_maps(self):
        f = fixture()
        first = run(f)
        selected = C.view(first["map"], B, L, f["baseline"], [], ["reference.txt"])
        key = selected["additions"]["reference.txt"]["key"]
        before = selected["picked"][key]
        changed = copy.deepcopy(before)
        changed["reason"] += " Follow-up fixture metadata."
        second, proof = C.splice_records(first["map"], {key: changed}, self.appends(), B, L)
        event = self.row_event(second, key)
        self.assertEqual(second[event[4]:event[5]], C.render_compact_row(changed, L))
        self.assert_literal_outside(first["map"], second, proof)
        self.assertEqual(inverse(inverse(second, proof), first["map_evidence"]), f["raw"])

    def test82_ten_real_core_family_inverses_survive_three_complete_sweeps(self):
        f = fixture()
        fields = ["path", "kind", "entry_type", "bytes", "sha256", "evidence_status"]
        csv = (",".join(fields) + "\n" + C.MAP_PATH
               + ",generated-input-binding,generated-input-binding,1,,migration-input-binding-metadata\n").encode()
        for family in G.FAMILIES.values():
            for name in family:
                f["bodies"][name] = (csv if name == G.CSV_PATH else
                                     b"\x1f\x8bprior" if name == G.COMPRESSED else
                                     ("prior output " + name + "\n").encode())
        refresh(f)
        first = run(f)
        raw = first["map"]
        bodies = dict(f["bodies"])
        records = [(f["raw"], raw, first["map_evidence"])]
        originals = {L.ident(body)["git_blob"]: body for body in f["originals"].values()}
        generator = ("FILE_FIELDS = " + repr(fields) + "\n").encode()
        with patch.object(subprocess, "run", side_effect=AssertionError("No command")), \
                patch.object(subprocess, "check_output", side_effect=AssertionError("No command")):
            for sweep in range(3):
                for family, paths in G.FAMILIES.items():
                    priors = {path: {"body": bodies[path], "mode": "100644"} for path in paths}
                    state = G.capture(raw, f["baseline"], family, priors, f["context"],
                                      originals.__getitem__, C, B, L, P, A)
                    finals = {}
                    for path in paths:
                        marker = ("%s %s %s\n" % (sweep, family, path)).encode()
                        finals[path] = (bodies[path] if path == G.CSV_PATH else
                                        b"\x1f\x8b" + marker if path == G.COMPRESSED else marker)
                    closed = G.close_family(state, finals, generator, C, B, L, P, A)
                    self.assert_literal_outside(raw, closed["map"], closed["map_evidence"])
                    if family == "catalog":
                        measured, _, _, _ = A.csv_size_cell(
                            closed["finals"][G.CSV_PATH], fields, C.MAP_PATH)
                        self.assertEqual(measured, len(closed["map"]))
                        self.assertLessEqual(len(closed["size_corrections"]), 3)
                    self.assertIsNone(closed["public_validator_result"])
                    self.assertFalse(closed["native_acceptance"])
                    records.append((raw, closed["map"], closed["map_evidence"]))
                    raw = closed["map"]
                    bodies.update(closed["finals"])
        self.assertEqual(len(records), 10)
        restored = raw
        for before, after, proof in reversed(records):
            self.assertEqual(restored, after)
            restored = inverse(restored, proof)
            self.assertEqual(restored, before)
        self.assertEqual(restored, f["raw"])

    def test83_diagnostic_after_rows_hash_the_actual_emitted_compact_bytes(self):
        f = fixture()
        result = run(f)
        for closure in result["selected_discrepancy_closure"]:
            key = (closure["collection"], closure["index"])
            event = self.row_event(result["map"], key)
            exact = result["map"][event[4]:event[5]]
            self.assertEqual(closure["after_row"], L.ident(exact))
            self.assertEqual(exact, C.render_compact_row(event[3], L))
            self.assertNotEqual(exact, L.render_row(event[3]))

    def test84_a_third_parse_equivalent_row_format_is_refused_at_both_boundaries(self):
        f = fixture()
        key = ("new_files", 0)
        row = f["document"]["new_files"][0]
        compact = C.render_compact_row(row, L)
        wrong = compact.replace(b"\n      ", b"\n       ", 1)
        self.assertEqual(json.loads(wrong), row)
        raw = self.replace_raw_row(f["raw"], key, wrong)
        diagnostic = copy.deepcopy(f["diagnostics"][2])
        diagnostic["row_identity"] = L.ident(wrong)
        with self.assertRaisesRegex(ValueError, "Selected canonical row bytes"):
            C.view(raw, B, L, f["baseline"], [diagnostic])
        changed = copy.deepcopy(row)
        changed["reason"] += " changed"
        with self.assertRaisesRegex(ValueError, "Exact row formatting preimage"):
            C.splice_records(raw, {key: changed}, self.appends(), B, L)

    def test85_duplicate_object_key_cannot_pass_an_exact_compact_preimage(self):
        f = fixture()
        key = ("new_files", 0)
        row = f["document"]["new_files"][0]
        compact = C.render_compact_row(row, L)
        token = b'"path":"reference.txt",'
        self.assertEqual(compact.count(token), 1)
        duplicate = compact.replace(token, token + token, 1)
        self.assertEqual(json.loads(duplicate), row)
        raw = self.replace_raw_row(f["raw"], key, duplicate)
        diagnostic = copy.deepcopy(f["diagnostics"][2])
        diagnostic["row_identity"] = L.ident(duplicate)
        with self.assertRaisesRegex(ValueError, "Selected canonical row bytes"):
            C.view(raw, B, L, f["baseline"], [diagnostic])
        changed = copy.deepcopy(row)
        changed["reason"] += " changed"
        with self.assertRaisesRegex(ValueError, "Exact row formatting preimage"):
            C.splice_records(raw, {key: changed}, self.appends(), B, L)

    def test86_no_semantic_operation_does_not_reformat_any_existing_row(self):
        f = fixture()
        legacy, proof = C.splice_records(f["raw"], {}, self.appends(), B, L)
        self.assertEqual(legacy, f["raw"])
        self.assertEqual(proof["forward"], [])
        first = run(f)
        compact, proof = C.splice_records(first["map"], {}, self.appends(), B, L)
        self.assertEqual(compact, first["map"])
        self.assertEqual(proof["inverse"], [])
        self.assertTrue(proof["whole_inverse_exact"])

    def test87_same_output_cap_accepts_exact_boundary_and_refuses_one_byte_less(self):
        f = fixture()
        row = {"path": "fixture/new.json", "blob": "b" * 40, "mode": "100644",
               "reason": "Bounded fixture", "nested": [{"value": index} for index in range(12)]}
        appends = self.appends()
        appends["new_files"] = [row]
        after, proof = C.splice_records(f["raw"], {}, appends, B, L)
        self.assertLess(len(C.render_compact_row(row, L)), len(L.render_row(row)))
        self.assertEqual(C.MAX_MANIFEST_BYTES, 100663296)
        with patch.object(C, "MAX_MANIFEST_BYTES", len(after)):
            exact, current = C.splice_records(f["raw"], {}, appends, B, L)
            self.assertEqual(exact, after)
            self.assertEqual(current["maximum_manifest_bytes"], len(after))
        with patch.object(C, "MAX_MANIFEST_BYTES", len(after) - 1):
            with self.assertRaisesRegex(ValueError, "Unchanged 96 MiB manifest limit"):
                C.splice_records(f["raw"], {}, appends, B, L)
        self.assertEqual(C.MAX_MANIFEST_BYTES, 100663296)
        self.assert_literal_outside(f["raw"], after, proof)

    def test88_corrupted_compact_inverse_preimage_still_refuses(self):
        f = fixture()
        result = run(f)
        proof = copy.deepcopy(result["map_evidence"])
        self.assertTrue(proof["inverse"])
        proof["inverse"][0]["before"] += " "
        with self.assertRaisesRegex(AssertionError, "Inverse preimage"):
            inverse(result["map"], proof)
        self.assertEqual(inverse(result["map"], result["map_evidence"]), f["raw"])

    def test89_unselected_noncanonical_interior_remains_literal(self):
        f = fixture()
        body = b"retained\n"
        row = {"path": "untouched.txt", "blob": L.ident(body)["git_blob"],
               "mode": "100644", "reason": "Retained original field spacing"}
        f["document"]["new_files"].append(row)
        f["bodies"]["untouched.txt"] = body
        refresh(f)
        key = ("new_files", 1)
        changed_spacing = L.render_row(row).replace(b'"reason": ', b'"reason" : ', 1)
        self.assertEqual(json.loads(changed_spacing), row)
        self.assertFalse(C.exact_row_preimage(changed_spacing, row, L))
        f["raw"] = self.replace_raw_row(f["raw"], key, changed_spacing)
        f["context"]["map_before"] = L.ident(f["raw"])
        f["inspected"][C.MAP_PATH] = tuple_for(f["raw"])
        f["current"][C.MAP_PATH] = tuple_for(f["raw"])
        result = run(f)
        event = self.row_event(result["map"], key)
        self.assertEqual(result["map"][event[4]:event[5]], changed_spacing)
        self.assert_literal_outside(f["raw"], result["map"], result["map_evidence"])

    def test90_compact_row_does_not_relax_exact_diagnostic_identity(self):
        f = fixture()
        first = run(f)
        key = ("new_files", 0)
        event = self.row_event(first["map"], key)
        diagnostic = {"collection": key[0], "index": key[1],
                      "row_identity": L.ident(first["map"][event[4]:event[5]]),
                      "current_path": "reference.txt", "original_path": None}
        selected = C.view(first["map"], B, L, f["baseline"], [diagnostic])
        self.assertEqual(selected["picked"][key], event[3])
        diagnostic["row_identity"]["bytes"] += 1
        with self.assertRaisesRegex(ValueError, "Exact selected diagnostic row preimage"):
            C.view(first["map"], B, L, f["baseline"], [diagnostic])



class OptionalOriginBindingTests(unittest.TestCase):
    def origin_fixture(self, count=20):
        f = fixture()
        requests, paths = [], []
        for index in range(count):
            path = "research/frozen/control-%02d.json" % index
            body = json.dumps({"fixture_only": True, "index": index}, sort_keys=True).encode() + b"\n"
            identity = L.ident(body)
            f["bodies"][path] = body
            paths.append(path)
            requests.append({
                "path": path, "identity": identity, "mode": "100644",
                "post_baseline_origin": {
                    "source_commit": "%040x" % (index + 1),
                    "source_path": "original/fixture-%02d/MANIFEST.json" % index,
                    "source_blob": identity["git_blob"], "source_mode": "100644",
                    "reference_policy": "historical"}})
        refresh(f)
        f["context"]["post_baseline_origins"] = requests
        f["origin_paths"] = paths
        return f

    def refuses_origin(self, f, label):
        with self.assertRaisesRegex((ValueError, UnicodeError, KeyError), label):
            run(f)

    def test91_exact_twenty_origins_reach_the_literal_frozen_context_consumer(self):
        f = self.origin_fixture()
        context_before = L.enc(f["context"])
        result = run(f)
        document = json.loads(result["map"])
        selected = CH.post_baseline_origins(document, frozen_only=True)
        self.assertEqual(set(selected), set(f["origin_paths"]))
        self.assertEqual(len(result["post_baseline_origin_bindings"]), 20)
        self.assertTrue(all(item["current_payload_verified"] is True
                            and item["original_snapshot_membership"] is None
                            for item in result["post_baseline_origin_bindings"]))
        rows = {row["path"]: row for row in document["new_files"]}
        for request in f["context"]["post_baseline_origins"]:
            row = rows[request["path"]]
            self.assertEqual(row["bytes"], request["identity"]["bytes"])
            self.assertEqual(row["sha256"], request["identity"]["sha256"])
            self.assertEqual(row["post_baseline_origin"], request["post_baseline_origin"])
            self.assertEqual(row["reference_policy"], "historical")
            self.assertIs(row["immutable_evidence"], True)
            self.assertEqual(row["reason"], "Preserved public addition.")
        self.assertEqual(CH.selected_manifests(document, set(f["current"])), {
            request["path"]: request["post_baseline_origin"]["source_path"]
            for request in f["context"]["post_baseline_origins"]})
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            for path in f["origin_paths"]:
                target = root / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(f["bodies"][path])
                target.chmod(0o644)
            with patch.object(subprocess, "run", side_effect=AssertionError("No original fetch")), \
                    patch.object(subprocess, "check_output", side_effect=AssertionError("No original read")):
                self.assertEqual(CH.frozen_post_baseline_origins(root, document), selected)
        self.assertEqual(L.enc(f["context"]), context_before)
        self.assertEqual(inverse(result["map"], result["map_evidence"]), f["raw"])

    def test92_absent_optional_context_is_byte_identical_to_the_exact_predecessor(self):
        f = fixture()
        actual = run(f)
        with patch.dict(run.__globals__, {"C": O}):
            previous = run(f)
        self.assertEqual(actual, previous)
        self.assertEqual(actual["map"], previous["map"])
        self.assertNotIn("post_baseline_origin_bindings", actual)

    def test93_existing_baseline_or_addition_owner_cannot_be_reassigned(self):
        for path in ("reference.txt", "subject/moved.txt"):
            with self.subTest(path=path):
                f = self.origin_fixture(1)
                request = f["context"]["post_baseline_origins"][0]
                request["path"] = path
                request["identity"] = L.ident(f["bodies"][path])
                request["post_baseline_origin"]["source_blob"] = request["identity"]["git_blob"]
                self.refuses_origin(f, "unique fresh unowned addition")

    def test94_wrong_current_type_mode_blob_size_or_sha_is_refused(self):
        for fault in ("boolean-size", "float-size", "negative-size", "oversize",
                      "wrong-blob", "wrong-size", "wrong-mode", "wrong-sha", "extra-type", "list-mode"):
            with self.subTest(fault=fault):
                f = self.origin_fixture(1)
                request = f["context"]["post_baseline_origins"][0]
                identity, origin = request["identity"], request["post_baseline_origin"]
                if fault == "boolean-size":
                    identity["bytes"] = True
                elif fault == "float-size":
                    identity["bytes"] = float(identity["bytes"])
                elif fault == "negative-size":
                    identity["bytes"] = -1
                elif fault == "oversize":
                    identity["bytes"] = C.MAX_MANIFEST_BYTES + 1
                elif fault == "wrong-blob":
                    identity["git_blob"] = origin["source_blob"] = "f" * 40
                elif fault == "wrong-size":
                    identity["bytes"] += 1
                elif fault == "wrong-mode":
                    request["mode"] = origin["source_mode"] = "100755"
                elif fault == "wrong-sha":
                    identity["sha256"] = "f" * 64
                elif fault == "extra-type":
                    identity["type"] = "blob"
                else:
                    request["mode"] = []
                self.refuses_origin(f, "origin|Origin|original|Original")

    def test95_wrong_whole_current_payload_fails_before_any_map_result(self):
        f = self.origin_fixture(1)
        path = f["origin_paths"][0]
        old_context = L.enc(f["context"])
        f["bodies"][path] = b"X" * len(f["bodies"][path])
        self.refuses_origin(f, "Whole payload identity")
        self.assertEqual(L.enc(f["context"]), old_context)
        self.assertEqual(f["raw"], L.enc(f["document"]))

    def test96_malformed_or_reassigned_original_context_is_refused(self):
        for fault in ("short-commit", "unsafe-path", "wrong-blob", "wrong-mode",
                      "live-policy", "extra-field", "list-context", "extra-request"):
            with self.subTest(fault=fault):
                f = self.origin_fixture(1)
                request = f["context"]["post_baseline_origins"][0]
                origin = request["post_baseline_origin"]
                if fault == "short-commit":
                    origin["source_commit"] = "a" * 39
                elif fault == "unsafe-path":
                    origin["source_path"] = "../MANIFEST.json"
                elif fault == "wrong-blob":
                    origin["source_blob"] = "0" * 40
                elif fault == "wrong-mode":
                    origin["source_mode"] = "100755"
                elif fault == "live-policy":
                    origin["reference_policy"] = "live"
                elif fault == "extra-field":
                    origin["unchecked"] = True
                elif fault == "list-context":
                    request["post_baseline_origin"] = []
                else:
                    request["immutable_evidence"] = 1
                self.refuses_origin(f, "context|Context|source|Source|Unsafe|request")

    def test97_duplicate_destinations_sources_and_the_twenty_one_bound_refuse(self):
        f = self.origin_fixture(2)
        f["context"]["post_baseline_origins"][1]["path"] = f["origin_paths"][0]
        self.refuses_origin(f, "unique fresh unowned addition")
        f = self.origin_fixture(2)
        first, second = f["context"]["post_baseline_origins"]
        for field in ("source_commit", "source_path"):
            second["post_baseline_origin"][field] = first["post_baseline_origin"][field]
        self.refuses_origin(f, "Duplicate original source owner")
        self.refuses_origin(self.origin_fixture(21), "At most twenty")
        for malformed in (False, {}, "origins"):
            f = self.origin_fixture(1)
            f["context"]["post_baseline_origins"] = malformed
            self.refuses_origin(f, "At most twenty")

    def test98_an_original_source_owned_by_an_old_row_is_never_reassigned(self):
        f = self.origin_fixture(1)
        requests = copy.deepcopy(f["context"]["post_baseline_origins"])
        body = b"old original owner\n"
        identity = L.ident(body)
        origin = copy.deepcopy(requests[0]["post_baseline_origin"])
        origin["source_blob"] = identity["git_blob"]
        f["document"]["new_files"].append({
            "path": "old-owner.json", "blob": identity["git_blob"], "mode": "100644",
            "reason": "Literal existing original owner", "bytes": identity["bytes"],
            "sha256": identity["sha256"], "reference_policy": "historical",
            "immutable_evidence": True, "post_baseline_origin": origin})
        f["bodies"]["old-owner.json"] = body
        refresh(f)
        f["context"]["post_baseline_origins"] = requests
        before = f["raw"]
        self.refuses_origin(f, "Original source already has an existing owner")
        self.assertEqual(f["raw"], before)

    def test99_exact_field_splice_preserves_unselected_values_and_refuses_typed_conflicts(self):
        f = self.origin_fixture(1)
        path = f["origin_paths"][0]
        metadata = C.selected_origin_metadata(
            f["raw"], f["context"], set(f["origin_paths"]), f["current"],
            f["bodies"].__getitem__, B, L)[path]
        row = {"path": path, "blob": f["current"][path]["git_blob"], "mode": "100644",
               "reason": " preserve  exact\ntext ", "unselected": {"zero": 0, "truth": False}}
        original = L.enc(row)
        bound = C.add_origin_metadata(row, path, metadata, L)
        self.assertEqual(L.enc(row), original)
        for field, value in row.items():
            self.assertEqual(L.canonical(bound[field]), L.canonical(value))
        self.assertEqual(C.add_origin_metadata(bound, path, metadata, L), bound)
        conflicts = {
            "bytes": True, "sha256": "0" * 64, "reference_policy": "live",
            "immutable_evidence": 1,
            "post_baseline_origin": {**metadata["post_baseline_origin"], "source_commit": "0" * 40}}
        for field, value in conflicts.items():
            with self.subTest(field=field):
                wrong = copy.deepcopy(bound)
                wrong[field] = value
                with self.assertRaisesRegex(ValueError, "Conflicting existing origin row field"):
                    C.add_origin_metadata(wrong, path, metadata, L)
        for field, value in (("path", "elsewhere.json"), ("blob", "0" * 40), ("mode", "100755")):
            wrong = copy.deepcopy(row)
            wrong[field] = value
            with self.assertRaisesRegex(ValueError, "Origin row path, payload and mode match"):
                C.add_origin_metadata(wrong, path, metadata, L)

    def test100_literal_context_consumer_still_rejects_unbound_or_changed_payloads(self):
        f = self.origin_fixture(1)
        document = json.loads(run(f)["map"])
        path = f["origin_paths"][0]
        row = next(r for r in document["new_files"] if r["path"] == path)
        malformed = copy.deepcopy(document)
        selected = next(r for r in malformed["new_files"] if r["path"] == path)
        selected["bytes"] = True
        with self.assertRaisesRegex(ValueError, "Unbound frozen post-baseline payload"):
            CH.post_baseline_origins(malformed, frozen_only=True)
        current = {path: {"git_blob_sha1": row["blob"], "sha256": row["sha256"],
                          "bytes": row["bytes"], "mode": row["mode"]}}
        with tempfile.TemporaryDirectory() as folder:
            self.assertEqual(set(CH.frozen_post_baseline_origins(folder, document, current)), {path})
            current[path]["sha256"] = "0" * 64
            with self.assertRaisesRegex(ValueError, "Frozen post-baseline current identity differs"):
                CH.frozen_post_baseline_origins(folder, document, current)

    def bind_origin24_profile(self, f):
        requests = f["context"]["post_baseline_origins"]
        f["context"]["post_baseline_origin_profile"] = {
            "schema": "p196.public-manifest.exact24-origins.v1",
            "request_count": 24,
            "request_identity": L.ident(L.canonical(requests)),
        }
        return f

    def origin24_fixture(self, count=24):
        return self.bind_origin24_profile(self.origin_fixture(count))

    def test101_explicit_twenty_four_reach_real_derivation_and_frozen_reader(self):
        f = self.origin24_fixture()
        original_context = L.enc(f["context"])
        result = run(f)
        document = json.loads(result["map"])
        selected = CH.post_baseline_origins(document, frozen_only=True)
        self.assertEqual(set(selected), set(f["origin_paths"]))
        self.assertEqual(len(result["post_baseline_origin_bindings"]), 24)
        self.assertTrue(all(row["current_payload_verified"] is True
                            and row["original_snapshot_membership"] is None
                            for row in result["post_baseline_origin_bindings"]))
        rows = {row["path"]: row for row in document["new_files"]}
        for request in f["context"]["post_baseline_origins"]:
            row = rows[request["path"]]
            self.assertEqual(row["post_baseline_origin"], request["post_baseline_origin"])
            self.assertEqual(row["bytes"], request["identity"]["bytes"])
            self.assertEqual(row["sha256"], request["identity"]["sha256"])
            self.assertIs(row["immutable_evidence"], True)
            self.assertEqual(row["reason"], "Preserved public addition.")
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            for path in f["origin_paths"]:
                target = root / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(f["bodies"][path])
                target.chmod(0o644)
            with patch.object(subprocess, "run", side_effect=AssertionError("No original fetch")), \
                    patch.object(subprocess, "check_output", side_effect=AssertionError("No original read")):
                self.assertEqual(CH.frozen_post_baseline_origins(root, document), selected)
        self.assertEqual(L.enc(f["context"]), original_context)
        self.assertEqual(inverse(result["map"], result["map_evidence"]), f["raw"])
        self.assertFalse(result["native_acceptance"])

    def test102_exact24_profile_does_not_replace_default_twenty_bound(self):
        self.refuses_origin(self.origin_fixture(24), "At most twenty")
        for count in (0, 1, 20, 21, 23, 25):
            with self.subTest(count=count):
                self.refuses_origin(self.origin24_fixture(count), "Exact24 complete")
        for profile in (False, True, [], "exact24"):
            with self.subTest(profile=profile):
                f = self.origin24_fixture()
                f["context"]["post_baseline_origin_profile"] = profile
                self.refuses_origin(f, "Exact24 optional origin profile")
        f = self.origin_fixture(20)
        f["context"]["post_baseline_origin_profile"] = None
        self.assertEqual(len(run(f)["post_baseline_origin_bindings"]), 20)

    def test103_exact24_profile_requires_strict_shape_count_and_pin_types(self):
        for fault in ("schema", "extra", "missing", "boolean-count", "float-count",
                      "wrong-count", "pin-list", "pin-extra", "boolean-bytes",
                      "float-bytes", "negative-bytes", "oversize", "short-git", "nonhex-sha"):
            with self.subTest(fault=fault):
                f = self.origin24_fixture()
                profile = f["context"]["post_baseline_origin_profile"]
                if fault == "schema":
                    profile["schema"] += ".unknown"
                elif fault == "extra":
                    profile["arbitrary_capacity"] = 100000
                elif fault == "missing":
                    del profile["request_identity"]
                elif fault == "boolean-count":
                    profile["request_count"] = True
                elif fault == "float-count":
                    profile["request_count"] = 24.0
                elif fault == "wrong-count":
                    profile["request_count"] = 25
                elif fault == "pin-list":
                    profile["request_identity"] = []
                elif fault == "pin-extra":
                    profile["request_identity"]["extra"] = False
                elif fault == "boolean-bytes":
                    profile["request_identity"]["bytes"] = True
                elif fault == "float-bytes":
                    profile["request_identity"]["bytes"] = float(profile["request_identity"]["bytes"])
                elif fault == "negative-bytes":
                    profile["request_identity"]["bytes"] = -1
                elif fault == "oversize":
                    profile["request_identity"]["bytes"] = C.MAX_MANIFEST_BYTES + 1
                elif fault == "short-git":
                    profile["request_identity"]["git_blob"] = "0" * 39
                elif fault == "nonhex-sha":
                    profile["request_identity"]["sha256"] = "g" * 64
                self.refuses_origin(f, "Exact24")

    def test104_exact24_binds_all_request_values_and_list_order(self):
        for fault in ("source-path", "payload-sha", "list-order", "whole-pin"):
            with self.subTest(fault=fault):
                f = self.origin24_fixture()
                requests = f["context"]["post_baseline_origins"]
                if fault == "source-path":
                    requests[23]["post_baseline_origin"]["source_path"] += ".different"
                elif fault == "payload-sha":
                    requests[23]["identity"]["sha256"] = "0" * 64
                elif fault == "list-order":
                    requests[20], requests[23] = requests[23], requests[20]
                elif fault == "whole-pin":
                    f["context"]["post_baseline_origin_profile"]["request_identity"]["sha256"] = "0" * 64
                self.refuses_origin(f, "Exact24 whole canonical request identity")
        f = self.origin24_fixture()
        original = run(f)
        f["context"]["post_baseline_origins"] = [
            dict(reversed(list(row.items()))) for row in f["context"]["post_baseline_origins"]]
        self.assertEqual(run(f), original)

    def test105_new_four_cannot_take_any_existing_baseline_or_addition_owner(self):
        for position in (20, 23):
            for path in ("subject/moved.txt", "reference.txt"):
                with self.subTest(position=position, path=path):
                    f = self.origin24_fixture()
                    request = f["context"]["post_baseline_origins"][position]
                    request["path"] = path
                    request["identity"] = L.ident(f["bodies"][path])
                    request["post_baseline_origin"]["source_blob"] = request["identity"]["git_blob"]
                    self.bind_origin24_profile(f)
                    self.refuses_origin(f, "unique fresh unowned addition")

    def test106_new_four_still_require_complete_typed_current_payloads(self):
        for fault in ("boolean-size", "wrong-size", "wrong-sha", "wrong-mode", "wrong-body"):
            with self.subTest(fault=fault):
                f = self.origin24_fixture()
                request = f["context"]["post_baseline_origins"][23]
                if fault == "boolean-size":
                    request["identity"]["bytes"] = True
                elif fault == "wrong-size":
                    request["identity"]["bytes"] += 1
                elif fault == "wrong-sha":
                    request["identity"]["sha256"] = "0" * 64
                elif fault == "wrong-mode":
                    request["mode"] = "100755"
                    request["post_baseline_origin"]["source_mode"] = "100755"
                elif fault == "wrong-body":
                    f["bodies"][request["path"]] += b"changed\n"
                self.bind_origin24_profile(f)
                self.refuses_origin(f, "origin|Origin|payload|Payload")

    def test107_exact24_cannot_duplicate_a_destination_or_original_source_owner(self):
        f = self.origin24_fixture()
        requests = f["context"]["post_baseline_origins"]
        requests[23]["path"] = requests[20]["path"]
        self.bind_origin24_profile(f)
        self.refuses_origin(f, "unique fresh unowned addition")
        f = self.origin24_fixture()
        requests = f["context"]["post_baseline_origins"]
        for field in ("source_commit", "source_path"):
            requests[23]["post_baseline_origin"][field] = requests[20]["post_baseline_origin"][field]
        self.bind_origin24_profile(f)
        self.refuses_origin(f, "Duplicate original source owner")

    def test108_twenty_four_metadata_retains_exact_map_cap_and_whole_inverse(self):
        f = self.origin24_fixture()
        result = run(f)
        self.assertEqual(C.MAX_MANIFEST_BYTES, 100663296)
        self.assertEqual(inverse(result["map"], result["map_evidence"]), f["raw"])
        self.assertGreater(len(result["map"]),
                           f["context"]["post_baseline_origin_profile"]["request_identity"]["bytes"])
        with patch.object(C, "MAX_MANIFEST_BYTES", len(result["map"])):
            exact = run(f)
            self.assertEqual(exact["map"], result["map"])
            self.assertEqual(exact["map_evidence"]["maximum_manifest_bytes"], len(result["map"]))
        with patch.object(C, "MAX_MANIFEST_BYTES", len(result["map"]) - 1):
            with self.assertRaisesRegex(ValueError, "Unchanged 96 MiB manifest limit"):
                run(f)
        self.assertEqual(C.MAX_MANIFEST_BYTES, 100663296)

    def bind_origin54_profile(self, f):
        requests = f["context"]["post_baseline_origins"]
        f["context"]["post_baseline_origin_profile"] = {
            "schema": "p196.public-manifest.exact54-origins.v1",
            "request_count": 54,
            "request_identity": L.ident(L.canonical(requests)),
        }
        return f

    def origin54_fixture(self, count=54):
        return self.bind_origin54_profile(self.origin_fixture(count))

    def test109_explicit_fifty_four_reach_real_derivation_and_literal_frozen_reader(self):
        f = self.origin54_fixture()
        original_context = L.enc(f["context"])
        result = run(f)
        document = json.loads(result["map"])
        selected = CH.post_baseline_origins(document, frozen_only=True)
        self.assertEqual(set(selected), set(f["origin_paths"]))
        self.assertEqual(len(result["post_baseline_origin_bindings"]), 54)
        self.assertTrue(all(row["current_payload_verified"] is True
                            and row["original_snapshot_membership"] is None
                            for row in result["post_baseline_origin_bindings"]))
        rows = {row["path"]: row for row in document["new_files"]}
        for request in f["context"]["post_baseline_origins"]:
            row = rows[request["path"]]
            self.assertEqual(row["post_baseline_origin"], request["post_baseline_origin"])
            self.assertEqual(row["bytes"], request["identity"]["bytes"])
            self.assertEqual(row["sha256"], request["identity"]["sha256"])
            self.assertEqual(row["reference_policy"], "historical")
            self.assertIs(row["immutable_evidence"], True)
            self.assertEqual(row["reason"], "Preserved public addition.")
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            for path in f["origin_paths"]:
                target = root / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(f["bodies"][path])
                target.chmod(0o644)
            with patch.object(subprocess, "run", side_effect=AssertionError("No original fetch")), \
                    patch.object(subprocess, "check_output", side_effect=AssertionError("No original read")):
                self.assertEqual(CH.frozen_post_baseline_origins(root, document), selected)
        self.assertEqual(L.enc(f["context"]), original_context)
        self.assertEqual(inverse(result["map"], result["map_evidence"]), f["raw"])
        self.assertFalse(result["native_acceptance"])

    def test110_exact54_neither_replaces_default20_nor_expands_exact24(self):
        self.refuses_origin(self.origin_fixture(54), "At most twenty")
        self.refuses_origin(self.origin24_fixture(54), "Exact24 complete")
        for count in (0, 1, 20, 24, 38, 53, 55):
            with self.subTest(count=count):
                self.refuses_origin(self.origin54_fixture(count), "Exact54 complete")
        for malformed in (False, {}, "origins", ()):
            with self.subTest(requests=malformed):
                f = self.origin54_fixture()
                f["context"]["post_baseline_origins"] = malformed
                self.refuses_origin(f, "Exact54 complete")
        f = self.origin54_fixture()
        f["context"]["post_baseline_origin_profile"] = None
        self.refuses_origin(f, "At most twenty")
        self.assertEqual(len(run(self.origin_fixture(20))["post_baseline_origin_bindings"]), 20)
        self.assertEqual(len(run(self.origin24_fixture())["post_baseline_origin_bindings"]), 24)

    def test111_exact54_profile_requires_strict_schema_count_and_complete_pin(self):
        for fault in ("schema", "extra", "missing", "boolean-count", "float-count",
                      "wrong-count", "pin-list", "pin-extra", "boolean-bytes",
                      "float-bytes", "zero-bytes", "oversize", "numeric-git", "nonhex-sha"):
            with self.subTest(fault=fault):
                f = self.origin54_fixture()
                profile = f["context"]["post_baseline_origin_profile"]
                if fault == "schema":
                    profile["schema"] += ".unknown"
                elif fault == "extra":
                    profile["arbitrary_capacity"] = 100000
                elif fault == "missing":
                    del profile["request_identity"]
                elif fault == "boolean-count":
                    profile["request_count"] = True
                elif fault == "float-count":
                    profile["request_count"] = 54.0
                elif fault == "wrong-count":
                    profile["request_count"] = 55
                elif fault == "pin-list":
                    profile["request_identity"] = []
                elif fault == "pin-extra":
                    profile["request_identity"]["extra"] = False
                elif fault == "boolean-bytes":
                    profile["request_identity"]["bytes"] = True
                elif fault == "float-bytes":
                    profile["request_identity"]["bytes"] = float(profile["request_identity"]["bytes"])
                elif fault == "zero-bytes":
                    profile["request_identity"]["bytes"] = 0
                elif fault == "oversize":
                    profile["request_identity"]["bytes"] = C.MAX_MANIFEST_BYTES + 1
                elif fault == "numeric-git":
                    profile["request_identity"]["git_blob"] = int("1" * 40)
                else:
                    profile["request_identity"]["sha256"] = "g" * 64
                self.refuses_origin(f, "Exact24|Exact54")

    def test112_exact54_binds_last_request_values_and_list_order_but_not_dict_order(self):
        for fault in ("source-path", "payload-sha", "list-order", "whole-pin"):
            with self.subTest(fault=fault):
                f = self.origin54_fixture()
                requests = f["context"]["post_baseline_origins"]
                if fault == "source-path":
                    requests[53]["post_baseline_origin"]["source_path"] += ".different"
                elif fault == "payload-sha":
                    requests[53]["identity"]["sha256"] = "0" * 64
                elif fault == "list-order":
                    requests[24], requests[53] = requests[53], requests[24]
                else:
                    f["context"]["post_baseline_origin_profile"]["request_identity"]["sha256"] = "0" * 64
                self.refuses_origin(f, "Exact54 whole canonical request identity")
        f = self.origin54_fixture()
        original = run(f)
        for row in f["context"]["post_baseline_origins"]:
            row["identity"] = dict(reversed(list(row["identity"].items())))
            row["post_baseline_origin"] = dict(reversed(list(row["post_baseline_origin"].items())))
        f["context"]["post_baseline_origins"] = [
            dict(reversed(list(row.items()))) for row in f["context"]["post_baseline_origins"]]
        self.assertEqual(run(f), original)

    def test113_new_thirty_contexts_cannot_take_existing_baseline_or_addition_owners(self):
        for position in (24, 37, 38, 53):
            for path in ("subject/moved.txt", "reference.txt"):
                with self.subTest(position=position, path=path):
                    f = self.origin54_fixture()
                    request = f["context"]["post_baseline_origins"][position]
                    request["path"] = path
                    request["identity"] = L.ident(f["bodies"][path])
                    request["post_baseline_origin"]["source_blob"] = request["identity"]["git_blob"]
                    self.bind_origin54_profile(f)
                    self.refuses_origin(f, "unique fresh unowned addition")

    def test114_new_guard_and_ffba_requests_still_require_typed_whole_current_payloads(self):
        for position in (37, 38, 53):
            for fault in ("boolean-size", "float-size", "wrong-size", "wrong-sha",
                          "wrong-mode", "wrong-body"):
                with self.subTest(position=position, fault=fault):
                    f = self.origin54_fixture()
                    request = f["context"]["post_baseline_origins"][position]
                    if fault == "boolean-size":
                        request["identity"]["bytes"] = True
                    elif fault == "float-size":
                        request["identity"]["bytes"] = float(request["identity"]["bytes"])
                    elif fault == "wrong-size":
                        request["identity"]["bytes"] += 1
                    elif fault == "wrong-sha":
                        request["identity"]["sha256"] = "0" * 64
                    elif fault == "wrong-mode":
                        request["mode"] = request["post_baseline_origin"]["source_mode"] = "100755"
                    else:
                        f["bodies"][request["path"]] += b"changed\n"
                    self.bind_origin54_profile(f)
                    self.refuses_origin(f, "origin|Origin|payload|Payload")

    def test115_exact54_refuses_duplicate_destinations_sources_and_already_owned_contexts(self):
        f = self.origin54_fixture()
        requests = f["context"]["post_baseline_origins"]
        requests[53]["path"] = requests[38]["path"]
        self.bind_origin54_profile(f)
        self.refuses_origin(f, "unique fresh unowned addition")
        f = self.origin54_fixture()
        requests = f["context"]["post_baseline_origins"]
        for field in ("source_commit", "source_path"):
            requests[53]["post_baseline_origin"][field] = requests[38]["post_baseline_origin"][field]
        self.bind_origin54_profile(f)
        self.refuses_origin(f, "Duplicate original source owner")
        f = self.origin54_fixture()
        requests = copy.deepcopy(f["context"]["post_baseline_origins"])
        body = b"literal previous original context\n"
        identity = L.ident(body)
        origin = copy.deepcopy(requests[53]["post_baseline_origin"])
        origin["source_blob"] = identity["git_blob"]
        f["document"]["new_files"].append({
            "path": "old-owner.json", "blob": identity["git_blob"], "mode": "100644",
            "reason": "Literal existing original owner", "bytes": identity["bytes"],
            "sha256": identity["sha256"], "reference_policy": "historical",
            "immutable_evidence": True, "post_baseline_origin": origin})
        f["bodies"]["old-owner.json"] = body
        refresh(f)
        f["context"]["post_baseline_origins"] = requests
        self.bind_origin54_profile(f)
        before = f["raw"]
        self.refuses_origin(f, "Original source already has an existing owner")
        self.assertEqual(f["raw"], before)

    def test116_exact54_cannot_promote_history_or_accept_extra_authority_fields(self):
        for fault in ("live-policy", "native-field", "authority-field", "numeric-commit",
                      "unsafe-source", "wrong-source-blob", "wrong-source-mode"):
            with self.subTest(fault=fault):
                f = self.origin54_fixture()
                request = f["context"]["post_baseline_origins"][53]
                origin = request["post_baseline_origin"]
                if fault == "live-policy":
                    origin["reference_policy"] = "live"
                elif fault == "native-field":
                    request["native_acceptance"] = True
                elif fault == "authority-field":
                    origin["Root_authority"] = True
                elif fault == "numeric-commit":
                    origin["source_commit"] = int("1" * 40)
                elif fault == "unsafe-source":
                    origin["source_path"] = "../MANIFEST.json"
                elif fault == "wrong-source-blob":
                    origin["source_blob"] = "f" * 40
                else:
                    origin["source_mode"] = "100755"
                self.bind_origin54_profile(f)
                self.refuses_origin(f, "context|Context|source|Source|Unsafe|request")

    def test117_fifty_four_retains_exact96MiB_boundary_and_complete_inverse(self):
        f = self.origin54_fixture()
        result = run(f)
        self.assertEqual(C.MAX_MANIFEST_BYTES, 100663296)
        self.assertEqual(inverse(result["map"], result["map_evidence"]), f["raw"])
        self.assertGreater(len(result["map"]),
                           f["context"]["post_baseline_origin_profile"]["request_identity"]["bytes"])
        with patch.object(C, "MAX_MANIFEST_BYTES", len(result["map"])):
            exact = run(f)
            self.assertEqual(exact["map"], result["map"])
            self.assertEqual(exact["map_evidence"]["maximum_manifest_bytes"], len(result["map"]))
        with patch.object(C, "MAX_MANIFEST_BYTES", len(result["map"]) - 1):
            with self.assertRaisesRegex(ValueError, "Unchanged 96 MiB manifest limit"):
                run(f)
        self.assertEqual(C.MAX_MANIFEST_BYTES, 100663296)

    def test118_absent_default20_and_exact24_outputs_match_the_whole_prior_core(self):
        import origin24_predecessor_core as PREVIOUS
        for f in (fixture(), self.origin_fixture(20), self.origin24_fixture()):
            with self.subTest(count=len(f["context"].get("post_baseline_origins", []))):
                context_before = L.enc(f["context"])
                actual = run(f)
                with patch.dict(run.__globals__, {"C": PREVIOUS}):
                    previous = run(f)
                self.assertEqual(actual, previous)
                self.assertEqual(actual["map"], previous["map"])
                self.assertEqual(L.enc(f["context"]), context_before)
                self.assertEqual(inverse(actual["map"], actual["map_evidence"]), f["raw"])



def fixture_source_gzip(raw):
    value = bytearray(gzip.compress(raw, compresslevel=9, mtime=0))
    value[9] = 255
    return bytes(value)


@contextlib.contextmanager
def source_encoding_fixture():
    f = fixture()
    document = json.loads(run(f)["map"])
    baseline, originals = copy.deepcopy(f["baseline"]), dict(f["originals"])
    priors, finals = {}, {}
    fields = ["path", "kind", "entry_type", "bytes", "sha256", "evidence_status"]
    original_source = b'[ {"scope":"complete original fixture","old":true} ]\n'
    rendered_source = b'[{"scope":"complete current fixture","old":false}]\n'
    for old_path in G.CATALOG:
        path = G.S.SOURCE_PATH if old_path == G.S.LEGACY_PATH else old_path
        if path == G.CSV_PATH:
            old = (",".join(fields) + "\n" + C.MAP_PATH
                   + ",generated-input-binding,generated-input-binding,1,,migration-input-binding-metadata\n").encode()
            new = old
        elif path == G.COMPRESSED:
            old, new = b"\x1f\x8bfixture-old", b"\x1f\x8bfixture-new"
        elif path == G.S.SOURCE_PATH:
            old, new = original_source, fixture_source_gzip(rendered_source)
        else:
            old, new = b"old generated\n", b"new generated\n"
        priors[path] = {"body": old, "mode": "100644"}
        finals[path] = new
        baseline[old_path], originals[old_path] = tuple_for(old), old
    raw = L.enc(document)
    lookup = {L.ident(body)["git_blob"]: body for body in originals.values()}
    context = copy.deepcopy(f["context"])
    selector = copy.deepcopy(G.S.TRANSITION)
    selector["original"] = selector["prior"] = L.ident(original_source)
    context["catalog_source_encoding"] = selector
    generator = ("FILE_FIELDS = " + repr(fields) + "\n").encode()
    with patch.object(G.S, "TRANSITION", selector):
        state = G.capture(raw, baseline, "catalog", priors, context,
                          lookup.__getitem__, C, B, L, P, A)
        yield {"state": state, "raw": raw, "baseline": baseline, "originals": originals,
               "priors": priors, "finals": finals, "context": context,
               "lookup": lookup, "generator": generator, "rendered": rendered_source}


def recapture_source(f, *, raw=None, priors=None, baseline=None, context=None, reader=None):
    return G.capture(f["raw"] if raw is None else raw,
                     f["baseline"] if baseline is None else baseline, "catalog",
                     f["priors"] if priors is None else priors,
                     f["context"] if context is None else context,
                     f["lookup"].__getitem__ if reader is None else reader, C, B, L, P, A)


def close_source_encoding(f):
    return G.close_family(f["state"], f["finals"], f["generator"], C, B, L, P, A)


def replay_binary_pair(before, after, proof):
    offset, suffix = proof["offset"], proof["unchanged_suffix_bytes"]
    old_end = len(before) - suffix if suffix else len(before)
    new_end = len(after) - suffix if suffix else len(after)
    old = base64.b64decode(proof["old_middle_base64"], validate=True)
    new = base64.b64decode(proof["new_middle_base64"], validate=True)
    if before[offset:old_end] != old or after[offset:new_end] != new:
        raise AssertionError("Complete binary middle")
    return (before[:offset] + new + before[old_end:],
            after[:offset] + old + after[new_end:])


class SourceCatalogBindingTests(unittest.TestCase):
    def test119_legacy_domains_remain_literal_without_selected_encoding(self):
        context = {"unrelated": {"retained": True}}
        before = copy.deepcopy(context)
        self.assertEqual(G.selected_domains(context), G.FAMILIES)
        self.assertEqual(G.FAMILIES["catalog"], G.CATALOG)
        self.assertIn(G.S.LEGACY_PATH, G.CATALOG)
        self.assertNotIn(G.S.SOURCE_PATH, G.CATALOG)
        self.assertEqual(context, before)

    def test120_first_encoding_keeps_the_exact_original_owner(self):
        with source_encoding_fixture() as f:
            source = next(s for s in f["state"]["sources"] if s["path"] == G.S.SOURCE_PATH)
            self.assertTrue(source["relocating"])
            self.assertEqual(source["previous_path"], G.S.LEGACY_PATH)
            self.assertEqual(source["original_path"], G.S.LEGACY_PATH)
            self.assertEqual(source["original"], f["originals"][G.S.LEGACY_PATH])
            result = close_source_encoding(f)
            document = json.loads(result["map"])
            move = next(r for r in document["moves"] if r["old_path"] == G.S.LEGACY_PATH)
            edit = next(r for r in document["edits"] if r["path"] == G.S.SOURCE_PATH)
            self.assertEqual(move["new_path"], G.S.SOURCE_PATH)
            self.assertEqual(move["old_blob"], L.ident(source["original"])["git_blob"])
            self.assertEqual(move["new_blob"], edit["new_blob"])
            self.assertEqual(move["catalog_source_encoding"], f["context"]["catalog_source_encoding"])

    def test121_encoding_preserves_whole_map_and_every_prior_row_inverse(self):
        with source_encoding_fixture() as f:
            result = close_source_encoding(f)
            self.assertEqual(inverse(result["map"], result["map_evidence"]), f["raw"])
            before, after = json.loads(f["raw"]), json.loads(result["map"])
            for name in C.COLLECTIONS:
                self.assertEqual(after[name][:len(before[name])], before[name])
            self.assertEqual(after["unrelated_history"], before["unrelated_history"])

    def test122_both_complete_binary_pairs_reconstruct_every_original_byte(self):
        with source_encoding_fixture() as f:
            result = close_source_encoding(f)
            proof = next(p for p in result["payload_patches"] if p["path"] == G.S.SOURCE_PATH)
            final = result["finals"][G.S.SOURCE_PATH]
            original = f["originals"][G.S.LEGACY_PATH]
            for key, before in (("original_to_current", original), ("prior_to_current", original)):
                forward, restored = replay_binary_pair(before, final, proof[key])
                self.assertEqual(forward, final)
                self.assertEqual(restored, before)
            self.assertTrue(proof["path_transition"]["original_owner_preserved"])
            self.assertEqual(G.S.decode_source_catalog(final), f["rendered"])

    def test123_second_unchanged_sweep_keeps_complete_map_bytes_literal(self):
        with source_encoding_fixture() as f:
            first = close_source_encoding(f)
            priors = {p: {"body": b, "mode": "100644"} for p, b in first["finals"].items()}
            state = recapture_source(f, raw=first["map"], priors=priors)
            second = G.close_family(state, first["finals"], f["generator"], C, B, L, P, A)
            self.assertEqual(second["map"], first["map"])
            self.assertEqual(second["finals"], first["finals"])
            self.assertFalse(second["source_catalog_pair"]["relocating"])
            self.assertEqual(second["source_catalog_pair"]["previous_path"], G.S.SOURCE_PATH)

    def test124_wrong_first_preimage_or_mode_is_refused(self):
        with source_encoding_fixture() as f:
            for fault in ("body", "mode"):
                priors = copy.deepcopy(f["priors"])
                if fault == "body":
                    priors[G.S.SOURCE_PATH]["body"] += b"changed"
                else:
                    priors[G.S.SOURCE_PATH]["mode"] = "100755"
                with self.subTest(fault=fault), self.assertRaises(ValueError):
                    recapture_source(f, priors=priors)

    def test125_selector_rejects_bool_float_unknown_and_unbound_fields(self):
        with source_encoding_fixture() as f:
            for field, value in (("physical_byte_limit", True), ("decoded_byte_limit", 2147483648.0),
                                 ("native_acceptance", True), ("extra", "not admitted"),
                                 ("original", None)):
                context = copy.deepcopy(f["context"])
                context["catalog_source_encoding"][field] = value
                with self.subTest(field=field), self.assertRaises(ValueError):
                    recapture_source(f, context=context)

    def test126_encoding_cannot_take_an_existing_addition_owner(self):
        with source_encoding_fixture() as f:
            document = json.loads(f["raw"])
            document["new_files"].append({"path": G.S.SOURCE_PATH, "mode": "100644",
                                         "blob": L.ident(f["priors"][G.S.SOURCE_PATH]["body"])["git_blob"],
                                         "reason": "Conflicting owned fixture"})
            with self.assertRaises(ValueError):
                recapture_source(f, raw=L.enc(document))

    def test127_wrong_original_owner_and_missing_original_body_refuse(self):
        with source_encoding_fixture() as f:
            baseline = copy.deepcopy(f["baseline"])
            baseline[G.S.LEGACY_PATH] = tuple_for(b"wrong original\n")
            with self.assertRaises(ValueError):
                recapture_source(f, baseline=baseline)
            with self.assertRaises(ValueError):
                recapture_source(f, reader=lambda sha: b"wrong original\n")

    def test128_physical_capture_requires_exactly_one_encoding(self):
        with source_encoding_fixture() as f:
            for present in (set(), {G.S.LEGACY_PATH, G.S.SOURCE_PATH}):
                with self.subTest(present=present), self.assertRaises(ValueError):
                    G.capture_names(f["context"], present)
            old = G.capture_names(f["context"], {G.S.LEGACY_PATH})
            new = G.capture_names(f["context"], {G.S.SOURCE_PATH})
            self.assertEqual(old[G.S.SOURCE_PATH], G.S.LEGACY_PATH)
            self.assertEqual(new[G.S.SOURCE_PATH], G.S.SOURCE_PATH)
            self.assertEqual(set(old), set(new))

    def test129_actual_cli_capture_maps_the_old_regular_path_only(self):
        with source_encoding_fixture() as f, tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            old = root / G.S.LEGACY_PATH
            old.parent.mkdir(parents=True)
            old.write_bytes(f["originals"][G.S.LEGACY_PATH])
            domains = G.selected_domains(f["context"])
            names = CLI.capture_paths(root, domains, f["context"], G)
            self.assertEqual(names[G.S.SOURCE_PATH], G.S.LEGACY_PATH)
            self.assertEqual(len(names), 19)
            (root / G.S.SOURCE_PATH).write_bytes(f["finals"][G.S.SOURCE_PATH])
            with self.assertRaises(ValueError):
                CLI.capture_paths(root, domains, f["context"], G)

    def test130_corrupt_crc_truncated_or_trailing_afterimage_refuses(self):
        with source_encoding_fixture() as f:
            good = f["finals"][G.S.SOURCE_PATH]
            changed = bytearray(good)
            changed[-8] ^= 1
            for bad in (bytes(changed), good[:-1], good + b"x"):
                finals = dict(f["finals"])
                finals[G.S.SOURCE_PATH] = bad
                with self.subTest(size=len(bad)), self.assertRaises(ValueError):
                    G.close_family(f["state"], finals, f["generator"], C, B, L, P, A)

    def test131_encoding_keeps_manifest_cap_and_three_csv_corrections(self):
        with source_encoding_fixture() as f:
            result = close_source_encoding(f)
            self.assertEqual(C.MAX_MANIFEST_BYTES, 100663296)
            self.assertEqual(A.MAX_CORRECTIONS, 3)
            self.assertLessEqual(len(result["size_corrections"]), 3)
            with patch.object(C, "MAX_MANIFEST_BYTES", len(result["map"]) - 1):
                with self.assertRaises(ValueError):
                    close_source_encoding(f)

    def test132_only_the_existing_map_size_csv_cell_changes_after_render(self):
        with source_encoding_fixture() as f:
            result = close_source_encoding(f)
            self.assertEqual(len(result["finals"]), 14)
            for path, body in f["finals"].items():
                if path != G.CSV_PATH:
                    self.assertEqual(result["finals"][path], body)
            size, _, _, _ = A.csv_size_cell(result["finals"][G.CSV_PATH],
                                            A.fields_from_generator(f["generator"]), C.MAP_PATH)
            self.assertEqual(size, len(result["map"]))

    def test133_receipt_binds_physical_and_decoded_whole_identities(self):
        with source_encoding_fixture() as f:
            result = close_source_encoding(f)
            pair = result["source_catalog_pair"]
            self.assertEqual(pair["current"], L.ident(result["finals"][G.S.SOURCE_PATH]))
            self.assertEqual(pair["decoded"]["logical"], L.ident(f["rendered"]))
            self.assertTrue(pair["decoded"]["complete_byte_inverse"])
            self.assertFalse(pair["decoded"]["renderer_bytes_compared"])

    def test134_changed_second_sweep_keeps_first_and_original_full_inverses(self):
        with source_encoding_fixture() as f:
            first = close_source_encoding(f)
            priors = {p: {"body": b, "mode": "100644"} for p, b in first["finals"].items()}
            state = recapture_source(f, raw=first["map"], priors=priors)
            finals = dict(first["finals"])
            finals[G.S.SOURCE_PATH] = fixture_source_gzip(b'[{"scope":"later complete bytes"}]\n')
            later = G.close_family(state, finals, f["generator"], C, B, L, P, A)
            proof = next(p for p in later["payload_patches"] if p["path"] == G.S.SOURCE_PATH)
            self.assertEqual(replay_binary_pair(first["finals"][G.S.SOURCE_PATH],
                                               later["finals"][G.S.SOURCE_PATH],
                                               proof["prior_to_current"])[1],
                             first["finals"][G.S.SOURCE_PATH])
            self.assertEqual(replay_binary_pair(f["originals"][G.S.LEGACY_PATH],
                                               later["finals"][G.S.SOURCE_PATH],
                                               proof["original_to_current"])[1],
                             f["originals"][G.S.LEGACY_PATH])
            self.assertEqual(inverse(later["map"], later["map_evidence"]), first["map"])

    def test135_unchanged_public_consumer_restores_the_exact_original_json(self):
        with source_encoding_fixture() as f, tempfile.TemporaryDirectory() as temporary:
            result = close_source_encoding(f)
            root = Path(temporary)
            path = root / G.S.SOURCE_PATH
            path.parent.mkdir(parents=True)
            path.write_bytes(result["finals"][G.S.SOURCE_PATH])
            migration = P.PhysicalMigration(root, json.loads(result["map"]))
            baseline = {p: (row["git_blob"], row["mode"], row["type"])
                        for p, row in f["baseline"].items()}
            with patch.object(migration, "_tree", return_value=baseline), \
                    patch.object(migration, "_original_blob",
                                 side_effect=lambda old, row: f["lookup"][row["old_blob"]]):
                self.assertEqual(migration.read_before(G.S.LEGACY_PATH),
                                 f["originals"][G.S.LEGACY_PATH])
                self.assertEqual(migration.read_before(G.S.SOURCE_PATH),
                                 f["originals"][G.S.LEGACY_PATH])
            self.assertEqual(P._GENERATED_COMPRESSED, {G.COMPRESSED})

    def test136_existing_encoding_requires_the_original_exact_move_selector(self):
        with source_encoding_fixture() as f:
            first = close_source_encoding(f)
            priors = {p: {"body": b, "mode": "100644"} for p, b in first["finals"].items()}
            document = json.loads(first["map"])
            move = next(r for r in document["moves"] if r["old_path"] == G.S.LEGACY_PATH)
            move.pop("catalog_source_encoding")
            with self.assertRaises(ValueError):
                recapture_source(f, raw=L.enc(document), priors=priors)

    def test137_complete_binding_payload_uses_literal_multipart_evidence(self):
        with tempfile.TemporaryDirectory() as temporary, patch.object(CLI, "MAX_BLOB", 4096):
            evidence = CLI.Evidence(Path(temporary) / "evidence", Path(temporary) / "repository")
            value = {"payload_patches": [{"whole": "retained" * 3000}],
                     "native_acceptance": False}
            evidence.large_json("binding.json", value)
            descriptor = json.loads((evidence.root / "binding.json").read_bytes())
            self.assertEqual(descriptor["original_name"], "binding.json")
            joined = b"".join((evidence.root / row["file"]).read_bytes()
                              for row in descriptor["parts"])
            self.assertEqual(joined, CLI.encode(value))
            self.assertEqual(CLI.identity(joined), descriptor["whole"])
            self.assertTrue(descriptor["complete_byte_inverse"])

    def test138_encoding_binding_invokes_no_command_or_native_acceptance(self):
        with source_encoding_fixture() as f:
            with patch.object(subprocess, "run", side_effect=AssertionError("No commands")), \
                    patch.object(subprocess, "check_output", side_effect=AssertionError("No commands")):
                result = close_source_encoding(f)
            self.assertFalse(result["native_acceptance"])
            self.assertFalse(result["map_written"])
            self.assertIsNone(result["public_validator_result"])
            self.assertFalse(result["catalog_render_called_by_binder"])


if __name__ == "__main__":
    unittest.main(verbosity=2)

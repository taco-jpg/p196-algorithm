"""Owned, offline cases for public manifest reconciliation and family binding.

All repositories and payloads below are temporary fixtures. These tests invoke
the unchanged public preservation primitives; no original network or native
verification is requested.
"""
import copy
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


if __name__ == "__main__":
    unittest.main(verbosity=2)

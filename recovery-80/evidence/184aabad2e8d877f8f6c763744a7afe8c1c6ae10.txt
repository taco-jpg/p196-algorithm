"""Separate record-encoding cases. No original endpoint or production grant.

Older case files remain literal and run in a separate unfiltered suite.
Case34 exercises the actual streaming aggregate limit without retaining rows.
"""
import base64
import copy
import gzip
import json
import struct
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
import catalog_source_payload as S
import manifest_record_codec as E
import maintenance_preservation_map as B
import maintenance_preservation_edits as L
import physical_migration as P
import checkpoint_history as CH
import historical_origins as H
import maintenance_history_accounting as A
import public_manifest_rebind_core as C
import public_manifest_record_encoding as R
import public_generated_manifest_binding as G
import test_public_manifest_rebinding as T

FIXTURE_REVIEW = L.ident(b"synthetic encoding fixture review, no production authority\n")
SCOPE = {"inspected_commit": "a" * 40, "target_commit": "b" * 40,
         "current_inventory": L.ident(b"synthetic complete inventory\n")}


def fixture():
    return {"schema_version": 1, "base_commit": C.BASE_COMMIT,
            "unrelated_history": {"failed": ["UNENTERED", "FAILED"], "accepted": False},
            "moves": [{"old_path": "before.txt", "new_path": "after.txt",
                       "old_blob": "1" * 40, "new_blob": "2" * 40,
                       "old_mode": "100644", "new_mode": "100644",
                       "reason": "Synthetic complete moved source",
                       "note": "retain the entire original row " * 64}],
            "edits": [{"path": "after.txt", "old_blob": "1" * 40,
                       "new_blob": "2" * 40, "content_edits": [],
                       "reason": "Synthetic complete edited source",
                       "note": "complete old edit coordinates " * 64}],
            "new_files": [{"path": "added.txt", "blob": "3" * 40,
                           "mode": "100644", "reason": "Synthetic added source",
                           "note": "all historical fields " * 64}]}


def inspected(raw, replacements=None, appends=None):
    return C.inspect_row_formatting(raw, {} if replacements is None else replacements,
        {} if appends is None else appends, B, L, SCOPE)


def selected(raw, inspection):
    result = R.proposal(raw, inspection, B, L)
    result["selection_status"] = "ROOT_SELECTED_EXACT_RECORD_GZIP"
    result["Root_review"] = copy.deepcopy(FIXTURE_REVIEW)
    return result


def encoded(raw=None, replacements=None, appends=None):
    raw = L.enc(fixture()) if raw is None else raw
    replacements = {} if replacements is None else replacements
    appends = {} if appends is None else appends
    inspection = inspected(raw, replacements, appends)
    selection = selected(raw, inspection)
    after, proof = R.splice_records(raw, replacements, appends, B, L,
        lambda row: C.render_compact_row(row, L),
        lambda body, row: C.exact_row_preimage(body, row, L),
        selection=selection, inspection=inspection)
    return raw, after, proof, selection


def envelope(zipped):
    return (b'    {\n      "' + E.KEY.encode("ascii") + b'":'
            + json.dumps(base64.b64encode(zipped).decode("ascii")).encode("ascii")
            + b"\n    }")


def deterministic(raw):
    body = gzip.compress(raw, compresslevel=9, mtime=0)
    return body[:9] + b"\xff" + body[10:]


def replay(raw, spans):
    pieces, cursor = [], 0
    for row in spans:
        start = row["offset"]
        old, new = row["before"].encode("utf-8"), row["after"].encode("utf-8")
        if start < cursor or raw[start:start + len(old)] != old:
            raise AssertionError("Complete exact splice preimage")
        pieces.extend((raw[cursor:start], new))
        cursor = start + len(old)
    return b"".join(pieces + [raw[cursor:]])


class RecordEncodingCases(unittest.TestCase):
    def test01_original_unicode_whitespace_order_bytes(self):
        raw = ('    {\n      "z": "你好", "a": [1, 2], "tail": "  retain  "\n    }').encode()
        packed = E.pack_record(raw)
        self.assertEqual(E.decode_record(packed)[0], raw)
        self.assertEqual(list(E.decode_record(packed)[1]), ["z", "a", "tail"])

    def test02_literal_shared_codec_and_all_caps(self):
        self.assertEqual((E.PHYSICAL_LIMIT, E.RECORD_LIMIT, E.AGGREGATE_LIMIT),
                         (100663296, 100663296, 2147483648))
        self.assertEqual((S.PHYSICAL_LIMIT, S.DECODED_LIMIT), (100663296, 2147483648))
        self.assertEqual(S.HEADER, b"\x1f\x8b\x08\x00\x00\x00\x00\x00\x02\xff")
        self.assertEqual(A.MAX_CORRECTIONS, 3)

    def test03_complete_original_three_part_identity(self):
        raw = L.render_row(fixture()["moves"][0])
        self.assertEqual(E.identity(E.decode_record(E.pack_record(raw))[0]), L.ident(raw))

    def test04_unencoded_behavior_stays_identical(self):
        raw = L.enc(fixture())
        self.assertEqual(list(B.events(raw)), list(B._legacy_events(raw)))
        self.assertEqual(P.migration_document(raw), json.loads(raw))
        self.assertEqual(E.read_document(raw), json.loads(raw))

    def test05_complete_splice_forward_inverse(self):
        before, after, proof, _ = encoded()
        self.assertEqual(replay(before, proof["forward"]), after)
        self.assertEqual(replay(after, proof["inverse"]), before)
        self.assertTrue(proof["whole_inverse_exact"])

    def test06_complete_decoded_event_equality(self):
        before, after, _, _ = encoded()
        self.assertEqual([B.decoded(e) for e in B.events(before)],
                         [B.decoded(e) for e in B.events(after)])

    def test07_exact_original_map_bytes_are_recovered(self):
        before, after, _, _ = encoded()
        self.assertEqual(E.restore_logical_bytes(after, B._legacy_events), before)

    def test08_replacement_is_current_plain_and_disjoint(self):
        row = copy.deepcopy(fixture()["edits"][0]); row["new_blob"] = "4" * 40
        before, after, proof, selection = encoded(replacements={("edits", 0): row})
        self.assertNotIn(("edits", 0), {(r["collection"], r["index"]) for r in selection["rows"]})
        event = next(e for e in B.events(after) if e[:3] == ("row", "edits", 0))
        self.assertEqual(event[3], row)
        self.assertEqual(after[event[4]:event[5]], C.render_compact_row(row, L))
        self.assertEqual(replay(after, proof["inverse"]), before)

    def test09_append_preserves_every_current_field(self):
        new = {"path": "later.txt", "blob": "4" * 40, "mode": "100644",
               "status": "PENDING", "history": ["all", "retained"]}
        before, after, proof, _ = encoded(appends={"new_files": [new]})
        event = next(e for e in B.events(after) if e[:3] == ("row", "new_files", 1))
        self.assertEqual(event[3], new)
        self.assertEqual(after[event[4]:event[5]], C.render_compact_row(new, L))
        self.assertEqual(replay(after, proof["inverse"]), before)

    def test10_later_semantic_update_uses_literal_existing_writer(self):
        _, before, _, _ = encoded()
        row = copy.deepcopy(fixture()["moves"][0]); row["new_blob"] = "5" * 40
        after, proof = C.splice_records(before, {("moves", 0): row}, {}, B, L)
        event = next(e for e in B.events(after) if e[:3] == ("row", "moves", 0))
        self.assertEqual(after[event[4]:event[5]], C.render_compact_row(row, L))
        self.assertNotIn(E.KEY, json.loads(after[event[4]:event[5]]))
        self.assertEqual(replay(after, proof["inverse"]), before)

    def test11_unselected_encoded_rows_remain_byte_literal(self):
        _, before, _, _ = encoded()
        row = copy.deepcopy(fixture()["moves"][0]); row["new_blob"] = "5" * 40
        after, _ = C.splice_records(before, {("moves", 0): row}, {}, B, L)
        a = next(e for e in B.events(before) if e[:3] == ("row", "edits", 0))
        b = next(e for e in B.events(after) if e[:3] == ("row", "edits", 0))
        self.assertEqual(before[a[4]:a[5]], after[b[4]:b[5]])

    def test12_exact_logical_row_search_and_preimage(self):
        _, raw, _, _ = encoded()
        row = fixture()["new_files"][0]
        found = L.selected_row_preimage(raw, row)
        self.assertEqual(E.decode_record(found)[1], row)
        self.assertTrue(L.exact_row_preimage(found, row))

    def test13_wrong_logical_preimage_is_refused(self):
        row = fixture()["moves"][0]; raw = E.pack_record(L.render_row(row))
        changed = copy.deepcopy(row); changed["new_blob"] = "6" * 40
        self.assertFalse(L.exact_row_preimage(raw, changed))

    def test14_duplicate_decoded_record_keys_refused(self):
        raw = b'    {\n      "path":"one","path":"two"\n    }'
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            E.decode_record(envelope(deterministic(raw)))

    def test15_duplicate_physical_envelope_keys_refused(self):
        text = json.loads(E.pack_record(L.render_row({"path": "one"})))[E.KEY]
        raw = ('    {\n      "' + E.KEY + '":"' + text + '","' + E.KEY
               + '":"' + text + '"\n    }').encode()
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            E.decode_record(raw)

    def test16_duplicate_complete_document_key_refused(self):
        _, raw, _, _ = encoded()
        raw = raw.replace(b'  "schema_version": 1,\n',
                          b'  "schema_version": 1,\n  "schema_version": 1,\n', 1)
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            E.read_document(raw)

    def test17_duplicate_plain_row_keys_in_encoded_document_refused(self):
        _, raw, _, _ = encoded()
        start = raw.index(b'  "edits": [\n') + len(b'  "edits": [\n')
        end = raw.index(b"\n    }", start) + len(b"\n    }")
        raw = raw[:start] + b'    {\n      "path":"x","path":"y"\n    }' + raw[end:]
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            E.read_document(raw)

    def test18_nonfinite_decoded_values_refused(self):
        with self.assertRaisesRegex(ValueError, "Non-finite"):
            E.decode_record(envelope(deterministic(b'{"path":"x","value":NaN}')))

    def test19_noncanonical_base64_padding_refused(self):
        value = json.loads(E.pack_record(L.render_row({"path": "x"})))[E.KEY] + "="
        raw = ('    {\n      "' + E.KEY + '":"' + value + '"\n    }').encode()
        with self.assertRaises(ValueError):
            E.decode_record(raw)

    def test20_invalid_base64_character_refused(self):
        raw = ('    {\n      "' + E.KEY + '":"!not-base64"\n    }').encode()
        with self.assertRaisesRegex(ValueError, "base64"):
            E.decode_record(raw)

    def test21_nonascii_base64_refused(self):
        raw = ('    {\n      "' + E.KEY + '":"你好"\n    }').encode()
        with self.assertRaisesRegex(ValueError, "ASCII"):
            E.decode_record(raw)

    def test22_second_gzip_member_refused(self):
        a = deterministic(L.render_row({"path": "one"}))
        b = deterministic(L.render_row({"path": "two"}))
        with self.assertRaises(ValueError):
            E.decode_record(envelope(a + b))

    def test23_trailing_gzip_bytes_refused(self):
        raw = deterministic(L.render_row({"path": "one"}))
        with self.assertRaises(ValueError):
            E.decode_record(envelope(raw + b"trailing"))

    def test24_bad_crc_refused(self):
        raw = bytearray(deterministic(L.render_row({"path": "one"}))); raw[-8] ^= 1
        with self.assertRaisesRegex(ValueError, "CRC|stream"):
            E.decode_record(envelope(bytes(raw)))

    def test25_truncated_gzip_refused(self):
        raw = deterministic(L.render_row({"path": "one"}))
        with self.assertRaises(ValueError):
            E.decode_record(envelope(raw[:-5]))

    def test26_noncanonical_gzip_header_refused(self):
        raw = bytearray(deterministic(L.render_row({"path": "one"}))); raw[9] = 3
        with self.assertRaisesRegex(ValueError, "deterministic"):
            E.decode_record(envelope(bytes(raw)))

    def test27_declared_record_size_over96mib_refused(self):
        raw = deterministic(L.render_row({"path": "one"}))
        raw = raw[:-4] + struct.pack("<I", E.RECORD_LIMIT + 1)
        with self.assertRaisesRegex(ValueError, "record object limit"):
            E.decode_record(envelope(raw))

    def test28_declared_size_below_actual_refused_during_decode(self):
        raw = deterministic(L.render_row({"path": "one"}))
        raw = raw[:-4] + struct.pack("<I", 1)
        with self.assertRaises(ValueError):
            E.decode_record(envelope(raw))

    def test29_decoded_nonobjects_and_empty_object_refused(self):
        for raw in (b"[]", b"{}", b"null", b"false"):
            with self.subTest(raw=raw), self.assertRaises(ValueError):
                E.decode_record(envelope(deterministic(raw)))

    def test30_nested_transport_record_refused(self):
        raw = json.dumps({E.KEY: "not a logical row"}).encode()
        with self.assertRaisesRegex(ValueError, "nested"):
            E.decode_record(envelope(deterministic(raw)))

    def test31_unmarked_encoded_record_refused(self):
        doc = fixture()
        doc["moves"][0] = json.loads(E.pack_record(L.render_row(doc["moves"][0])))
        with self.assertRaisesRegex(ValueError, "explicit"):
            E.read_document(L.enc(doc))

    def test32_changed_profile_or_boolean_limit_refused(self):
        for field, value in (("schema", "other"), ("physical_byte_limit", True),
                             ("decoded_document_byte_limit", 2147483649)):
            profile = copy.deepcopy(E.PROFILE); profile[field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                E.selected_profile(profile)

    def test33_profile_must_be_exact_final_field_once(self):
        _, raw, _, _ = encoded()
        for bad in (raw.replace(E.marker_bytes(), E.marker_bytes() * 2),
                    raw[:-3] + b',\n  "later": 1\n}\n'):
            with self.subTest(size=len(bad)), self.assertRaises(ValueError):
                E.read_document(bad)

    def test34_actual_streamed_2gib_aggregate_overrun_refused(self):
        logical = L.render_row({"payload": "x" * (5 * 1048576)})
        packed = E.pack_record(logical)
        count = E.AGGREGATE_LIMIT // len(logical) + 1
        raw = (b'{\n  "moves": [\n' + b",\n".join([packed] * count)
               + b'\n  ],\n  "edits": [],\n  "new_files": []'
               + E.marker_bytes() + b"\n}\n")
        self.assertLess(len(raw), E.PHYSICAL_LIMIT)
        with self.assertRaisesRegex(ValueError, "aggregate"):
            for _ in E.events(raw, B._legacy_events):
                pass

    def test35_proposal_issues_no_external_selection(self):
        raw = L.enc(fixture()); proposal = R.proposal(raw, inspected(raw), B, L)
        self.assertEqual(proposal["selection_status"], "UNSELECTED")
        self.assertIsNone(proposal["Root_review"])
        self.assertFalse(proposal["map_written"]); self.assertFalse(proposal["native_acceptance"])
        with self.assertRaises(ValueError):
            R.checked_selection(raw, inspected(raw), proposal, B, L)

    def test36_changed_source_scope_or_identity_refuses_selection(self):
        raw = L.enc(fixture()); inspection = inspected(raw); original = selected(raw, inspection)
        for field in ("source_map", "scope", "rows_identity"):
            bad = copy.deepcopy(original)
            if field == "scope":
                bad[field]["target_commit"] = "c" * 40
            else:
                bad[field]["sha256"] = "0" * 64
            with self.subTest(field=field), self.assertRaises(ValueError):
                R.checked_selection(raw, inspection, bad, B, L)

    def test37_missing_duplicate_reordered_rows_refused(self):
        raw = L.enc(fixture()); inspection = inspected(raw); original = selected(raw, inspection)
        for rows in (original["rows"][:-1], original["rows"] + original["rows"][:1],
                     list(reversed(original["rows"]))):
            bad = copy.deepcopy(original); bad["rows"] = rows
            with self.subTest(rows=len(rows)), self.assertRaises(ValueError):
                R.checked_selection(raw, inspection, bad, B, L)

    def test38_legacy_whitespace_proposal_cannot_authorize_encoding(self):
        raw = L.enc(fixture()); inspection = inspected(raw)
        old = C.propose_row_format_selection(inspection,
            [{"collection": r["collection"], "index": r["index"]}
             for r in inspection["eligible_rows"]], L)
        with self.assertRaises(ValueError):
            R.checked_selection(raw, inspection, old, B, L)

    def test39_existing_encoding_cannot_gain_implicit_new_profile(self):
        _, after, _, selection = encoded()
        with self.assertRaises(ValueError):
            R.splice_records(after, {}, {}, B, L, lambda r: C.render_compact_row(r, L),
                lambda b, r: C.exact_row_preimage(b, r, L),
                selection=selection, inspection=inspected(L.enc(fixture())))

    def test40_physical_validator_receives_complete_logical_records(self):
        _, raw, _, _ = encoded()
        with tempfile.TemporaryDirectory() as temporary:
            migration = P.PhysicalMigration(Path(temporary), P.migration_document(raw))
            self.assertEqual(migration.document, fixture())
            self.assertEqual(set(migration.moves), {"before.txt"})
            self.assertEqual(set(migration.edits), {"after.txt"})
            self.assertEqual(set(migration.new_files), {"added.txt"})

    def test41_all_failed_statuses_and_unknown_fields_preserved(self):
        before, after, _, _ = encoded()
        self.assertEqual(P.migration_document(after), json.loads(before))
        self.assertEqual(P.migration_document(after)["unrelated_history"],
                         {"failed": ["UNENTERED", "FAILED"], "accepted": False})
        self.assertEqual(H.HistoricalOrigins(json.loads(after)).rows(),
                         H.HistoricalOrigins(json.loads(before)).rows())

    def test42_historical_table_is_literal_not_an_encoding_target(self):
        document = fixture(); document["historical_origins"] = []
        before, after, _, _ = encoded(L.enc(document))
        self.assertEqual(P.migration_document(after)["historical_origins"], [])
        self.assertIn(b'  "historical_origins": []', after)
        self.assertEqual(E.restore_logical_bytes(after, B._legacy_events), before)

    def test43_unselected_old_splicer_remains_literal(self):
        raw = L.enc(fixture())
        row = copy.deepcopy(fixture()["moves"][0]); row["new_blob"] = "8" * 40
        after, evidence = C.splice_records(raw, {("moves", 0): row}, {}, B, L)
        self.assertFalse(E.has_marker(after)); self.assertNotIn("record_encoding", evidence)
        self.assertEqual(json.loads(after)["moves"][0], row)

    def test44_existing_generated_family_csv_solver_closes_encoded_map(self):
        with T.source_encoding_fixture() as f:
            first = T.close_source_encoding(f)
            _, packed, _, _ = encoded(first["map"])
            priors = {p: {"body": b, "mode": "100644"} for p, b in first["finals"].items()}
            state = G.capture(packed, f["baseline"], "catalog", priors, f["context"],
                              f["lookup"].__getitem__, C, B, L, P, A)
            finals = dict(first["finals"])
            finals["docs/RESEARCH_INDEX.md"] += b"new complete generated navigation\n"
            result = G.close_family(state, finals, f["generator"], C, B, L, P, A)
            size, _, _, _ = A.csv_size_cell(result["finals"][G.CSV_PATH],
                A.fields_from_generator(f["generator"]), C.MAP_PATH)
            self.assertEqual(size, len(result["map"]))
            self.assertLessEqual(len(result["size_corrections"]), 3)
            self.assertFalse(result["catalog_render_called_by_binder"])
            self.assertTrue(result["all_other_generated_bytes_literal"])

    def test45_existing_overlay_update_retains_complete_inverse(self):
        _, before, _, _ = encoded()
        row = fixture()["new_files"][0]
        after_row = copy.deepcopy(row); after_row["blob"] = "9" * 40
        with tempfile.TemporaryDirectory() as temporary:
            packet = Path(temporary); a, b = L.enc(row), L.enc(after_row)
            (packet / "before.json").write_bytes(a); (packet / "after.json").write_bytes(b)
            overlay = {"base_commit": C.BASE_COMMIT, "operations": [{
                "collection": "new_files", "selector": {"path": row["path"]},
                "operation": "replace",
                "before": {"file": "before.json", "identity": L.ident(a)},
                "after": {"file": "after.json", "identity": L.ident(b)}}]}
            after, evidence = L.map_update(before, overlay, packet)
            self.assertEqual(P.migration_document(after)["new_files"][0], after_row)
            self.assertEqual(replay(after, evidence["inverse"]), before)
            self.assertTrue(evidence["decoded_update_matches_independent_expected_json"])

    def test46_checkpoint_selection_sees_original_decoded_filenames(self):
        document = fixture()
        document["moves"][0]["old_path"] = "old/manifest.json"
        document["moves"][0]["new_path"] = "history/data.json"
        _, raw, _, _ = encoded(L.enc(document))
        self.assertEqual(CH.selected_manifests(json.loads(raw), {"history/data.json"}),
                         {"history/data.json": "old/manifest.json"})

    def test47_codec_and_splicer_are_process_network_free(self):
        import socket
        import subprocess
        with patch.object(socket, "socket", side_effect=AssertionError("No network")), \
                patch.object(subprocess, "run", side_effect=AssertionError("No process")), \
                patch.object(subprocess, "Popen", side_effect=AssertionError("No process")):
            before, after, proof, _ = encoded()
            self.assertEqual(replay(after, proof["inverse"]), before)
            self.assertEqual(E.restore_logical_bytes(after, B._legacy_events), before)

    def test48_explicit_per_chunk_overrun_refuses_before_final_join(self):
        logical = L.render_row({"path": "one"})
        raw = E.pack_record(logical)
        produced = []
        def incorrect_chunks(_):
            produced.append("first")
            yield logical
            produced.append("overrun")
            yield b"!"
            produced.append("must-not-reach")
            yield b"unreachable"
        with patch.object(S, "decoded_chunks", incorrect_chunks):
            with self.assertRaisesRegex(ValueError, "Every record chunk"):
                E.decode_record(raw)
        self.assertEqual(produced, ["first", "overrun"])
        self.assertEqual(unittest.defaultTestLoader.loadTestsFromModule(T).countTestCases(), 138)


    def test49_last_encoded_rows_retire_profile_through_current_core(self):
        for count in (1, 3):
            with self.subTest(encoded_rows=count):
                document = fixture()
                if count == 1:
                    document["edits"] = []
                    document["new_files"] = []
                _, before, _, _ = encoded(L.enc(document))
                replacements = {}
                expected = copy.deepcopy(document)
                for collection in E.COLLECTIONS:
                    for index, row in enumerate(document[collection]):
                        after_row = copy.deepcopy(row)
                        after_row["current_revision"] = "complete semantic replacement"
                        replacements[collection, index] = after_row
                        expected[collection][index] = after_row
                after, proof = C.splice_records(before, replacements, {}, B, L)
                self.assertFalse(E.has_marker(after))
                self.assertNotIn(E.FIELD, json.loads(after))
                self.assertEqual(P.migration_document(after), expected)
                self.assertEqual(replay(before, proof["forward"]), after)
                self.assertEqual(replay(after, proof["inverse"]), before)
                retire = [s for s in proof["forward"]
                          if s.get("operation") == "retire-encoding-profile"]
                self.assertEqual(len(retire), 1)
                self.assertEqual(retire[0]["before"].encode(), E.marker_bytes())
                self.assertEqual(retire[0]["after"], "")
                self.assertTrue(proof["record_encoding"]["previous_encoding_retired"])
                self.assertFalse(proof["record_encoding"]["previous_encoding_preserved"])
                for event in B.events(after):
                    if event[0] == "row":
                        self.assertEqual(after[event[4]:event[5]],
                                         C.render_compact_row(event[3], L))

    def test50_last_encoded_rows_retire_profile_through_existing_overlay(self):
        for count in (1, 3):
            with self.subTest(encoded_rows=count):
                document = fixture()
                if count == 1:
                    document["edits"] = []
                    document["new_files"] = []
                _, before, _, _ = encoded(L.enc(document))
                expected, operations = copy.deepcopy(document), []
                with tempfile.TemporaryDirectory() as temporary:
                    packet = Path(temporary)
                    for collection in E.COLLECTIONS:
                        for index, row in enumerate(document[collection]):
                            after_row = copy.deepcopy(row)
                            after_row["current_revision"] = "complete semantic replacement"
                            expected[collection][index] = after_row
                            old_name = collection + "-before.json"
                            new_name = collection + "-after.json"
                            old_raw, new_raw = L.enc(row), L.enc(after_row)
                            (packet / old_name).write_bytes(old_raw)
                            (packet / new_name).write_bytes(new_raw)
                            key = "old_path" if collection == "moves" else "path"
                            operations.append({"collection": collection,
                                "selector": {key: row[key]}, "operation": "replace",
                                "before": {"file": old_name, "identity": L.ident(old_raw)},
                                "after": {"file": new_name, "identity": L.ident(new_raw)}})
                    overlay = {"base_commit": C.BASE_COMMIT, "operations": operations}
                    for entrypoint in (lambda: B.update(before, overlay, packet, L),
                                       lambda: L.map_update(before, overlay, packet)):
                        after, proof = entrypoint()
                        self.assertFalse(E.has_marker(after))
                        self.assertEqual(P.migration_document(after), expected)
                        self.assertEqual(replay(before, proof["forward"]), after)
                        self.assertEqual(replay(after, proof["inverse"]), before)
                        self.assertEqual(len([s for s in proof["forward"]
                            if s.get("operation") == "retire-encoding-profile"]), 1)
                        self.assertTrue(proof["decoded_update_matches_independent_expected_json"])


if __name__ == "__main__":
    unittest.main(verbosity=2)

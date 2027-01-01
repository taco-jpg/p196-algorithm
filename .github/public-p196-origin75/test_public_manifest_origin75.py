"""Twelve bounded exact75 origin cases; synthetic fixtures, no native or network work."""
import copy
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import test_public_manifest_rebinding as T
import public_manifest_rebind_core as C
import origin75_predecessor_core as V

L, B, CH = T.L, T.B, T.CH
HERE = Path(__file__).resolve().parent


class Exact75OriginTests(unittest.TestCase):
    def fixture(self, count=75):
        value = T.OptionalOriginBindingTests.origin_fixture(self, count)
        return self.bind(value)

    def bind(self, value):
        requests = value["context"]["post_baseline_origins"]
        value["context"]["post_baseline_origin_profile"] = {
            "schema": "p196.public-manifest.exact75-origins.v1",
            "request_count": 75, "request_identity": L.ident(L.canonical(requests))}
        return value

    def refuses(self, value, pattern="Exact24|Exact75|origin|Origin|original|Original|request|Unsafe"):
        before = L.enc(value["context"])
        with self.assertRaisesRegex((ValueError, UnicodeError, KeyError), pattern):
            T.run(value)
        self.assertEqual(L.enc(value["context"]), before)

    def test01_exact75_real_derivation_frozen_reader_and_whole_inverse(self):
        f = self.fixture()
        original = L.enc(f["context"])
        result = T.run(f)
        document = json.loads(result["map"])
        selected = CH.post_baseline_origins(document, frozen_only=True)
        self.assertEqual(set(selected), set(f["origin_paths"]))
        self.assertEqual(len(result["post_baseline_origin_bindings"]), 75)
        rows = {row["path"]: row for row in document["new_files"]}
        for request in f["context"]["post_baseline_origins"]:
            row = rows[request["path"]]
            self.assertEqual(row["post_baseline_origin"], request["post_baseline_origin"])
            self.assertEqual(row["bytes"], request["identity"]["bytes"])
            self.assertEqual(row["sha256"], request["identity"]["sha256"])
            self.assertEqual(row["reason"], "Preserved public addition.")
            self.assertEqual(row["reference_policy"], "historical")
            self.assertIs(row["immutable_evidence"], True)
        self.assertTrue(all(row["current_payload_verified"] is True
                            and row["original_snapshot_membership"] is None
                            for row in result["post_baseline_origin_bindings"]))
        self.assertEqual(CH.selected_manifests(document, set(f["current"])), {
            r["path"]: r["post_baseline_origin"]["source_path"]
            for r in f["context"]["post_baseline_origins"]})
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for path in f["origin_paths"]:
                target = root / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(f["bodies"][path])
                target.chmod(0o644)
            with patch.object(subprocess, "run", side_effect=AssertionError("No original fetch")), \
                    patch.object(subprocess, "check_output", side_effect=AssertionError("No original read")):
                self.assertEqual(CH.frozen_post_baseline_origins(root, document), selected)
        self.assertEqual(L.enc(f["context"]), original)
        self.assertEqual(T.inverse(result["map"], result["map_evidence"]), f["raw"])
        self.assertFalse(result["native_acceptance"])
        self.assertFalse(result["map_written"])
        self.assertIsNone(result["public_validator_result"])

    def test02_only_the_complete75_domain_is_admitted(self):
        for count in (0, 1, 20, 24, 54, 60, 74, 76):
            with self.subTest(count=count):
                self.refuses(self.fixture(count), "Exact75 complete")
        for malformed in (False, {}, "requests", ()):
            with self.subTest(requests=malformed):
                f = self.fixture()
                f["context"]["post_baseline_origins"] = malformed
                self.refuses(f, "Exact75 complete")
        for profile in (None, 24, 54):
            with self.subTest(profile=profile):
                f = self.fixture()
                if profile is None:
                    del f["context"]["post_baseline_origin_profile"]
                else:
                    f["context"]["post_baseline_origin_profile"]["schema"] = (
                        "p196.public-manifest.exact%d-origins.v1" % profile)
                    f["context"]["post_baseline_origin_profile"]["request_count"] = profile
                self.refuses(f, "At most twenty|Exact24 complete|Exact54 complete")

    def test03_profile_field_types_counts_and_whole_identity_are_strict(self):
        faults = ("unknown-schema", "extra", "missing", "bool-count", "float-count", "wrong-count",
                  "list-pin", "extra-pin", "bool-bytes", "float-bytes", "zero-bytes", "negative-bytes",
                  "oversize", "numeric-git", "nonhex-sha", "wrong-digest")
        for fault in faults:
            with self.subTest(fault=fault):
                f = self.fixture()
                profile = f["context"]["post_baseline_origin_profile"]
                if fault == "unknown-schema": profile["schema"] += ".unknown"
                elif fault == "extra": profile["unchecked_authority"] = True
                elif fault == "missing": del profile["request_identity"]
                elif fault == "bool-count": profile["request_count"] = True
                elif fault == "float-count": profile["request_count"] = 75.0
                elif fault == "wrong-count": profile["request_count"] = 76
                elif fault == "list-pin": profile["request_identity"] = []
                elif fault == "extra-pin": profile["request_identity"]["extra"] = 0
                elif fault == "bool-bytes": profile["request_identity"]["bytes"] = True
                elif fault == "float-bytes": profile["request_identity"]["bytes"] = float(profile["request_identity"]["bytes"])
                elif fault == "zero-bytes": profile["request_identity"]["bytes"] = 0
                elif fault == "negative-bytes": profile["request_identity"]["bytes"] = -1
                elif fault == "oversize": profile["request_identity"]["bytes"] = C.MAX_MANIFEST_BYTES + 1
                elif fault == "numeric-git": profile["request_identity"]["git_blob"] = int("1" * 40)
                elif fault == "nonhex-sha": profile["request_identity"]["sha256"] = "g" * 64
                else: profile["request_identity"]["sha256"] = "0" * 64
                self.refuses(f, "Exact24|Exact75")

    def test04_values_and_list_order_bind_while_dictionary_order_is_invariant(self):
        for fault in ("last-source", "last-sha", "list-order"):
            with self.subTest(fault=fault):
                f = self.fixture()
                requests = f["context"]["post_baseline_origins"]
                if fault == "last-source": requests[74]["post_baseline_origin"]["source_path"] += ".changed"
                elif fault == "last-sha": requests[74]["identity"]["sha256"] = "0" * 64
                else: requests[54], requests[74] = requests[74], requests[54]
                self.refuses(f, "Exact75 whole canonical request identity")
        f = self.fixture()
        expected = T.run(f)
        for request in f["context"]["post_baseline_origins"]:
            request["identity"] = dict(reversed(list(request["identity"].items())))
            request["post_baseline_origin"] = dict(reversed(list(request["post_baseline_origin"].items())))
        f["context"]["post_baseline_origins"] = [
            dict(reversed(list(request.items()))) for request in f["context"]["post_baseline_origins"]]
        before = L.enc(f["context"])
        self.assertEqual(T.run(f), expected)
        self.assertEqual(L.enc(f["context"]), before)

    def test05_new21_cannot_take_existing_baseline_or_addition_owners(self):
        for index in (54, 59, 60, 74):
            for path in ("subject/moved.txt", "reference.txt"):
                with self.subTest(index=index, path=path):
                    f = self.fixture()
                    request = f["context"]["post_baseline_origins"][index]
                    request["path"] = path
                    request["identity"] = L.ident(f["bodies"][path])
                    request["post_baseline_origin"]["source_blob"] = request["identity"]["git_blob"]
                    self.bind(f)
                    self.refuses(f, "unique fresh unowned addition")

    def test06_typed_current_payload_and_complete_bytes_remain_required(self):
        for fault in ("bool-bytes", "float-bytes", "wrong-size", "wrong-sha", "wrong-blob",
                      "wrong-mode", "extra-identity", "numeric-identity", "wrong-body"):
            with self.subTest(fault=fault):
                f = self.fixture()
                request = f["context"]["post_baseline_origins"][74]
                identity = request["identity"]
                if fault == "bool-bytes": identity["bytes"] = True
                elif fault == "float-bytes": identity["bytes"] = float(identity["bytes"])
                elif fault == "wrong-size": identity["bytes"] += 1
                elif fault == "wrong-sha": identity["sha256"] = "f" * 64
                elif fault == "wrong-blob":
                    identity["git_blob"] = request["post_baseline_origin"]["source_blob"] = "f" * 40
                elif fault == "wrong-mode":
                    request["mode"] = request["post_baseline_origin"]["source_mode"] = "100755"
                elif fault == "extra-identity": identity["type"] = "blob"
                elif fault == "numeric-identity": identity["git_blob"] = int("1" * 40)
                else:
                    path = request["path"]
                    f["bodies"][path] = b"X" * len(f["bodies"][path])
                self.bind(f)
                self.refuses(f, "origin|Origin|Whole payload identity")

    def test07_duplicate_or_previously_owned_original_contexts_refuse(self):
        f = self.fixture()
        requests = f["context"]["post_baseline_origins"]
        requests[74]["path"] = requests[54]["path"]
        self.bind(f)
        self.refuses(f, "unique fresh unowned addition")
        f = self.fixture()
        requests = f["context"]["post_baseline_origins"]
        for field in ("source_commit", "source_path"):
            requests[74]["post_baseline_origin"][field] = requests[54]["post_baseline_origin"][field]
        self.bind(f)
        self.refuses(f, "Duplicate original source owner")
        f = self.fixture()
        requests = copy.deepcopy(f["context"]["post_baseline_origins"])
        body = b"Existing exact original owner\n"
        identity = L.ident(body)
        origin = copy.deepcopy(requests[74]["post_baseline_origin"])
        origin["source_blob"] = identity["git_blob"]
        f["document"]["new_files"].append({
            "path": "old-owner.json", "blob": identity["git_blob"], "mode": "100644",
            "bytes": identity["bytes"], "sha256": identity["sha256"],
            "reason": "Existing original owner", "reference_policy": "historical",
            "immutable_evidence": True, "post_baseline_origin": origin})
        f["bodies"]["old-owner.json"] = body
        T.refresh(f)
        f["context"]["post_baseline_origins"] = requests
        self.bind(f)
        self.refuses(f, "Original source already has an existing owner")

    def test08_no_authority_promotion_or_malformed_original_role_is_accepted(self):
        for fault in ("live", "official-credit", "extra-request", "unsafe-path", "numeric-commit",
                      "short-commit", "wrong-source-blob", "wrong-source-mode", "list-context"):
            with self.subTest(fault=fault):
                f = self.fixture()
                request = f["context"]["post_baseline_origins"][60]
                origin = request["post_baseline_origin"]
                if fault == "live": origin["reference_policy"] = "live"
                elif fault == "official-credit": origin["official_replay"] = True
                elif fault == "extra-request": request["current_acceptance"] = True
                elif fault == "unsafe-path": origin["source_path"] = "../MANIFEST.json"
                elif fault == "numeric-commit": origin["source_commit"] = int("1" * 40)
                elif fault == "short-commit": origin["source_commit"] = "a" * 39
                elif fault == "wrong-source-blob": origin["source_blob"] = "f" * 40
                elif fault == "wrong-source-mode": origin["source_mode"] = "100755"
                else: request["post_baseline_origin"] = []
                self.bind(f)
                self.refuses(f)

    def test09_all_old_profile_outputs_match_the_literal_formatter_predecessor(self):
        fixtures = [T.fixture()]
        for count in (20, 24, 54):
            f = T.OptionalOriginBindingTests.origin_fixture(self, count)
            if count != 20:
                f["context"]["post_baseline_origin_profile"] = {
                    "schema": "p196.public-manifest.exact%d-origins.v1" % count,
                    "request_count": count,
                    "request_identity": L.ident(L.canonical(f["context"]["post_baseline_origins"]))}
            fixtures.append(f)
        for f in fixtures:
            with self.subTest(count=len(f["context"].get("post_baseline_origins", []))):
                before = L.enc(f["context"])
                current = T.run(f)
                with patch.dict(T.run.__globals__, {"C": V}):
                    prior = T.run(f)
                self.assertEqual(current, prior)
                self.assertEqual(current["map"], prior["map"])
                self.assertEqual(L.enc(f["context"]), before)
                self.assertEqual(T.inverse(current["map"], current["map_evidence"]), f["raw"])

    def test10_the_unchanged96MiB_cap_and_complete_inverse_still_apply(self):
        f = self.fixture()
        result = T.run(f)
        self.assertEqual(C.MAX_MANIFEST_BYTES, 100663296)
        self.assertEqual(T.inverse(result["map"], result["map_evidence"]), f["raw"])
        self.assertGreater(len(result["map"]), f["context"]["post_baseline_origin_profile"]["request_identity"]["bytes"])
        with patch.object(C, "MAX_MANIFEST_BYTES", len(result["map"])):
            exact = T.run(f)
            self.assertEqual(exact["map"], result["map"])
            self.assertEqual(exact["map_evidence"]["maximum_manifest_bytes"], len(result["map"]))
        with patch.object(C, "MAX_MANIFEST_BYTES", len(result["map"]) - 1):
            self.refuses(f, "Unchanged 96 MiB manifest limit")
        self.assertEqual(C.MAX_MANIFEST_BYTES, 100663296)

    def test11_exact75_composes_with_reviewed_unchanged_row_formatting(self):
        f = self.fixture()
        requests = copy.deepcopy(f["context"]["post_baseline_origins"])
        body = b"Unchanged original addition for formatting\n"
        identity = L.ident(body)
        f["document"]["new_files"].append({
            "path": "unchanged-format.json", "blob": identity["git_blob"], "mode": "100644",
            "bytes": identity["bytes"], "sha256": identity["sha256"],
            "reason": "Exact unchanged legacy row with whitespace kept until selected"})
        f["bodies"]["unchanged-format.json"] = body
        T.refresh(f)
        f["context"]["post_baseline_origins"] = requests
        self.bind(f)
        unformatted = T.run(f)
        literal_derive = C.derive
        def inspect(*args, **kwargs):
            return literal_derive(*args, **kwargs, inspect_formatting=True)
        with patch.object(C, "derive", inspect):
            inspection = T.run(f)
        del inspection["owned_payload_records"]
        self.assertIs(inspection["candidate_map_emitted"], False)
        self.assertEqual(inspection["selection_status"], "UNSELECTED")
        proposal = C.propose_row_format_selection(
            inspection, [{"collection": "new_files", "index": 1}], L)
        f["context"]["row_format_selection"] = copy.deepcopy(proposal)
        self.refuses(f, "Explicit Root row-format selection required")
        selected = copy.deepcopy(proposal)
        selected["selection_status"] = "ROOT_SELECTED_EXACT_ROW_FORMATTING"
        selected["Root_review"] = L.ident(b"SYNTHETIC UNIT CASE ONLY; NO PRODUCTION AUTHORITY")
        f["context"]["row_format_selection"] = selected
        formatted = T.run(f)
        self.assertEqual(json.loads(formatted["map"]), json.loads(unformatted["map"]))
        self.assertLess(len(formatted["map"]), len(unformatted["map"]))
        self.assertEqual(T.inverse(formatted["map"], formatted["map_evidence"]), f["raw"])
        self.assertEqual(len(formatted["post_baseline_origin_bindings"]), 75)
        self.assertFalse(formatted["native_acceptance"])
        f["context"]["row_format_selection"]["rows"][0]["before"]["sha256"] = "f" * 64
        self.refuses(f, "Exact measured unchanged-row selection")

    def test12_exact_proposal_coverage_keeps54_and_excludes_all_selection_dependencies(self):
        pins = {"origin75-requests.json":{"bytes":46026,"sha256":"60341df7291c90729cf92e996bec48c06d199d2339b1579ac40850b53b5f90c0","git_blob":"868074579121c8b1721b0fbaa0f3144d0d6edd1a"},"origin75-profile.json":{"bytes":271,"sha256":"9b244f7fd55ceef81cd9258889a379dbbf10ed8a1198e013bf49e898ddd6e458","git_blob":"437471605324a90879c93cecb34eaf94812f73ef"},"origin54-requests.json":{"bytes":33070,"sha256":"a282fe24eb2c729d79364a1b6416cf3732be991e94c6c7bdb7a6fef8d026d90a","git_blob":"cc5391bfa4dbee6cbbdc9c89c54d27b09ef94c39"},"origin75-coverage.json":{"bytes":39458,"sha256":"2253184ae56094a9558aae478d580311bbe65e65909c03bd694bdc318d61cf39","git_blob":"fbe149bffed455d6036fb8aeb0d6629996e048b4"}}
        raw = {name: (HERE / name).read_bytes() for name in pins}
        for name in pins:
            self.assertEqual(L.ident(raw[name]), pins[name])
        requests = json.loads(raw["origin75-requests.json"])
        profile = json.loads(raw["origin75-profile.json"])
        old = json.loads(raw["origin54-requests.json"])
        coverage = json.loads(raw["origin75-coverage.json"])
        self.assertEqual(len(requests), 75)
        self.assertEqual(len({r["path"] for r in requests}), 75)
        self.assertEqual(L.canonical(requests), raw["origin75-requests.json"])
        self.assertEqual(L.canonical(requests[:54]), raw["origin54-requests.json"])
        self.assertEqual(requests[:54], old)
        self.assertEqual(profile, {
            "schema": "p196.public-manifest.exact75-origins.v1",
            "request_count": 75, "request_identity": L.ident(L.canonical(requests))})
        self.assertEqual(coverage["profile"], profile)
        self.assertEqual(coverage["requests"], L.ident(raw["origin75-requests.json"]))
        self.assertEqual(coverage["groups"], [
            {"name": "old54", "count": 54, "start": 0, "end": 54},
            {"name": "fixed1776", "count": 6, "start": 54, "end": 60},
            {"name": "fixed17615", "count": 15, "start": 60, "end": 75}])
        self.assertEqual((coverage["new_owners"], coverage["new_original_roles"]), (21, 26))
        self.assertEqual(len(coverage["selected_primary_occurrences"]), 21)
        self.assertEqual(len(coverage["all_new_original_roles"]), 26)
        self.assertEqual(len(coverage["excluded_nonautomatic"]), 13)
        selected_paths = {r["path"] for r in requests}
        self.assertTrue(all(r["path"] not in selected_paths for r in coverage["excluded_nonautomatic"]))
        for row in coverage["selected_primary_occurrences"]:
            request = requests[row["request_index"]]
            self.assertEqual(row["path"], request["path"])
            self.assertEqual(row["identity"], request["identity"])
            self.assertEqual(row["original_path"], request["post_baseline_origin"]["source_path"])
            self.assertEqual(row["source_commit"], request["post_baseline_origin"]["source_commit"])
        self.assertIsNone(coverage["origin_profile_approval"])
        self.assertIsNone(coverage["current_map_owner_admission"])
        self.assertIs(coverage["original_native_status_changed"], False)


if __name__ == "__main__":
    unittest.main(verbosity=2)

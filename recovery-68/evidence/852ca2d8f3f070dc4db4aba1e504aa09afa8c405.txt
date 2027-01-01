"""Twelve bounded exact200 origin cases; synthetic fixtures, no native or network work."""
import copy
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import test_public_manifest_rebinding as T
import public_manifest_rebind_core as C
import origin200_predecessor_core as V

L, B, CH = T.L, T.B, T.CH
HERE = Path(__file__).resolve().parent


class Exact200OriginTests(unittest.TestCase):
    def fixture(self, count=200):
        value = T.OptionalOriginBindingTests.origin_fixture(self, count)
        return self.bind(value)

    def bind(self, value):
        requests = value["context"]["post_baseline_origins"]
        value["context"]["post_baseline_origin_profile"] = {
            "schema": "p196.public-manifest.exact200-origins.v1",
            "request_count": 200, "request_identity": L.ident(L.canonical(requests))}
        return value

    def refuses(self, value, pattern="Exact24|Exact54|Exact75|Exact200|origin|Origin|original|Original|request|Unsafe"):
        before = L.enc(value["context"])
        with self.assertRaisesRegex((ValueError, UnicodeError, KeyError), pattern):
            T.run(value)
        self.assertEqual(L.enc(value["context"]), before)

    def test01_exact200_real_derivation_frozen_reader_and_whole_inverse(self):
        f = self.fixture()
        original = L.enc(f["context"])
        result = T.run(f)
        document = json.loads(result["map"])
        selected = CH.post_baseline_origins(document, frozen_only=True)
        self.assertEqual(set(selected), set(f["origin_paths"]))
        self.assertEqual(len(result["post_baseline_origin_bindings"]), 200)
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

    def test02_only_the_complete200_domain_is_admitted(self):
        for count in (0, 1, 20, 24, 54, 75, 169, 199, 201):
            with self.subTest(count=count):
                self.refuses(self.fixture(count), "Exact200 complete")
        for malformed in (False, {}, "requests", ()):
            with self.subTest(requests=malformed):
                f = self.fixture()
                f["context"]["post_baseline_origins"] = malformed
                self.refuses(f, "Exact200 complete")
        for profile in (None, 24, 54, 75):
            with self.subTest(profile=profile):
                f = self.fixture()
                if profile is None:
                    del f["context"]["post_baseline_origin_profile"]
                else:
                    f["context"]["post_baseline_origin_profile"]["schema"] = (
                        "p196.public-manifest.exact%d-origins.v1" % profile)
                    f["context"]["post_baseline_origin_profile"]["request_count"] = profile
                self.refuses(f, "At most twenty|Exact24 complete|Exact54 complete|Exact75 complete")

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
                elif fault == "float-count": profile["request_count"] = 200.0
                elif fault == "wrong-count": profile["request_count"] = 201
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
                self.refuses(f, "Exact24|Exact200")

    def test04_values_and_list_order_bind_while_dictionary_order_is_invariant(self):
        for fault in ("last-source", "last-sha", "list-order"):
            with self.subTest(fault=fault):
                f = self.fixture()
                requests = f["context"]["post_baseline_origins"]
                if fault == "last-source": requests[199]["post_baseline_origin"]["source_path"] += ".changed"
                elif fault == "last-sha": requests[199]["identity"]["sha256"] = "0" * 64
                else: requests[75], requests[199] = requests[199], requests[75]
                self.refuses(f, "Exact200 whole canonical request identity")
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

    def test05_new125_cannot_take_existing_baseline_or_addition_owners(self):
        for index in (75, 168, 169, 199):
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
                request = f["context"]["post_baseline_origins"][199]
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
        requests[199]["path"] = requests[75]["path"]
        self.bind(f)
        self.refuses(f, "unique fresh unowned addition")
        f = self.fixture()
        requests = f["context"]["post_baseline_origins"]
        for field in ("source_commit", "source_path"):
            requests[199]["post_baseline_origin"][field] = requests[75]["post_baseline_origin"][field]
        self.bind(f)
        self.refuses(f, "Duplicate original source owner")
        f = self.fixture()
        requests = copy.deepcopy(f["context"]["post_baseline_origins"])
        body = b"Existing exact original owner\n"
        identity = L.ident(body)
        origin = copy.deepcopy(requests[199]["post_baseline_origin"])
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
                request = f["context"]["post_baseline_origins"][169]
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
        for count in (20, 24, 54, 75):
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

    def test11_exact200_composes_with_reviewed_unchanged_row_formatting(self):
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
        self.assertEqual(len(formatted["post_baseline_origin_bindings"]), 200)
        self.assertFalse(formatted["native_acceptance"])
        f["context"]["row_format_selection"]["rows"][0]["before"]["sha256"] = "f" * 64
        self.refuses(f, "Exact measured unchanged-row selection")

    def test12_exact200_coverage_preserves75_and_binds_only125_new_owners(self):
        pins = {"origin200-requests.json":{"bytes":121049,"sha256":"758f22381b0fac3e19e57b697216fdc54685294cbf20ce919d564bc18336ce98","git_blob":"9560a970f7f4c688812a2c8288072c4256e4e10f"},"origin200-profile.json":{"bytes":274,"sha256":"442dd4b4188c5448197acfc5b10e956814b9abf6127d15b1a0ecc22ff5985316","git_blob":"6567745d816c381a846b6eeb413a65ecf1d7fa14"},"origin75-requests.json":{"bytes":46026,"sha256":"60341df7291c90729cf92e996bec48c06d199d2339b1579ac40850b53b5f90c0","git_blob":"868074579121c8b1721b0fbaa0f3144d0d6edd1a"},"origin200-coverage.json":{"bytes":525796,"sha256":"a13410359a98f6ac27e0a70bb7ad3b519838f511fef82ac458e2bdb0de17d3f0","git_blob":"d14afcd1499568c1579aed050860eac7092e8222"}}
        raw = {name: (HERE / name).read_bytes() for name in pins}
        for name in pins:
            self.assertEqual(L.ident(raw[name]), pins[name])
        requests = json.loads(raw["origin200-requests.json"])
        profile = json.loads(raw["origin200-profile.json"])
        old = json.loads(raw["origin75-requests.json"])
        coverage = json.loads(raw["origin200-coverage.json"])
        self.assertEqual(len(requests), 200)
        self.assertEqual(len({r["path"] for r in requests}), 200)
        self.assertEqual(L.canonical(requests), raw["origin200-requests.json"])
        self.assertEqual(L.canonical(requests[:75]), raw["origin75-requests.json"])
        self.assertEqual(requests[:75], old)
        self.assertEqual(coverage["preserved_old75"], old)
        self.assertEqual(profile, {
            "schema": "p196.public-manifest.exact200-origins.v1",
            "request_count": 200, "request_identity": L.ident(L.canonical(requests))})
        self.assertEqual(coverage["request200_identity"], L.ident(raw["origin200-requests.json"]))
        self.assertEqual(coverage["request169_identity"], L.ident(L.canonical(requests[:169])))
        self.assertEqual(coverage["counts"], {
            "prior75": 75, "later_admitted_table_paths": 95,
            "existing_Clock2_overlap": 1, "later_new_owner_candidates": 94,
            "prior_plus_later": 169, "fixed185_manifest_bodies": 31,
            "fixed185_manifest_roles": 37, "prospective_total": 200,
            "nonautomatic_excluded": 37, "dependency_records_excluded": 19})
        later = coverage["prior_admitted_later_roles"]
        incoming = coverage["fixed185_prospective_roles"]
        self.assertEqual((len(later), len(incoming)), (95, 31))
        added = [row for row in later if row["proposed_new_owner"]] + incoming
        self.assertEqual(len(added), 125)
        self.assertEqual(sum(len(row["all_original_roles"]) for row in added), 148)
        self.assertEqual([row["path"] for row in added], [r["path"] for r in requests[75:]])
        for row, request in zip(added, requests[75:]):
            self.assertEqual(row["path"], request["path"])
            self.assertEqual(row["identity"], request["identity"])
            self.assertEqual(row["mode"], request["mode"])
            origin = request["post_baseline_origin"]
            self.assertEqual(origin, {
                "reference_policy": "historical",
                "source_blob": row["identity"]["git_blob"], "source_mode": row["mode"],
                "source_path": row["selected_role"],
                "source_commit": row["selected_original_occurrence"]["commit"]})
            selected_roles = [role for role in row["all_original_roles"]
                              if role["path"] == row["selected_role"]]
            self.assertEqual(len(selected_roles), 1)
            self.assertIn(row["selected_original_occurrence"], selected_roles[0]["occurrences"])
            self.assertEqual(selected_roles[0]["tuple"], [
                row["mode"], "blob", row["identity"]["git_blob"], row["identity"]["bytes"]])
        overlap = [row for row in later if not row["proposed_new_owner"]]
        self.assertEqual(len(overlap), 1)
        self.assertEqual(overlap[0]["identity"]["git_blob"], "a017fd6c4b5ad7d9c5f09387ea50ba852986feca")
        owner = next(r for r in old if r["path"] == overlap[0]["path"])
        self.assertEqual(overlap[0]["existing_old75_owner"], owner)
        self.assertEqual(owner["post_baseline_origin"]["source_commit"],
                         "169396b35243abaad85e4c2c2fc4bee266bce429")
        self.assertEqual(owner["post_baseline_origin"]["source_path"],
                         "research/checkpoints/direct196-5c8c/root224/clock9187/MANIFEST.json")
        self.assertEqual((len(coverage["nonautomatic_exclusions"]),
                          len(coverage["dependency_exclusions"])), (37, 19))
        new_paths = {r["path"] for r in requests[75:]}
        self.assertTrue(all(row["path"] not in new_paths
                            for row in coverage["nonautomatic_exclusions"]))
        dependencies = coverage["dependency_exclusions"]
        reused = [row for row in dependencies if row["path"] in new_paths]
        self.assertEqual(len(reused), 1)
        self.assertEqual(sum(row["path"] not in new_paths for row in dependencies), 18)
        self.assertEqual(reused[0]["interval"], "132")
        self.assertEqual(reused[0]["identity"], {
            "bytes": 262045, "git_blob": "2d40919d295f762ffa3dda4f5d0b37cfad4a93cf",
            "sha256": "f53e70964ead00ce33e6377cce9acf98d97c6089024c5ddb509131ca10288e37"})
        automatic = next(row for row in later if row["path"] == reused[0]["path"])
        self.assertEqual(automatic["interval"], "210")
        self.assertIs(automatic["proposed_new_owner"], True)
        self.assertEqual(automatic["identity"], reused[0]["identity"])
        self.assertEqual(reused[0]["original_roles"],
                         [row["path"] for row in automatic["all_original_roles"]])
        self.assertEqual(sum(r["path"] == reused[0]["path"] for r in requests), 1)
        self.assertIsNone(coverage["selected_profile"])
        self.assertIsNone(coverage["current_owner_admission"])
        self.assertIs(coverage["current_native_credit"], False)
        self.assertIn("Excluded entirely", coverage["relationships"]["tail273"])
        self.assertIn("no owner row", coverage["relationships"]["new232_modules"])


if __name__ == "__main__":
    unittest.main(verbosity=2)

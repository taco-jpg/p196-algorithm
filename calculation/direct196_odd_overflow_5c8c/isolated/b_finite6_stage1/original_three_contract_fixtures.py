#!/usr/bin/env python3
"""Pure original-three contract fixtures for the new finite-six controller.

This module never performs intake, restoration, native proof actions or network
requests.  The caller must authenticate the real G policy and these source/data
files before calling load_suite.  Historical F receipts keep their original
commands, target indices, contexts and origins.  Counts describe authored cases;
execution is the native owner's separate responsibility.
"""
import ast
import copy
import hashlib
import json
import os
from pathlib import Path
import stat
from types import SimpleNamespace
import unittest
from unittest import mock
from zipfile import ZipInfo

DESCRIPTOR_SHA256 = "518cf3447979e9cfc39d4c7fc5de6b6c583cd55300a6ab1a6022917e83d43c33"
HISTORICAL_POLICY_SHA256 = "b9ace048ca7d37cb14ba2ab3b1c42e73085fa9140756057cc028aa4ee716fbae"
ORIGINAL323_SHA256 = "269345daa373df0b879556495cf468167dc09395a69096a64cddea66c60b76a4"
BFIVE = "P196.Direct196Overflow.BFiveMinimalGapParity"
WNAME = "P196.Direct196Overflow.BGrowingWMinimalGap"
NAME = "P196.Direct196Overflow.BGrowingYEightObstruction"
NODE = "targets/02_BGrowingYEightObstruction"
COMPLETED = [BFIVE, WNAME, NAME]
SYNTHETIC_OUT = Path("/synthetic-original-three-contracts-no-io")

def _need(ok, label):
    if not ok:
        raise AssertionError(label)

def _same(a, b):
    return json.dumps(a, sort_keys=True, separators=(",", ":")) == \
           json.dumps(b, sort_keys=True, separators=(",", ":"))

def _at(value, path):
    for key in path:
        value = value[key]
    return value

def _replace(value, path, replacement):
    owner = value
    for key in path[:-1]:
        owner = owner[key]
    owner[path[-1]] = copy.deepcopy(replacement)

def _identity_projection(descriptor):
    n = descriptor["original_native"]
    return {
        "artifact": {
            "id": n["artifact_id"],
            "name": "direct196-b-finite3-stage-isolated-" + str(n["run_id"]) + "-1",
            "size_in_bytes": n["artifact_bytes"],
            "digest": "sha256:" + n["artifact_sha256"],
            "workflow_run": {"id": n["run_id"], "head_sha": n["source_commit"]}},
        "run": {"id": n["run_id"], "head_sha": n["source_commit"],
                "run_attempt": 1, "status": "completed", "conclusion": "success"},
        "job": {"id": n["job_id"], "run_id": n["run_id"],
                "status": "completed", "conclusion": "success"}}

def _read_context(root, policy, common, restorer):
    root = Path(root)
    common.scope(policy)
    _need(policy["reuse_three"]["descriptor_sha256"] == DESCRIPTOR_SHA256,
          "exact original-three authority")
    descriptor = restorer.load_descriptor(root, common, policy)
    outer_path = common.CONTROL + "/resume_four.py"
    resumer = common.load(root, outer_path, policy["program_sha256"][outer_path],
                          "original_three_current_outer_four")
    original_four = resumer.load_descriptor(root, common, policy)
    historical_common, historical, eight, one, two, d8, d1, d2, previous = \
        restorer.historical_helpers(root, common, policy)
    _need(policy["retained_b_finite3"]["policy_sha256"] == HISTORICAL_POLICY_SHA256,
          "unchanged historical F policy")
    utility = common.load(root, policy["utility_path"], policy["utility_sha256"],
                          "original_three_contract_utility")

    def data(name):
        path = common.CONTROL + "/" + name
        raw = common.pinned(root, path, policy["program_sha256"][path]).read_bytes()
        return json.loads(raw)

    source_map = data("original_three_fixture_sources.json")
    _need(source_map["schema"] == "p196.original-three.fixture-sources.v1" and
          source_map["descriptor_pin"]["sha256"] == DESCRIPTOR_SHA256,
          "source map binds the same original descriptor")
    _need(set(source_map["files"]) == set(descriptor["text_pins"]),
          "all twenty-seven original completion text routes")
    texts = {}
    for name, parts in source_map["files"].items():
        chunks = []
        for pin in parts:
            raw = common.pinned(root, pin["path"], pin["sha256"]).read_bytes()
            _need(len(raw) == pin["bytes"], "exact published text fragment length")
            chunks.append(raw)
        texts[name] = b"".join(chunks)
    restorer.validate_texts(texts, descriptor)
    records = {name: json.loads(raw) for name, raw in texts.items()
               if name.endswith(".json")}
    _need(_same(records["policy.json"], historical),
          "complete original policy equals the authenticated historical context")

    # Reconstruct metadata only from the existing pinned original323 text pieces.
    # No archive is opened and no object is read or copied.
    original323_parts = d8["prior_four"]["fixture_sources"]["accepted_inputs.json"]
    chunks = []
    for pin in original323_parts:
        raw = common.pinned(root, pin["path"], pin["sha256"]).read_bytes()
        _need(len(raw) == pin["bytes"], "original323 text fragment length")
        chunks.append(raw)
    original323_raw = b"".join(chunks)
    _need(len(original323_raw) == 268695 and
          hashlib.sha256(original323_raw).hexdigest() == ORIGINAL323_SHA256,
          "exact raw original323 metadata")
    accepted323 = json.loads(original323_raw)
    finite8, finite_locations = eight.bindings_and_locations(SYNTHETIC_OUT, d8)
    three, three_locations = restorer.bindings_and_locations(SYNTHETIC_OUT, descriptor)

    projection = data("original_three_identity_projection.json")
    _need(projection["raw_original_api_replies_available"] is False and
          projection["raw_original_api_byte_pins"] is None and
          _same(projection["native"], _identity_projection(descriptor)),
          "identity-only test vectors do not claim raw API bytes")

    index = data("original_three_case_index.json")
    _need(index["schema"] == "p196.original-three.fixture-case-index.v1",
          "explicit case index schema")
    cases = []
    for pin in index["parts"]:
        path = common.CONTROL + "/" + pin["file"]
        _need(policy["program_sha256"][path] == pin["sha256"],
              "current G pins each case part")
        raw = common.pinned(root, path, pin["sha256"]).read_bytes()
        _need(len(raw) == pin["bytes"], "case part byte length")
        part = json.loads(raw)
        _need(len(part["cases"]) == pin["cases"], "case part count")
        cases.extend(part["cases"])
    _need(len(cases) == index["case_count"] and
          len({case["id"] for case in cases}) == len(cases),
          "complete unique mutation case inventory")

    def current_source(name):
        path = common.CONTROL + "/" + name
        return common.pinned(root, path, policy["program_sha256"][path]).read_text()

    return SimpleNamespace(root=root, policy=policy, common=common, restorer=restorer,
        resumer=resumer, original_four=original_four,
        descriptor=descriptor, historical=historical, historical_common=historical_common,
        eight=eight, one=one, two=two, d8=d8, d1=d1, d2=d2, previous=previous,
        utility=utility, texts=texts, records=records, source_map=source_map,
        accepted323=accepted323, original323_raw=original323_raw,
        finite8=finite8, three=three, three_locations=three_locations,
        projection=projection, cases=cases, case_index=index,
        prepare_source=current_source("prepare.py"),
        run_source=current_source("run.py"), restorer_source=current_source("restore_three.py"))

class OriginalThreeContracts(unittest.TestCase):
    def _contract(self, records=None, descriptor=None, historical=None, two=None):
        c = self.context
        return c.restorer.validate_y_contract(c.texts,
            c.records if records is None else records,
            c.descriptor if descriptor is None else descriptor,
            c.historical if historical is None else historical,
            c.d2 if two is None else two, c.utility.audit_axioms)

    def _base(self):
        c = self.context
        return {"records": copy.deepcopy(c.records),
                "descriptor": copy.deepcopy(c.descriptor),
                "historical_policy": copy.deepcopy(c.historical),
                "two_descriptor": copy.deepcopy(c.d2),
                "metadata": copy.deepcopy(c.projection["native"])}

    def test_exact_Y_full5_contract_and_object_identity(self):
        c = self.context
        leaf, object_pin, origin = self._contract()
        self.assertEqual(leaf, c.descriptor["original_global_bindings"][NAME])
        self.assertEqual(object_pin, c.descriptor["object_pins"][NAME])
        self.assertEqual(origin, c.descriptor["original_contract_origins"][NAME])
        self.assertEqual(len(leaf["endpoints"]), 5)
        self.assertEqual(object_pin["bytes"], 267912)
        self.assertFalse(leaf["definition_support_credit"])

    def test_final_acceptance_keeps_fresh_and_reused_counts(self):
        self._contract()
        c = self.context
        a, e = c.records["acceptance.json"], c.records["execution.json"]
        self.assertEqual((a["accepted_inputs"], a["complete_object_context"]), (331, 334))
        self.assertEqual((a["native_targets"], a["fresh_native_targets"],
                          a["reused_native_targets"]), (3, 1, 2))
        self.assertEqual((a["fresh_actions"], a["reused_actions"], a["full_type_audits"]),
                         (4, 8, 3))
        self.assertEqual((e["fresh_mathematical_endpoint_count"],
                          e["reused_mathematical_endpoint_count"]), (5, 10))
        self.assertFalse(a["canonical_full_gate_pass"])
        self.assertEqual(a["p196_status"], "UNDECIDED")
        self.assertEqual(a["stage1_status"], "FAILED_INCOMPLETE")

    def test_global_fields_and_whole_target_bindings_are_separate(self):
        c = self.context
        self.assertNotIn("targets", c.descriptor["original_global_fields"])
        self.assertEqual({k: v for k, v in c.records["execution.json"].items()
                          if k != "targets"}, c.descriptor["original_global_fields"])
        self.assertEqual(c.records["execution.json"]["targets"],
                         c.descriptor["original_global_bindings"])
        self.assertEqual(set(c.descriptor["original_global_bindings"]), set(COMPLETED))

    def test_BFive_and_W_whole_leaves_and_origins_equal_prior_two(self):
        c = self.context
        for name in (BFIVE, WNAME):
            self.assertEqual(c.descriptor["original_global_bindings"][name],
                             c.d2["original_global_bindings"][name])
            self.assertEqual(c.descriptor["original_contract_origins"][name],
                             c.d2["original_contract_origins"][name])
            self.assertEqual(c.records["execution.json"]["reused_contract_origins"][name],
                             c.d2["original_contract_origins"][name])
        self.assertEqual(c.descriptor["prior_two"]["materialization"],
                         {"member": "original_two/original.zip"})
        self.assertEqual(c.descriptor["binary_pins"]["original_two/original.zip"],
            {"bytes": c.d2["transport"]["artifact_bytes"],
             "sha256": c.d2["transport"]["artifact_sha256"]})

    def test_one_target_local_zero_stays_global_node_two(self):
        c = self.context
        local, target = c.records[NODE + "/execution.json"], c.records[NODE + "/target-0.json"]
        self.assertEqual(local["completed_targets"], [NAME])
        self.assertEqual(set(local["targets"]), {NAME})
        self.assertEqual(local["targets"][NAME], target)
        self.assertEqual(target["completed_predecessors"], [])
        self.assertEqual(target["predecessor_objects"], {})
        self.assertEqual(c.descriptor["contract_locations"][NAME]["receipt_member"],
                         NODE + "/execution.json")
        self.assertEqual(NODE, "targets/02_BGrowingYEightObstruction")

    def test_original_commands_logs_and_separate_full_audit(self):
        self._contract()
        c = self.context
        local = c.records[NODE + "/execution.json"]
        actions = local["actions"] + [local["full_type_audit"]]
        self.assertEqual(len(local["actions"]), 3)
        self.assertEqual([a["name"] for a in actions], c.restorer.ACTION_NAMES)
        self.assertEqual(c.texts[NODE + "/official-same-object-replay-0.log"], b"")
        for action in actions:
            self.assertEqual(action["cwd"], str(c.restorer.ORIGINAL_OUT / "payload/sources"))
            self.assertEqual(action["log"],
                str(c.restorer.ORIGINAL_OUT / NODE / (action["name"] + ".log")))
            self.assertEqual(hashlib.sha256(c.texts[NODE + "/" + action["name"] + ".log"]).hexdigest(),
                             action["log_sha256"])
        self.assertEqual(actions[1]["command"], [c.records["runtime.json"]["checker"], NAME])

    def test_three_historical_current_receipts_keep_F_identity(self):
        c = self.context
        self.assertEqual(set(c.descriptor["current_restoration_records"]),
                         {"original_eight", "original_one", "original_two"})
        for context, pin in c.descriptor["current_restoration_records"].items():
            path = context + "/restoration.json"
            self.assertEqual(c.records[path], pin["fields"])
            self.assertEqual(len(c.texts[path]), pin["bytes"])
            self.assertEqual(hashlib.sha256(c.texts[path]).hexdigest(), pin["sha256"])
            self.assertEqual(c.records[path]["source_commit"],
                             c.descriptor["original_native"]["source_commit"])
            self.assertEqual(c.records[path]["run_id"],
                             c.descriptor["original_native"]["execution_run_id"])
            self.assertEqual(c.records[path]["policy_sha256"], HISTORICAL_POLICY_SHA256)

    def test_legacy_one_plan_and_outer_two_current_plan_are_distinct(self):
        c = self.context
        one = c.records["original_one/restoration.json"]
        two = c.records["original_two/restoration.json"]
        self.assertEqual((one["fresh_actions"], one["fresh_mathematical_assertions"]), (8, 9))
        self.assertEqual(one["fresh_modules"], [WNAME, NAME])
        self.assertEqual((two["fresh_actions"], two["fresh_mathematical_assertions"]), (4, 5))
        self.assertEqual(two["fresh_modules"], [NAME])
        child = two["child_original_one_context"]
        self.assertEqual(child["kind"], "UNCHANGED_LEGACY_RESTORE_PROTOCOL")
        self.assertEqual(child["current_execution_plan_owner"], "resume_two")
        self.assertEqual((child["planned_fresh_actions"],
                          child["planned_fresh_mathematical_assertions"]), (8, 9))

    def test_all_three_historical_current_API_contexts(self):
        c = self.context
        for suffix, descriptor in (("eight", c.d8), ("one", c.d1), ("two", c.d2)):
            meta = {key: c.records["original_" + suffix + "/" + key + ".current.json"]
                    for key in ("artifact", "run", "job")}
            c.previous.transport_api_metadata(meta, descriptor)

    def test_all27_original_text_routes_and_pins(self):
        c = self.context
        c.restorer.validate_texts(c.texts, c.descriptor)
        self.assertEqual(len(c.texts), 27)
        self.assertEqual(set(c.source_map["files"]), set(c.descriptor["text_pins"]))
        self.assertEqual(len([n for n in c.texts if n.endswith("/restoration.json")]), 3)

    def test_exact33_member_inventory_and_safe_synthetic_names(self):
        c = self.context
        expected = c.previous.expected_archive_files(c.restorer.archive_view(c.descriptor))
        self.assertEqual(len(expected), 33)
        self.assertEqual(expected, set(c.descriptor["text_pins"]) |
            set(c.descriptor["binary_pins"]) |
            {"artifact.original.json", "run.original.json", "job.original.json", "receipt.json"})
        self.assertEqual(set(c.descriptor["binary_pins"]),
            {"payload/lib/P196/Direct196Overflow/BGrowingYEightObstruction.olean",
             "original_two/original.zip"})
        c.previous.safe_archive_names([ZipInfo(name) for name in sorted(expected)], expected)

    def test_all_three_materialization_routes_and_reuse_bindings(self):
        c = self.context
        expected_routes = {BFIVE: ["original_two/original.zip", "original_one/original.zip"],
                           WNAME: ["original_two/original.zip"], NAME: []}
        bindings, locations = c.restorer.bindings_and_locations(SYNTHETIC_OUT, c.descriptor)
        self.assertEqual(bindings, c.descriptor["accepted334"]["original_three_bindings"])
        for name in COMPLETED:
            self.assertEqual(c.descriptor["contract_locations"][name]["carrier_members"],
                             expected_routes[name])
            self.assertFalse(bindings[name]["new_compilation"])
            self.assertFalse(bindings[name]["new_replay"])
            self.assertEqual(bindings[name]["original_definition_theorem_credit"], 0)
            self.assertEqual(set(locations[name]), {"source", "object"})
        self.assertEqual(locations[NAME]["source"],
            SYNTHETIC_OUT / "original_three/original/payload" /
            c.descriptor["source_targets"][NAME]["source"])

    def test_raw323_plus_original_eight_plus_original_three_is334(self):
        c = self.context
        self.assertEqual(len(c.accepted323), 323)
        self.assertEqual(len(c.finite8), 8)
        self.assertEqual(len(c.three), 3)
        self.assertFalse(set(c.accepted323) & set(c.finite8))
        self.assertFalse((set(c.accepted323) | set(c.finite8)) & set(c.three))
        base = dict(c.accepted323, **c.finite8)
        combined = dict(base, **c.three)
        self.assertEqual(len(base), 331)
        self.assertEqual(len(combined), 334)
        self.assertEqual(c.finite8, c.descriptor["accepted331"]["original_eight_bindings"])
        counts = {}
        for binding in combined.values():
            key = binding["acceptance_source"]
            counts[key] = counts.get(key, 0) + 1
            self.assertFalse(binding["new_compilation"])
            self.assertFalse(binding["new_replay"])
        self.assertEqual(counts, c.descriptor["accepted334"]["provenance_counts"])
        self.assertEqual(set(c.records["parsed_imports.json"]), set(combined))
        for name, dependencies in c.records["parsed_imports.json"].items():
            self.assertEqual(dependencies, combined[name]["imports"])
            self.assertTrue(all(dep in combined for dep in dependencies if dep.startswith("P196.")),
                            name)

    def test_writer_recipe_is_separate_from_original_stdout_and_local_leaf(self):
        c = self.context
        receipt = c.descriptor["original_transport_receipt"]
        raw = (json.dumps(receipt, indent=2, sort_keys=True) + "\n").encode()
        writer = c.descriptor["receipt_writer"]
        self.assertEqual(len(raw), writer["bytes"])
        self.assertEqual(hashlib.sha256(raw).hexdigest(), writer["sha256"])
        self.assertNotEqual(writer["sha256"], writer["stdout_record_pin"]["sha256"])
        self.assertNotEqual(writer["sha256"],
                            c.descriptor["original_global_bindings"][NAME]["receipt_sha256"])
        self.assertEqual(receipt["status"], "EXACT_COMPLETED_RUN_OUTPUTS_EXTRACTED")
        self.assertFalse(receipt["new_acceptance_claimed"])
        self.assertEqual((receipt["Lean_invocations"], receipt["ledger_writes"],
                          receipt["ref_updates"]), (0, 0, 0))

    def test_original_success_identity_projection_is_not_raw_API_evidence(self):
        c = self.context
        self.assertFalse(c.projection["raw_original_api_replies_available"])
        self.assertIsNone(c.projection["raw_original_api_byte_pins"])
        self.assertFalse(c.descriptor["metadata_members"]["individual_raw_bytes_acquired"])
        self.assertIsNone(c.descriptor["metadata_members"]["individual_byte_pins"])
        c.restorer.original_success_metadata(c.projection["native"], c.descriptor)

    def test_real_G_restoration_uses_actual_G_environment_and340_accounting(self):
        c = self.context
        observed = {key: os.environ[key] for key in ("GITHUB_SHA", "GITHUB_RUN_ID", "PINS_SHA256")}
        before = copy.deepcopy(c.descriptor["current_restoration_records"])
        result = c.restorer.restoration_fields(c.policy, c.descriptor)
        self.assertEqual(result["source_commit"], observed["GITHUB_SHA"])
        self.assertEqual(result["run_id"], observed["GITHUB_RUN_ID"])
        self.assertEqual(result["policy_sha256"], observed["PINS_SHA256"])
        self.assertEqual(result["schema"], "p196.b-finite6.original-three-restoration.v1")
        self.assertEqual(result["status"], "ORIGINAL334_CONTEXT_AUTHENTICATED_NO_LEAN")
        self.assertEqual((result["accepted_inputs"], result["complete_context"]), (334, 340))
        self.assertEqual((len(result["fresh_modules"]), result["fresh_actions"],
                          result["fresh_mathematical_assertions"]), (6, 24, 16))
        self.assertEqual((result["original_actions_reused"],
                          result["original_actions_repeated"]), (12, 0))
        self.assertEqual((result["prior_finite8_actions_reused"],
                          result["prior_finite8_definition_signatures"],
                          result["definition_theorem_credit"]), (32, 2, 0))
        self.assertEqual(result["historical_F_policy_sha256"], HISTORICAL_POLICY_SHA256)
        self.assertEqual(result["historical_current_restoration_records"], before)
        self.assertEqual(c.descriptor["current_restoration_records"], before)
        self.assertEqual(result["origins"], c.descriptor["original_contract_origins"])
        outer = c.resumer.restoration_fields(c.policy, c.original_four)
        self.assertEqual(outer["source_commit"], observed["GITHUB_SHA"])
        self.assertEqual(outer["run_id"], observed["GITHUB_RUN_ID"])
        self.assertEqual(outer["policy_sha256"], observed["PINS_SHA256"])
        self.assertEqual((len(outer["fresh_modules"]), outer["fresh_actions"],
                          outer["fresh_mathematical_assertions"]), (2, 8, 6))
        self.assertEqual((outer["original_actions_reused"],
                          outer["original_mathematical_assertions"]), (16, 10))
        self.assertEqual(outer["ready_context_after_install"], 338)
        self.assertEqual(outer["current_child_plan"]["fresh_modules"], result["fresh_modules"])
        self.assertEqual((outer["current_child_plan"]["fresh_actions"],
                          outer["current_child_plan"]["fresh_mathematical_assertions"]), (24, 16))
        self.assertEqual(outer["current_child_plan"]["interpretation"],
                         "RETAINED_LEGACY_G_PLAN_NOT_CURRENT_FRESH_CREDIT")
        self.assertFalse(result["new_acceptance_claimed"])
        self.assertEqual((result["Lean_invocations"], result["ledger_writes"],
                          result["nested_archive_acquisitions"]), (0, 0, 0))
        self.assertEqual({key: os.environ[key] for key in observed}, observed)

    def test_original_contract_failure_precedes_current_restoration_or_copy(self):
        c = self.context
        class OriginalContractRejected(ValueError):
            pass
        with mock.patch.object(c.restorer, "validate_all",
                side_effect=OriginalContractRejected("fixture-original-contract-rejected")) as auth:
            with mock.patch.object(c.common, "jread",
                    side_effect=AssertionError("current receipt read before original validation")) as read:
                with mock.patch.object(c.common, "copy_exact",
                        side_effect=AssertionError("copy before original validation")) as copy_call:
                    with self.assertRaisesRegex(OriginalContractRejected,
                                                "fixture-original-contract-rejected"):
                        c.restorer.validate_restored(c.root, SYNTHETIC_OUT, c.common,
                            c.policy, c.descriptor, c.utility)
                    auth.assert_called_once_with(c.root, SYNTHETIC_OUT, c.common,
                                                 c.policy, c.descriptor, c.utility)
                    read.assert_not_called()
                    copy_call.assert_not_called()

    def test_prepare_validates_original_context_before_any_input_copy(self):
        c = self.context
        tree = ast.parse(c.prepare_source)
        fn = next(node for node in tree.body if isinstance(node, ast.FunctionDef)
                  and node.name == "prepare")
        source = ast.get_source_segment(c.prepare_source, fn)
        self.assertEqual(source.count("resumer.acquire_originals("), 1)
        self.assertNotIn("restorer.restore(", source)
        self.assertIn("bindings == original334", source)
        self.assertLess(source.index("resumer.acquire_originals("), source.index("common.copy_exact("))
        self.assertLess(source.index("bindings == original334"), source.index("common.copy_exact("))

    def test_runner_revalidates_original_context_before_object_inventory(self):
        c = self.context
        self.assertEqual(c.run_source.count("restorer.validate_restored("), 1)
        self.assertLess(c.run_source.index("restorer.validate_restored("),
                        c.run_source.index('for path in (payload/"lib").rglob("*")'))
        self.assertLess(c.run_source.index("accepted == original334"),
                        c.run_source.index("        check_inputs({})"))
        self.assertLess(c.run_source.index("resumer.install_original_targets("),
                        c.run_source.index("fixed_files ="))
        self.assertLess(c.run_source.index("ready[name] = dict(targets[name],object_sha256=completed[name])"),
                        c.run_source.index("        check_inputs({})"))


def _mutation_case(case):
    def test(self):
        c = self.context
        base = self._base()
        for edit in case["edits"]:
            actual = _at(base[edit["domain"]], edit["path"])
            self.assertTrue(_same(actual, edit["before"]),
                            "actual before-value: " + case["id"])
            self.assertFalse(_same(edit["before"], edit["after"]),
                             "genuine mutation: " + case["id"])
            _replace(base[edit["domain"]], edit["path"], edit["after"])
        with self.assertRaises((ValueError, AssertionError), msg=case["label"]):
            if case["validator"] == "contract":
                self._contract(base["records"], base["descriptor"],
                               base["historical_policy"], base["two_descriptor"])
            elif case["validator"] == "bindings":
                c.restorer.bindings_and_locations(SYNTHETIC_OUT, base["descriptor"])
            elif case["validator"] == "success_metadata":
                c.restorer.original_success_metadata(base["metadata"], base["descriptor"])
            else:
                raise RuntimeError("unknown mutation validator")
    return test

def _text_case(path):
    def test(self):
        c = self.context
        texts = dict(c.texts)
        actual = texts[path]
        self.assertEqual(hashlib.sha256(actual).hexdigest(),
                         c.descriptor["text_pins"][path]["sha256"])
        self.assertEqual(len(actual), c.descriptor["text_pins"][path]["bytes"])
        texts[path] = actual + b"\n"
        self.assertNotEqual(texts[path], actual)
        with self.assertRaises(ValueError):
            c.restorer.validate_texts(texts, c.descriptor)
    return test

def _text_shape_case(kind):
    def test(self):
        c = self.context
        texts = dict(c.texts)
        first = sorted(texts)[0]
        if kind == "missing":
            del texts[first]
        elif kind == "extra":
            texts["unselected-original.txt"] = b""
        elif kind == "not_bytes":
            texts[first] = texts[first].decode()
        else:
            raise RuntimeError("unknown text shape")
        with self.assertRaises(ValueError):
            c.restorer.validate_texts(texts, c.descriptor)
    return test

def _archive_case(kind):
    def test(self):
        c = self.context
        expected = c.previous.expected_archive_files(c.restorer.archive_view(c.descriptor))
        infos = [ZipInfo(name) for name in sorted(expected)]
        if kind == "duplicate":
            infos.append(ZipInfo(infos[0].filename))
        elif kind == "unselected":
            infos.append(ZipInfo("unselected.txt"))
        elif kind == "missing":
            infos.pop()
        elif kind == "absolute":
            infos[0] = ZipInfo("/absolute.txt")
        elif kind == "parent":
            infos[0] = ZipInfo("../parent.txt")
        elif kind == "backslash":
            infos[0] = ZipInfo("parent\\child.txt")
        elif kind == "symlink":
            infos[0].create_system = 3
            infos[0].external_attr = (stat.S_IFLNK | 0o777) << 16
        elif kind == "noncanonical":
            infos[0] = ZipInfo("./" + infos[0].filename)
        elif kind == "unselected_directory":
            infos.append(ZipInfo("unselected-directory/"))
        else:
            raise RuntimeError("unknown archive case")
        with self.assertRaises(ValueError):
            c.previous.safe_archive_names(infos, expected)
    return test

def _install(cls, name, test):
    _need(not hasattr(cls, name), "unique fixture method: " + name)
    test.__name__ = name
    setattr(cls, name, test)

def load_suite(root, policy, common, restorer):
    """Return (suite, authored case metadata) after exact source/data loading.

    The caller supplies actual G modules and authenticates current branch/PINS.
    Nothing here mutates os.environ or substitutes historical values for G.
    """
    context = _read_context(root, policy, common, restorer)
    cls = type("PinnedOriginalThreeContracts", (OriginalThreeContracts,),
               {"context": context})
    for case in context.cases:
        _install(cls, "test_mutation_" + case["id"], _mutation_case(case))
    for i, path in enumerate(sorted(context.texts)):
        _install(cls, "test_text_corruption_%02d" % i, _text_case(path))
    shapes = ("missing", "extra", "not_bytes")
    for kind in shapes:
        _install(cls, "test_text_shape_" + kind, _text_shape_case(kind))
    archive_cases = ("duplicate", "unselected", "missing", "absolute", "parent",
                     "backslash", "symlink", "noncanonical", "unselected_directory")
    for kind in archive_cases:
        _install(cls, "test_archive_" + kind, _archive_case(kind))
    static_names = sorted(name for name in OriginalThreeContracts.__dict__
                          if name.startswith("test_"))
    validators = {}
    for case in context.cases:
        key = case["validator"]
        validators[key] = validators.get(key, 0) + 1
    expected = len(static_names) + len(context.cases) + len(context.texts) + \
               len(shapes) + len(archive_cases)
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(cls)
    _need(suite.countTestCases() == expected, "exact constructed fixture inventory")
    metadata = {
        "schema": "p196.original-three.pure-fixture-suite.v1",
        "authored_cases": expected, "constructed_cases": suite.countTestCases(),
        "executed_by_loader": 0, "static_cases": len(static_names),
        "mutation_cases": len(context.cases), "mutation_validators": validators,
        "text_corruption_cases": len(context.texts), "text_shape_cases": len(shapes),
        "archive_name_cases": len(archive_cases), "static_names": static_names,
        "descriptor_sha256": DESCRIPTOR_SHA256,
        "historical_F_policy_sha256": HISTORICAL_POLICY_SHA256,
        "original_context": 331, "restored_original_context": 334,
        "fresh_G_modules": 2, "fresh_G_actions": 8, "fresh_G_full_assertions": 6,
        "legacy_G_child_planned_modules": 6, "legacy_G_child_planned_actions": 24,
        "legacy_G_child_planned_full_assertions": 16,
        "complete_G_context": 340, "actual_environment_preserved": True,
        "original_success_API_vectors": "derived identities, not raw response bytes",
        "original_archive_or_object_access": False, "native_actions": 0,
        "active_admission_owned_by_caller": True}
    return suite, metadata

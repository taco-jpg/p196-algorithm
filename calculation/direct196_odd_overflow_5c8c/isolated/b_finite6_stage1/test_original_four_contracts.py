#!/usr/bin/env python3
"""Pure original-four contract fixtures. Authored source only; no execution claim.

The caller owns real current G admission, policy/PINS, branch, IO ordering,
stale-cache gates and all native actions. This adapter reads only pinned text
fixtures and invokes the selected pure validators. It never rewrites the
environment, imports old test suites, acquires archives or copies objects.
"""
import copy
import hashlib
import json
import os
import unittest
from pathlib import Path

CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/b_finite6_stage1"
FIXTURES = CONTROL + "/original_four_fixture"
CATALOG_SHA256 = "c9bcfd69ca8b1bfb8c856bc1a0e55b1886769f743e52369f9198b59b27eaa27c"
COMPLETED = [
    "P196.Direct196Overflow.BNinthGrowthRelation",
    "P196.Direct196Overflow.BTenthNoGrowthPrefix",
    "P196.Direct196Overflow.BEleventhGrowthRelation",
    "P196.Direct196Overflow.BGrowingYThirteenObstruction",
]
FRESH = [
    "P196.Direct196Overflow.BShortReturnObstructions",
    "P196.Direct196Overflow.BThirteenGrowthRelation",
]
EXPECTED_ROUTES = {"contract": 356, "texts": 56, "context": 114, "api": 64}


def _need(ok, message):
    if not ok:
        raise AssertionError(message)


def _sha(raw):
    return hashlib.sha256(raw).hexdigest()


def _same(left, right):
    return json.dumps(left, sort_keys=True, separators=(",", ":")) == json.dumps(
        right, sort_keys=True, separators=(",", ":"))


def _type(value):
    if value is None:
        return "null"
    if isinstance(value, bool):
        return "boolean"
    if isinstance(value, (int, float)):
        return "number"
    if isinstance(value, str):
        return "string"
    if isinstance(value, list):
        return "array"
    if isinstance(value, dict):
        return "object"
    raise AssertionError("unsupported fixture value type")


def _get(value, path):
    for key in path:
        if isinstance(value, dict):
            _need(key in value, "genuine existing fixture key")
        elif isinstance(value, list):
            _need(isinstance(key, int) and 0 <= key < len(value),
                  "genuine existing fixture index")
        else:
            raise AssertionError("fixture path traverses scalar")
        value = value[key]
    return value


def _replace(value, path, after):
    _need(bool(path), "a specific existing field is required")
    parent = _get(value, path[:-1])
    _get(value, path)
    parent[path[-1]] = copy.deepcopy(after)


def _read_exact(root, path, pin):
    target = root / path
    _need(target.is_file() and not target.is_symlink(), "pinned text fixture file")
    raw = target.read_bytes()
    _need(len(raw) == pin["bytes"] <= 1048576 and _sha(raw) == pin["sha256"],
          "whole exact fixture text bytes: " + path)
    return raw


def _different(value):
    if isinstance(value, bool):
        return not value
    if isinstance(value, (int, float)):
        return value + 1
    if isinstance(value, str):
        return value + "_MUTATED"
    if isinstance(value, list):
        return value + ["MUTATED"]
    if isinstance(value, dict):
        return {"MUTATED": True}
    if value is None:
        return "MUTATED"
    raise AssertionError("unsupported restoration field")


def _reconstruct334(raw323, descriptor):
    _need(len(raw323) == 323, "exact raw323 dictionary")
    result = copy.deepcopy(raw323)
    for bindings in (descriptor["accepted331"]["original_eight_bindings"],
                     descriptor["accepted334"]["original_three_bindings"]):
        _need(not (set(result) & set(bindings)), "disjoint original input bindings")
        result.update(copy.deepcopy(bindings))
    _need(len(result) == 334, "raw323 plus original eight plus original three")
    return result


def _expected_restoration(policy, descriptor):
    return {
        "schema": "p196.b-finite6.original-four-restoration.v1",
        "status": "ORIGINAL_FOUR_CONTRACTS_AUTHENTICATED_NO_LEAN",
        "source_commit": os.environ["GITHUB_SHA"],
        "run_id": os.environ["GITHUB_RUN_ID"],
        "run_attempt": 1,
        "policy_sha256": os.environ["PINS_SHA256"],
        "descriptor_sha256": policy["resume_four"]["descriptor_sha256"],
        "completed_modules": COMPLETED,
        "original_actions_reused": 16,
        "original_actions_repeated": 0,
        "original_mathematical_modules": 4,
        "original_mathematical_assertions": 10,
        "prior_original_input_actions_reused": 44,
        "prior_original_input_actions_repeated": 0,
        "accepted_inputs": 334,
        "ready_context_after_install": 338,
        "complete_context": 340,
        "fresh_modules": FRESH,
        "fresh_actions": 8,
        "fresh_mathematical_assertions": 6,
        "definition_theorem_credit": 0,
        "origins": descriptor["original_contract_origins"],
        "original_global_status": "FAILED_INCOMPLETE",
        "historical_original_g_three_restoration": descriptor["current_restoration_records"],
        "current_child_plan": {
            "interpretation": "RETAINED_LEGACY_G_PLAN_NOT_CURRENT_FRESH_CREDIT",
            "fresh_modules": policy["target_order"],
            "fresh_actions": 24,
            "fresh_mathematical_assertions": 16,
            "accepted_inputs": 334,
            "complete_context": 340,
        },
        "historical_child_plans_retained": True,
        "new_acceptance_claimed": False,
        "Lean_invocations": 0,
        "ledger_writes": 0,
        "nested_archive_acquisitions": 0,
    }


def load_suite(root, policy, common, resumer):
    """Return (TestSuite, authored count metadata), without running any tests."""
    root = Path(root)
    catalog_path = root / FIXTURES / "catalog.json"
    _need(catalog_path.is_file() and not catalog_path.is_symlink(),
          "fixed original-four fixture catalog")
    catalog_raw = catalog_path.read_bytes()
    _need(_sha(catalog_raw) == CATALOG_SHA256, "exact fixture catalog")
    catalog = json.loads(catalog_raw)
    _need(catalog["schema"] == "p196.b-finite6.original-four-fixture-catalog.v1" and
          catalog["negative_cases"] == 590 and
          catalog["routes"] == EXPECTED_ROUTES and
          catalog["execution_claimed"] is False, "authored fixture scope")
    source_map = json.loads(_read_exact(
        root, FIXTURES + "/sources.json", catalog["files"]["sources.json"]))
    raw323_bytes = _read_exact(root, FIXTURES + "/accepted323.json",
                              catalog["files"]["accepted323.json"])
    raw323 = json.loads(raw323_bytes)
    sources = source_map["sources"]
    _need(set(sources) == {"descriptor", "raw323"} |
          {"text:" + name for name in resumer.load_descriptor(root, common, policy)["text_pins"]},
          "all56 original texts, descriptor and raw323 are explicitly bound")
    descriptor_raw = _read_exact(root, sources["descriptor"]["repository_path"],
                                 sources["descriptor"]["pin"])
    descriptor = json.loads(descriptor_raw)
    selected_descriptor = resumer.load_descriptor(root, common, policy)
    _need(_same(descriptor, selected_descriptor), "fixture custody is current selected custody")
    texts = {}
    for source_id, item in sources.items():
        if source_id.startswith("text:"):
            texts[source_id[5:]] = _read_exact(root, item["repository_path"], item["pin"])
    records = {name: json.loads(raw) for name, raw in texts.items() if name.endswith(".json")}
    old_raw, old_policy = resumer.original_policy(root, common, policy)
    _need(old_raw == texts["policy.json"] and _same(old_policy, records["policy.json"]),
          "exact original policy; no predecessor normalization")
    previous = resumer.previous_helper(root, common, policy)
    prior = previous.load_descriptor(root, common, policy)
    historical_common, historical, eight, one, two, d8, d1, d2, substrate = (
        previous.historical_helpers(root, common, policy))
    descriptors = {"three": prior, "two": d2, "one": d1, "eight": d8}
    utility = common.load(root, policy["utility_path"], policy["utility_sha256"],
                          "b_finite6_original_four_fixture_utility")
    original334 = _reconstruct334(raw323, descriptor)
    cases = []
    for part in catalog["parts"]:
        _need(part["path"].startswith("cases/") and ".." not in part["path"].split("/"),
              "bounded literal case part path")
        group = json.loads(_read_exact(root, FIXTURES + "/" + part["path"], part))
        _need(isinstance(group, list) and len(group) == part["count"], "exact case part count")
        cases.extend(group)
    _need(len(cases) == 590 and len({case["id"] for case in cases}) == 590,
          "590 distinct genuine before-value vectors")
    route_counts = {key: 0 for key in EXPECTED_ROUTES}
    for case in cases:
        _need(case["validator"] in route_counts and
              case["expected_rejection"]["required"] is True and
              case["expected_rejection"]["execution_status"] == "UNEXECUTED",
              "explicit unexecuted rejection vector")
        route_counts[case["validator"]] += 1
    _need(route_counts == EXPECTED_ROUTES, "exact per-validator case accounting")

    def dispatch(case, current_texts=texts, current_records=records,
                 current_descriptor=descriptor, current_raw323=raw323):
        route = case["validator"]
        if route == "texts":
            return resumer.validate_texts(current_texts, current_descriptor)
        if route == "contract":
            return resumer.validate_original_contract(
                case["context"]["module"], current_texts, current_records,
                current_descriptor, policy, utility.audit_axioms)
        if route == "context":
            current334 = (original334 if current_raw323 is raw323 else
                          _reconstruct334(current_raw323, descriptor))
            return resumer.validate_original_context(
                current_texts, current_records, current_descriptor,
                policy, old_policy, prior, current334)
        if route == "api":
            return resumer.validate_context_api(
                current_records, descriptors, substrate.transport_api_metadata)
        raise AssertionError("unknown pure validator route")

    def negative(case):
        def test(self):
            # The genuine baseline must succeed outside the rejection context.
            dispatch(case)
            current_texts, current_records = dict(texts), dict(records)
            current_descriptor, current_raw323 = descriptor, raw323
            mutation, source_id = case["mutation"], case["source_id"]
            if mutation["kind"] == "replace_text_prefix":
                _need(source_id.startswith("text:"), "text source identity")
                member = source_id[5:]
                before, after = mutation["before"].encode(), mutation["after"].encode()
                self.assertEqual(current_texts[member][:len(before)], before)
                self.assertNotEqual(before, after)
                current_texts[member] = after + current_texts[member][len(before):]
            else:
                self.assertEqual(mutation["kind"], "replace_json_value")
                if source_id == "descriptor":
                    current_descriptor = copy.deepcopy(descriptor)
                    target = current_descriptor
                elif source_id == "raw323":
                    current_raw323 = copy.deepcopy(raw323)
                    target = current_raw323
                else:
                    _need(source_id.startswith("text:"), "JSON text source identity")
                    member = source_id[5:]
                    current_records[member] = copy.deepcopy(records[member])
                    target = current_records[member]
                before = _get(target, mutation["path_segments"])
                self.assertEqual(_type(before), mutation["before_type"])
                self.assertTrue(_same(before, mutation["before"]), "genuine unmodified before-value")
                self.assertEqual(_type(mutation["after"]), mutation["after_type"])
                self.assertFalse(_same(before, mutation["after"]), "negative vector is not a no-op")
                _replace(target, mutation["path_segments"], mutation["after"])
            with self.assertRaises((ValueError, AssertionError)):
                dispatch(case, current_texts, current_records, current_descriptor, current_raw323)
        test.__doc__ = case["id"] + ": " + case["expected_rejection"]["reason"]
        return test

    methods = {"__module__": __name__}
    for case in cases:
        methods["test_negative_" + case["id"]] = negative(case)

    def positive_texts(self):
        self.assertIsNone(resumer.validate_texts(texts, descriptor))

    def positive_contract(name):
        def test(self):
            result = resumer.validate_original_contract(
                name, texts, records, descriptor, policy, utility.audit_axioms)
            self.assertTrue(_same(result, descriptor["original_global_bindings"][name]))
        return test

    def positive_context(self):
        self.assertIsNone(resumer.validate_original_context(
            texts, records, descriptor, policy, old_policy, prior, original334))

    def positive_api(self):
        self.assertIsNone(resumer.validate_context_api(
            records, descriptors, substrate.transport_api_metadata))

    def positive_dictionary(self):
        self.assertEqual(len(raw323), 323)
        self.assertEqual(len(original334), 334)
        raw = (json.dumps(original334, indent=2, sort_keys=True) + "\n").encode()
        self.assertEqual(len(raw), descriptor["accepted334"]["derived_map_pin"]["bytes"])
        self.assertEqual(_sha(raw), descriptor["accepted334"]["derived_map_pin"]["sha256"])

    def positive_failed_boundary(self):
        self.assertIsNone(descriptor["original_acceptance"])
        self.assertNotIn("acceptance.json", texts)
        self.assertEqual(records["execution.json"]["target_order"], COMPLETED + FRESH)
        self.assertEqual(records["execution.json"]["completed_targets"], COMPLETED)
        self.assertEqual(len(records["execution.json"]["reused_input_native_modules"]), 11)
        failed = descriptor["failed_boundary"]
        self.assertEqual(failed["global_index"], 4)
        self.assertEqual(failed["phase"], "strict-build-0")
        self.assertEqual(failed["module"], FRESH[0])
        self.assertEqual(failed["unattempted"], FRESH[1])
        self.assertIs(failed["failed_object_selected"], False)
        self.assertIs(failed["whole_gate_acceptance"], False)
        self.assertEqual(texts[failed["diagnostic_member"]], b"INTERNAL PANIC: out of memory\n")
        self.assertEqual(failed["original_action"]["status"], "failed")
        self.assertEqual(failed["original_action"]["exit_code"], 1)
        self.assertIs(failed["original_action"]["wall_timeout"], False)
        self.assertNotIn(FRESH[0], descriptor["object_pins"])
        self.assertNotIn(FRESH[1], descriptor["object_pins"])

    def positive_routes(self):
        self.assertEqual(len(descriptor["text_pins"]), 56)
        self.assertEqual(len(descriptor["binary_pins"]), 5)
        self.assertEqual(set(descriptor["object_pins"]), set(COMPLETED))
        opaque = descriptor["prior_three"]["opaque_member"]
        self.assertEqual(opaque, "original_three/original.zip")
        self.assertEqual(descriptor["binary_pins"][opaque], {
            "bytes": prior["transport"]["artifact_bytes"],
            "sha256": prior["transport"]["artifact_sha256"]})
        for index, name in enumerate(COMPLETED):
            route = descriptor["contract_locations"][name]
            short = name.rsplit(".", 1)[1]
            node = "targets/" + str(index).zfill(2) + "_" + short
            self.assertEqual(route["carrier_members"], [])
            self.assertEqual(route["receipt_member"], node + "/execution.json")
            self.assertEqual(route["target_member"], node + "/target-0.json")
            self.assertEqual(route["import_audit_member"], node + "/AuditTarget0.lean")
        self.assertEqual(set(descriptor["current_restoration_records"]), {"original_three"})
        self.assertTrue(_same(
            records["original_three/restoration.json"]["historical_current_restoration_records"],
            prior["current_restoration_records"]))

    expected_restoration = _expected_restoration(policy, descriptor)

    def positive_restoration(self):
        actual = resumer.restoration_fields(policy, descriptor)
        self.assertTrue(_same(actual, expected_restoration))
        self.assertEqual(actual["fresh_modules"], FRESH)
        self.assertEqual(actual["fresh_actions"], 8)
        self.assertEqual(actual["fresh_mathematical_assertions"], 6)
        self.assertEqual(actual["current_child_plan"]["fresh_modules"], COMPLETED + FRESH)
        self.assertEqual(actual["current_child_plan"]["fresh_actions"], 24)
        self.assertEqual(actual["current_child_plan"]["fresh_mathematical_assertions"], 16)

    def negative_restoration(key):
        def test(self):
            actual = resumer.restoration_fields(policy, descriptor)
            self.assertTrue(_same(actual, expected_restoration), "genuine current restoration before-value")
            changed = copy.deepcopy(actual)
            changed[key] = _different(changed[key])
            self.assertFalse(_same(changed[key], actual[key]))
            with self.assertRaises((ValueError, AssertionError)):
                resumer.fields(changed, expected_restoration, "current outer restoration mutation")
        return test

    methods["test_positive_all56_original_texts"] = positive_texts
    for index, name in enumerate(COMPLETED):
        methods["test_positive_original_contract_" + str(index)] = positive_contract(name)
    methods["test_positive_original_global_context"] = positive_context
    methods["test_positive_all12_current_context_api_replies"] = positive_api
    methods["test_positive_raw323_plus_eight_plus_three"] = positive_dictionary
    methods["test_positive_failure_without_acceptance"] = positive_failed_boundary
    methods["test_positive_exact_routes_and_nested_contexts"] = positive_routes
    methods["test_positive_current_restoration_with_legacy_child_plan"] = positive_restoration
    for key in expected_restoration:
        methods["test_negative_current_restoration_" + key] = negative_restoration(key)
    case_type = type("OriginalFourContractFixtures", (unittest.TestCase,), methods)
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(case_type)
    metadata = {
        "schema": "p196.b-finite6.original-four-fixture-counts.v1",
        "status": "AUTHORED_UNEXECUTED_BY_FIXTURE_AUTHOR",
        "case_count": suite.countTestCases(),
        "original_negative_cases": 590,
        "original_genuine_before_values": 590,
        "current_restoration_negative_cases": len(expected_restoration),
        "positive_cases": 11,
        "routes": EXPECTED_ROUTES,
        "original_modules": 4, "original_full_assertions": 10, "original_actions": 16,
        "fresh_modules": 2, "fresh_full_assertions": 6, "fresh_actions": 8,
        "accepted_inputs": 334, "ready_context": 338, "complete_context": 340,
        "original_text_members": 56, "current_context_api_replies": 12,
        "object_payloads_read": 0, "archives_read": 0, "requests": 0,
        "native_invocations": 0, "fixture_author_execution_claimed": False,
        "caller_owns_current_admission_and_io_order": True,
    }
    _need(metadata["case_count"] == 590 + len(expected_restoration) + 11,
          "exact declared test method accounting")
    return suite, metadata

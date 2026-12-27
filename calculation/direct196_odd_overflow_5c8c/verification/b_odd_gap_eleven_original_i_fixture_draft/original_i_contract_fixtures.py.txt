#!/usr/bin/env python3
"""Pure original-I contract fixtures; current acquisition/admission/order tests belong to J main."""
import copy, hashlib, json, os, tempfile, unittest
from pathlib import Path
from unittest.mock import patch

CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/b_odd_gap_eleven_stage1"
NAME = "P196.Direct196Overflow.BFiveMFourReturnUpperCut"
CATALOG = CONTROL+"/original_i_fixture/catalog.json"
SOURCES = CONTROL+"/original_i_fixture_sources.json"


def _sha(raw):
    return hashlib.sha256(raw).hexdigest()


def _type(value):
    if value is None:
        return "null"
    if type(value) is bool:
        return "bool"
    if type(value) is int:
        return "int"
    if type(value) is float:
        return "float"
    if type(value) is str:
        return "str"
    if type(value) is list:
        return "array"
    if type(value) is dict:
        return "object"
    raise AssertionError("unsupported fixture value type")


def _typed_equal(left, right):
    if type(left) is not type(right):
        return False
    if type(left) is list:
        return len(left) == len(right) and all(_typed_equal(a,b) for a,b in zip(left,right))
    if type(left) is dict:
        return set(left) == set(right) and all(_typed_equal(left[k],right[k]) for k in left)
    return left == right


def _get(value, path):
    for key in path:
        value = value[key]
    return value


def _put(value, path, replacement):
    if not path:
        raise AssertionError("whole fixture root replacement is not allowed")
    parent = _get(value,path[:-1])
    parent[path[-1]] = replacement


def _changed(value):
    if type(value) is bool:
        return not value
    if type(value) is int:
        return value+1
    if type(value) is float:
        return value+1
    if type(value) is str:
        return value+"__fixture_reject"
    if type(value) is list:
        return value[:-1] if value else ["__fixture_reject"]
    if type(value) is dict:
        return dict(value,__fixture_reject=True)
    raise AssertionError("unsupported current envelope mutation")


def _case(label, operation):
    operation.__name__ = "test_"+label
    return unittest.FunctionTestCase(operation,description=label)


def load_suite(root, policy, common, restorer):
    """Return an authored pure suite and exact declared counts; never invoke an old suite setup."""
    root = Path(root)
    common.scope(policy)
    sources = common.jread(common.pinned(root,SOURCES,policy["program_sha256"][SOURCES]))
    catalog = common.jread(common.pinned(root,CATALOG,policy["program_sha256"][CATALOG]))
    if sources["schema"] != "p196.b-odd-gap-eleven.original-i-fixture-sources.v1":
        raise AssertionError("exact original I source map")
    if catalog["schema"] != "p196.b-odd-gap-eleven.original-i-fixture-catalog.v1":
        raise AssertionError("exact original I mutation catalog")
    descriptor = restorer.load_descriptor(root,common,policy)
    helpers = restorer.historical_helpers(root,common,policy)
    i_common,i_policy,three,d3,f_common,f_policy,eight,one,two,d8,d1,d2,previous = helpers
    utility = common.load(root,policy["utility_path"],policy["utility_sha256"],
                          "b_odd_gap_eleven_original_i_fixture_utility")
    if sources["descriptor_sha256"] != policy["reuse_i"]["descriptor_sha256"]:
        raise AssertionError("original I descriptor used by current J")
    entries = sources["texts"]
    if {item["member"] for item in entries} != set(descriptor["text_pins"]) or len(entries) != 29:
        raise AssertionError("all29 original I saved text paths")
    texts = {}
    for item in entries:
        pin = descriptor["text_pins"][item["member"]]
        if item["bytes"] != pin["bytes"] or item["sha256"] != pin["sha256"]:
            raise AssertionError("original text source-map pin")
        raw = common.pinned(root,item["source_path"],pin["sha256"]).read_bytes()
        if len(raw) != pin["bytes"]:
            raise AssertionError("original saved text size")
        texts[item["member"]] = raw
    restorer.validate_texts(texts,descriptor)
    records = {path:json.loads(raw) for path,raw in texts.items() if path.endswith(".json")}
    base_pin = sources["original323"]
    raw323 = common.pinned(root,base_pin["source_path"],base_pin["sha256"]).read_bytes()
    authority = descriptor["accepted334"]["original323"]
    if len(raw323) != base_pin["bytes"] or len(raw323) != authority["bytes"] or \
       _sha(raw323) != authority["sha256"]:
        raise AssertionError("genuine saved raw323 bytes; no reconstructed raw catalog")
    original323 = json.loads(raw323)
    finite8 = copy.deepcopy(descriptor["accepted334"]["original_eight_bindings"])
    three_bindings = copy.deepcopy(descriptor["accepted334"]["original_three_bindings"])
    if len(original323) != 323 or set(original323)&set(finite8) or \
       (set(original323)|set(finite8))&set(three_bindings):
        raise AssertionError("disjoint323 plus8 plus3")
    original334 = dict(original323,**finite8,**three_bindings)
    roots = {"records":records,"descriptor":descriptor,"i_policy":i_policy,
             "original334":original334,"finite8":finite8,"three_bindings":three_bindings,
             "d3":d3,"d2":d2,"d1":d1,"d8":d8}
    probe = unittest.TestCase()

    def invoke(phase, current):
        if phase == "contract":
            return restorer.validate_i_contract(texts,current["records"],current["descriptor"],
                                               current["i_policy"],utility.audit_axioms)
        if phase == "context":
            return restorer.validate_original_context(texts,current["records"],current["descriptor"],
                current["i_policy"],current["d3"],current["d8"],current["original334"],
                current["finite8"],current["three_bindings"])
        if phase == "api":
            return restorer.validate_context_api(texts,current["records"],current["descriptor"],
                current["d3"],current["d2"],current["d1"],current["d8"],previous.transport_api_metadata)
        if phase == "bindings":
            return restorer.bindings_and_locations(Path("__fixture_metadata_only__"),current["descriptor"])
        raise AssertionError("unknown pure original-I fixture phase")

    def assert_current(child, outer):
        # These identities come from the actual already-admitted J environment; no environment is rewritten.
        for key,variable in (("source_commit","GITHUB_SHA"),("run_id","GITHUB_RUN_ID"),
                             ("policy_sha256","PINS_SHA256")):
            probe.assertEqual(child[key],os.environ[variable])
            probe.assertEqual(outer[key],os.environ[variable])
        probe.assertTrue(restorer.same(child,three.restoration_fields(i_policy,d3)))
        probe.assertEqual(child["fresh_modules"],[NAME])
        probe.assertEqual((child["accepted_inputs"],child["fresh_actions"],
                           child["fresh_mathematical_assertions"],child["complete_context"]),(334,4,2,335))
        probe.assertEqual(child["completed_modules"],d3["completed_modules"])
        probe.assertEqual((child["original_actions_reused"],child["original_mathematical_assertions"]),(12,15))
        probe.assertTrue(restorer.same(child["historical_current_restoration_records"],
                                       d3["current_restoration_records"]))
        probe.assertEqual(outer["completed_modules"],[NAME])
        probe.assertEqual((outer["original_actions_reused"],outer["original_mathematical_assertions"]),(4,2))
        probe.assertEqual(outer["fresh_modules"],policy["target_order"])
        probe.assertEqual(len(outer["fresh_modules"]),31)
        probe.assertEqual((outer["accepted_inputs"],outer["fresh_actions"],outer["complete_context"]),(335,124,366))
        probe.assertEqual((outer["fresh_mathematical_modules"],outer["fresh_mathematical_assertions"]),(30,98))
        probe.assertEqual((outer["fresh_definition_modules"],outer["fresh_definition_signatures"],
                           outer["definition_theorem_credit"]),(1,3,0))
        probe.assertEqual(outer["current_api_snapshot_count"],15)
        probe.assertEqual(outer["all_original_input_actions_reused"],48)
        probe.assertEqual(outer["nested_archive_acquisitions"],0)
        probe.assertEqual(outer["Lean_invocations"],0)
        probe.assertIs(outer["new_acceptance_claimed"],False)
        expected_child = {"kind":"UNCHANGED_LEGACY_RESTORE_PROTOCOL",
            "current_execution_plan_owner":"restore_i","planned_fresh_modules":[NAME],
            "planned_fresh_actions":4,"planned_fresh_mathematical_assertions":2,
            "accepted_inputs":334,"complete_context":335}
        probe.assertTrue(restorer.same(outer["child_original_three_context"],expected_child))
        probe.assertEqual(outer["current_original_three_restoration_sha256"],
                          _sha((json.dumps(child,indent=2,sort_keys=True)+"\n").encode()))

    def joined335():
        invoke("contract",roots)
        invoke("context",roots)
        added,locations = invoke("bindings",roots)
        probe.assertEqual(set(added),{NAME})
        probe.assertEqual(set(locations),{NAME})
        probe.assertFalse(set(original334)&set(added))
        combined = dict(original334,**added)
        probe.assertEqual(len(combined),335)
        counts = {}
        for binding in combined.values():
            probe.assertIs(binding["new_compilation"],False)
            probe.assertIs(binding["new_replay"],False)
            key = binding["acceptance_source"]
            counts[key] = counts.get(key,0)+1
        probe.assertEqual(counts,descriptor["accepted335"]["provenance_counts"])
        probe.assertEqual(counts,policy["expected_provenance_counts"])
        probe.assertEqual(set(combined),{n for group in policy["input_modules"].values() for n in group})
        probe.assertFalse(set(combined)&set(policy["target_order"]))
        return combined

    def envelope_check(spec=None):
        # Only this envelope-focused unit stubs materialization validation.
        # The actual contract/join validators above run as separate genuine positive and mutation cases.
        invoke("contract",roots)
        invoke("context",roots)
        original_i,i_locations = restorer.bindings_and_locations(Path("__fixture_metadata_only__"),descriptor)
        _,finite_locations = eight.bindings_and_locations(Path("__fixture_metadata_only__"),d8)
        _,three_locations = three.bindings_and_locations(Path("__fixture_metadata_only__"),d3)
        result = (finite8,finite_locations,three_bindings,three_locations,
                  original_i,i_locations,original323,dict(original334,**original_i))
        child,outer = three.restoration_fields(i_policy,d3),restorer.restoration_fields(policy,descriptor)
        assert_current(child,outer)
        with tempfile.TemporaryDirectory(prefix="p196-original-i-envelope-") as folder:
            out = Path(folder)
            (out/"original_three").mkdir()
            (out/"original_i").mkdir()
            common.atomic(out/"original_three/restoration.json",child)
            common.atomic(out/"original_i/restoration.json",outer)
            with patch.object(restorer,"validate_all",return_value=result), \
                 patch.object(restorer,"historical_helpers",return_value=helpers):
                # Baseline validation is deliberately outside every negative exception context.
                probe.assertIs(restorer.validate_restored(root,out,common,policy,descriptor,utility),result)
                if spec is None:
                    return
                which = spec["envelope"]
                path = out/("original_three" if which == "child" else "original_i")/"restoration.json"
                value = copy.deepcopy(child if which == "child" else outer)
                if spec["mutation"] == "compact_json_same_parsed_fields":
                    original_bytes = path.read_bytes()
                    compact = json.dumps(value,sort_keys=True,separators=(",",":")).encode()
                    probe.assertNotEqual(compact,original_bytes)
                    probe.assertTrue(restorer.same(json.loads(compact),json.loads(original_bytes)))
                    path.write_bytes(compact)
                else:
                    before = _get(value,spec["path"])
                    after = _changed(before)
                    probe.assertEqual(_type(before),_type(after))
                    probe.assertFalse(_typed_equal(before,after))
                    _put(value,spec["path"],after)
                    common.atomic(path,value)
                with probe.assertRaises(ValueError):
                    restorer.validate_restored(root,out,common,policy,descriptor,utility)

    def assert_catalog_before_values():
        for spec in catalog["original_mutations"]:
            before = _get(roots[spec["container"]],spec["path"])
            probe.assertTrue(_typed_equal(before,spec["before"]),spec["id"])
            probe.assertEqual(_type(before),spec["before_type"])
            probe.assertEqual(_type(spec["after"]),spec["after_type"])
            probe.assertEqual(spec["before_type"],spec["after_type"])
            probe.assertFalse(_typed_equal(before,spec["after"]),spec["id"])

    positives = [
        ("original29_texts",lambda:restorer.validate_texts(texts,descriptor)),
        ("original_I_four_actions_full2",lambda:invoke("contract",roots)),
        ("complete_original334_join",lambda:invoke("context",roots)),
        ("original_twelve_nested_API_records",lambda:invoke("api",roots)),
        ("original_I_binding_and_route",lambda:invoke("bindings",roots)),
        ("complete335_reuse_accounting",joined335),
        ("current_outer_and_historical_child_plans",lambda:assert_current(
            three.restoration_fields(i_policy,d3),restorer.restoration_fields(policy,descriptor))),
        ("actual_current_writer_envelopes",envelope_check),
        ("all_typed_original_before_values",assert_catalog_before_values),
    ]
    suite = unittest.TestSuite(_case("positive_"+label,operation) for label,operation in positives)

    def original_negative(spec):
        def operation():
            invoke(spec["phase"],roots)
            before = _get(roots[spec["container"]],spec["path"])
            probe.assertTrue(_typed_equal(before,spec["before"]),spec["id"])
            probe.assertEqual(_type(before),spec["before_type"])
            probe.assertEqual(_type(spec["after"]),spec["after_type"])
            probe.assertFalse(_typed_equal(before,spec["after"]))
            altered = dict(roots)
            altered[spec["container"]] = copy.deepcopy(roots[spec["container"]])
            _put(altered[spec["container"]],spec["path"],copy.deepcopy(spec["after"]))
            with probe.assertRaises(ValueError):
                invoke(spec["phase"],altered)
        return _case(spec["id"],operation)

    def text_negative(spec):
        def operation():
            restorer.validate_texts(texts,descriptor)
            before = texts[spec["path"]]
            probe.assertEqual(len(before),spec["before"]["bytes"])
            probe.assertEqual(_sha(before),spec["before"]["sha256"])
            altered = dict(texts)
            altered[spec["path"]] = before+b"\n"
            probe.assertNotEqual(altered[spec["path"]],before)
            with probe.assertRaises(ValueError):
                restorer.validate_texts(altered,descriptor)
        return _case(spec["id"],operation)

    for spec in catalog["original_mutations"]:
        suite.addTest(original_negative(spec))
    for spec in catalog["text_corruptions"]:
        suite.addTest(text_negative(spec))
    for spec in catalog["current_envelope_mutations"]:
        def operation(item=spec):
            envelope_check(item)
        suite.addTest(_case(spec["id"],operation))
    counts = dict(catalog["counts"])
    probe.assertEqual(counts["positive_cases"],len(positives))
    probe.assertEqual(counts["typed_original_negative_cases"],len(catalog["original_mutations"]))
    probe.assertEqual(counts["original_text_corruption_cases"],len(catalog["text_corruptions"]))
    probe.assertEqual(counts["current_envelope_negative_cases"],len(catalog["current_envelope_mutations"]))
    probe.assertEqual(counts["negative_cases"],sum(counts[k] for k in (
        "typed_original_negative_cases","original_text_corruption_cases","current_envelope_negative_cases")))
    probe.assertEqual(counts["total_cases"],counts["positive_cases"]+counts["negative_cases"])
    probe.assertEqual(suite.countTestCases(),counts["total_cases"])
    counts.update({"scope":"original_I_pure_contracts_and_current_envelopes",
        "includes_historical_F_cases":0,"includes_original_three_cases":0,
        "includes_current_J_admission_or_acquisition_tests":0,
        "materialization_stub_used_only_for_current_envelope_tests":True})
    return suite,counts

#!/usr/bin/env python3
"""Pure original-J3 contract fixtures; current acquisition/admission/order tests belong to main."""
import copy, hashlib, json, os, tempfile, unittest
from pathlib import Path
from unittest.mock import patch

CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/b_odd_gap_eleven_stage1"
CATALOG = CONTROL+"/original_j_three_fixture/catalog.json"
SOURCES = CONTROL+"/original_j_three_fixture_sources.json"
EXPECTED_RESTORER_SHA = "03872cd132db43dedffa51fc102d0fc81da300e250dce0d98f1708efd4e6b530"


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


def load_suite(root, policy, common, resumer):
    """Build the source-only declared suite using the real admitted current context."""
    root = Path(root)
    common.scope(policy)
    helper_path = CONTROL+"/restore_j_three.py"
    if policy["program_sha256"].get(helper_path) != EXPECTED_RESTORER_SHA:
        raise AssertionError("exact selected original-J3 restorer")
    common.pinned(root,helper_path,EXPECTED_RESTORER_SHA)
    sources = common.jread(common.pinned(root,SOURCES,policy["program_sha256"][SOURCES]))
    catalog = common.jread(common.pinned(root,CATALOG,policy["program_sha256"][CATALOG]))
    if sources["schema"] != "p196.b-odd-gap-eleven.original-j-three-fixture-sources.v1":
        raise AssertionError("exact original-J3 source map")
    if catalog["schema"] != "p196.b-odd-gap-eleven.original-j-three-fixture-catalog.v1":
        raise AssertionError("exact original-J3 mutation catalog")
    descriptor = resumer.load_descriptor(root,common,policy)
    history = resumer.historical_helpers(root,common,policy)
    old_common,old_policy,previous,prior = history[:4]
    i_common,i_policy,three,d3,f_common,f_policy,eight,one,two,d8,d1,d2,substrate = history[4:]
    utility = common.load(root,policy["utility_path"],policy["utility_sha256"],
                          "b_odd_gap_eleven_original_j_three_fixture_utility")
    if sources["descriptor_sha256"] != policy["reuse_j_three"]["descriptor_sha256"]:
        raise AssertionError("original J3 descriptor used by the current continuation")
    entries = sources["texts"]
    if {item["member"] for item in entries} != set(descriptor["text_pins"]) or len(entries) != 51:
        raise AssertionError("all51 original J saved text paths")
    texts = {}
    for item in entries:
        pin = descriptor["text_pins"][item["member"]]
        if item["bytes"] != pin["bytes"] or item["sha256"] != pin["sha256"] or \
           policy["program_sha256"].get(item["source_path"]) != pin["sha256"]:
            raise AssertionError("original text source-map and current program pin")
        raw = common.pinned(root,item["source_path"],pin["sha256"]).read_bytes()
        if len(raw) != pin["bytes"]:
            raise AssertionError("original saved text size")
        texts[item["member"]] = raw
    resumer.validate_texts(texts,descriptor)
    records = {path:json.loads(raw) for path,raw in texts.items() if path.endswith(".json")}
    base_pin = sources["original323"]
    raw323 = common.pinned(root,base_pin["source_path"],base_pin["sha256"]).read_bytes()
    authority = descriptor["accepted335"]["original323"]
    if policy["program_sha256"].get(base_pin["source_path"]) != base_pin["sha256"] or \
       len(raw323) != base_pin["bytes"] or len(raw323) != authority["bytes"] or \
       _sha(raw323) != authority["sha256"]:
        raise AssertionError("genuine saved raw323 bytes, distinct from derived335 metadata")
    original323 = json.loads(raw323)
    prior_pin = sources["prior_I"]
    prior_raw = common.pinned(root,prior_pin["source_path"],prior_pin["sha256"]).read_bytes()
    if policy["program_sha256"].get(prior_pin["source_path"]) != prior_pin["sha256"] or \
       len(prior_raw) != prior_pin["bytes"] or not resumer.same(json.loads(prior_raw),prior):
        raise AssertionError("whole original I descriptor matches the genuine historical helper")
    finite8 = copy.deepcopy(descriptor["accepted335"]["original_eight_bindings"])
    three_bindings = copy.deepcopy(descriptor["accepted335"]["original_three_bindings"])
    original_i = copy.deepcopy(descriptor["accepted335"]["original_i_bindings"])
    groups = (original323,finite8,three_bindings,original_i)
    if tuple(map(len,groups)) != (323,8,3,1) or \
       sum(map(len,groups)) != len(set().union(*(set(group) for group in groups))):
        raise AssertionError("disjoint323 plus8 plus3 plusI")
    original335 = dict(original323,**finite8,**three_bindings,**original_i)
    meta_out = Path("__fixture_metadata_only__")
    actual8,finite_locations = eight.bindings_and_locations(meta_out,d8)
    actual3,three_locations = three.bindings_and_locations(meta_out,d3)
    actual_i,i_locations = previous.bindings_and_locations(meta_out,prior)
    if not all(resumer.same(actual,wanted) for actual,wanted in (
            (actual8,finite8),(actual3,three_bindings),(actual_i,original_i))):
        raise AssertionError("unchanged nested eight-value result identities")
    roots = {"records":records,"descriptor":descriptor,"policy":policy,"old_policy":old_policy,
             "prior":prior,"finite8":finite8,"three_bindings":three_bindings,"original_i":original_i,
             "original323":original323,"original335":original335}
    nested = {previous.CACHE:prior,three.CACHE:d3,two.CACHE:d2,one.CACHE:d1,eight.CACHE:d8}
    probe = unittest.TestCase()

    def base_result(current):
        return (current["finite8"],finite_locations,current["three_bindings"],three_locations,
                current["original_i"],i_locations,current["original323"],current["original335"])

    def invoke(phase, current, name=None):
        if phase == "contract":
            return resumer.validate_original_contract(name,texts,current["records"],
                current["descriptor"],current["policy"],utility.audit_axioms)
        if phase == "context":
            return resumer.validate_original_context(texts,current["records"],current["descriptor"],
                current["policy"],current["old_policy"],current["prior"],base_result(current))
        if phase == "api":
            return resumer.validate_context_api(texts,current["records"],current["descriptor"],
                                                nested,substrate.transport_api_metadata)
        if phase == "bindings":
            return resumer.bindings_and_locations(meta_out,current["descriptor"])
        raise AssertionError("unknown pure original-J3 fixture phase")

    def assert_current(child_i, child_three, outer):
        # Values come from the actual already-admitted environment. No environment is patched.
        for key,variable in (("source_commit","GITHUB_SHA"),("run_id","GITHUB_RUN_ID"),
                             ("policy_sha256","PINS_SHA256")):
            for envelope in (child_i,child_three,outer):
                probe.assertEqual(envelope[key],os.environ[variable])
        probe.assertTrue(resumer.same(child_three,three.restoration_fields(i_policy,d3)))
        probe.assertTrue(resumer.same(child_i,previous.restoration_fields(old_policy,prior)))
        probe.assertEqual((child_three["accepted_inputs"],child_three["fresh_actions"],
            child_three["fresh_mathematical_assertions"],child_three["complete_context"]),(334,4,2,335))
        probe.assertEqual(child_three["fresh_modules"],prior["completed_modules"])
        probe.assertEqual(child_three["completed_modules"],d3["completed_modules"])
        probe.assertEqual((child_three["original_actions_reused"],
                           child_three["original_mathematical_assertions"]),(12,15))
        probe.assertEqual((child_i["accepted_inputs"],child_i["fresh_actions"],
            child_i["fresh_mathematical_assertions"],child_i["fresh_definition_signatures"],
            child_i["complete_context"]),(335,124,98,3,366))
        probe.assertEqual(child_i["fresh_modules"],old_policy["target_order"])
        probe.assertEqual(child_i["completed_modules"],prior["completed_modules"])
        probe.assertEqual((child_i["original_actions_reused"],child_i["original_mathematical_assertions"]),(4,2))
        probe.assertEqual(child_i["current_api_snapshot_count"],15)
        probe.assertEqual(child_i["current_original_three_restoration_sha256"],
                          _sha(resumer.writer_bytes(child_three)))
        probe.assertEqual(outer["completed_modules"],resumer.COMPLETED)
        probe.assertEqual(outer["fresh_modules"],resumer.FRESH)
        probe.assertEqual(policy["target_order"],resumer.COMPLETED+resumer.FRESH)
        probe.assertEqual((len(outer["completed_modules"]),len(outer["fresh_modules"])),(3,28))
        probe.assertEqual((outer["original_actions_reused"],outer["original_mathematical_modules"],
                           outer["original_mathematical_assertions"]),(12,3,6))
        probe.assertEqual((outer["original_definition_signatures"],outer["definition_theorem_credit"]),(0,0))
        probe.assertEqual((outer["accepted_inputs"],outer["ready_context_after_install"],
            outer["fresh_actions"],outer["fresh_mathematical_modules"],
            outer["fresh_mathematical_assertions"],outer["fresh_definition_modules"],
            outer["fresh_definition_signatures"],outer["complete_context"]),(335,338,112,27,92,1,3,366))
        probe.assertEqual((outer["current_api_snapshot_count"],
                           outer["current_restoration_envelope_count"]),(18,3))
        probe.assertEqual((outer["prior_original_input_actions_reused"],
                           outer["all_original_actions_reused"]),(48,60))
        probe.assertEqual(outer["original_global_status"],"FAILED_INCOMPLETE")
        probe.assertEqual(outer["historical_J_policy_sha256"],resumer.HISTORICAL_J_POLICY_SHA)
        probe.assertTrue(resumer.same(outer["origins"],descriptor["original_contract_origins"]))
        probe.assertTrue(resumer.same(outer["historical_current_restoration_records"],
                                      descriptor["current_restoration_records"]))
        expected_i = {"kind":"UNCHANGED_LEGACY_RESTORE_PROTOCOL",
            "current_execution_plan_owner":"restore_j_three",
            "planned_fresh_modules":resumer.COMPLETED+resumer.FRESH,"planned_fresh_actions":124,
            "planned_fresh_mathematical_assertions":98,"planned_fresh_definition_signatures":3,
            "accepted_inputs":335,"complete_context":366}
        expected_three = {"kind":"UNCHANGED_LEGACY_RESTORE_PROTOCOL",
            "current_execution_plan_owner":"restore_j_three","planned_fresh_modules":prior["completed_modules"],
            "planned_fresh_actions":4,"planned_fresh_mathematical_assertions":2,
            "accepted_inputs":334,"complete_context":335}
        probe.assertTrue(resumer.same(outer["child_original_i_context"],expected_i))
        probe.assertTrue(resumer.same(outer["child_original_three_context"],expected_three))
        for key in ("original_actions_repeated","prior_original_input_actions_repeated",
                    "nested_archive_acquisitions","Lean_invocations","ledger_writes"):
            probe.assertEqual(outer[key],0)
        probe.assertIs(outer["new_acceptance_claimed"],False)
        probe.assertIs(outer["historical_child_plans_retained"],True)
        probe.assertEqual(outer["current_original_i_restoration_sha256"],_sha(resumer.writer_bytes(child_i)))
        probe.assertEqual(outer["current_original_three_restoration_sha256"],_sha(resumer.writer_bytes(child_three)))

    def joined338():
        for name in resumer.COMPLETED:
            invoke("contract",roots,name)
        invoke("context",roots)
        added,locations = invoke("bindings",roots)
        probe.assertEqual(set(added),set(resumer.COMPLETED))
        probe.assertEqual(set(locations),set(resumer.COMPLETED))
        probe.assertEqual(set(original335),{n for group in policy["input_modules"].values() for n in group})
        probe.assertFalse(set(original335)&set(added))
        probe.assertFalse(set(original335)&set(policy["target_order"]))
        combined = dict(original335,**added)
        probe.assertEqual(len(combined),338)
        counts = {}
        for binding in combined.values():
            probe.assertIs(binding["new_compilation"],False)
            probe.assertIs(binding["new_replay"],False)
            key = binding["acceptance_source"]
            counts[key] = counts.get(key,0)+1
        probe.assertEqual(counts,descriptor["accepted338"]["provenance_counts"])
        base_counts = {}
        for binding in original335.values():
            key = binding["acceptance_source"]
            base_counts[key] = base_counts.get(key,0)+1
        probe.assertEqual(base_counts,policy["expected_provenance_counts"])
        probe.assertEqual(base_counts,descriptor["accepted335"]["provenance_counts"])
        return combined

    def current_writer_check():
        child_i,child_three = resumer.child_restoration_fields(descriptor)
        outer = resumer.restoration_fields(policy,descriptor)
        assert_current(child_i,child_three,outer)

    def envelope_check(spec=None):
        # Only this isolated writer-byte unit substitutes materialization calls.
        # All actual pure contracts, original context and API validators run before these substitutions.
        joined338()
        invoke("api",roots)
        result = base_result(roots)
        child_i,child_three = resumer.child_restoration_fields(descriptor)
        outer = resumer.restoration_fields(policy,descriptor)
        assert_current(child_i,child_three,outer)
        values = {"child_i":child_i,"child_three":child_three,"outer":outer}
        names = {"child_i":previous.CACHE,"child_three":three.CACHE,"outer":resumer.CACHE}
        with tempfile.TemporaryDirectory(prefix="p196-original-j-three-envelope-") as folder:
            out = Path(folder)
            for role,value in values.items():
                (out/names[role]).mkdir()
                common.atomic(out/names[role]/"restoration.json",value)
            with patch.object(resumer,"validate_all",return_value=(result,texts,records)), \
                 patch.object(resumer,"historical_helpers",return_value=history), \
                 patch.object(previous,"validate_restored",return_value=result):
                # This successful call is outside every expected-rejection context.
                probe.assertIs(resumer.validate_restored(root,out,common,policy,descriptor,utility),result)
                if spec is None:
                    return
                role = spec["envelope"]
                path = out/names[role]/"restoration.json"
                value = copy.deepcopy(values[role])
                if spec["mutation"] == "compact_json_same_parsed_fields":
                    original_bytes = path.read_bytes()
                    compact = json.dumps(value,sort_keys=True,separators=(",",":")).encode()
                    probe.assertNotEqual(compact,original_bytes)
                    probe.assertTrue(resumer.same(json.loads(compact),json.loads(original_bytes)))
                    path.write_bytes(compact)
                else:
                    before = _get(value,spec["path"])
                    after = _changed(before)
                    probe.assertEqual(_type(before),_type(after))
                    probe.assertFalse(_typed_equal(before,after))
                    _put(value,spec["path"],after)
                    common.atomic(path,value)
                with probe.assertRaises(ValueError):
                    resumer.validate_restored(root,out,common,policy,descriptor,utility)

    def assert_catalog_before_values():
        for spec in catalog["original_mutations"]:
            before = _get(roots[spec["container"]],spec["path"])
            probe.assertTrue(_typed_equal(before,spec["before"]),spec["id"])
            probe.assertEqual(_type(before),spec["before_type"])
            probe.assertEqual(_type(spec["after"]),spec["after_type"])
            probe.assertEqual(spec["before_type"],spec["after_type"])
            probe.assertFalse(_typed_equal(before,spec["after"]),spec["id"])

    positives = [("original51_texts",lambda:resumer.validate_texts(texts,descriptor))]
    for name in resumer.COMPLETED:
        positives.append(("original_contract_"+name.rsplit(".",1)[1],
                          lambda current_name=name:invoke("contract",roots,current_name)))
    positives.extend([
        ("whole_historical335_original_context",lambda:invoke("context",roots)),
        ("original_fifteen_current_API_records",lambda:invoke("api",roots)),
        ("original_three_bindings_and_routes",lambda:invoke("bindings",roots)),
        ("complete338_reuse_accounting",joined338),
        ("current_outer_and_both_historical_child_plans",current_writer_check),
        ("actual_current_three_writer_envelopes",envelope_check),
        ("all_typed_original_before_values",assert_catalog_before_values),
    ])
    suite = unittest.TestSuite(_case("positive_"+label,operation) for label,operation in positives)

    def original_negative(spec):
        def operation():
            invoke(spec["phase"],roots,spec.get("module"))
            before = _get(roots[spec["container"]],spec["path"])
            probe.assertTrue(_typed_equal(before,spec["before"]),spec["id"])
            probe.assertEqual(_type(before),spec["before_type"])
            probe.assertEqual(_type(spec["after"]),spec["after_type"])
            probe.assertFalse(_typed_equal(before,spec["after"]))
            altered = dict(roots)
            altered[spec["container"]] = copy.deepcopy(roots[spec["container"]])
            _put(altered[spec["container"]],spec["path"],copy.deepcopy(spec["after"]))
            with probe.assertRaises(ValueError):
                invoke(spec["phase"],altered,spec.get("module"))
        return _case(spec["id"],operation)

    def text_negative(spec):
        def operation():
            resumer.validate_texts(texts,descriptor)
            before = texts[spec["path"]]
            probe.assertEqual(len(before),spec["before"]["bytes"])
            probe.assertEqual(_sha(before),spec["before"]["sha256"])
            altered = dict(texts)
            altered[spec["path"]] = before+b"\n"
            probe.assertNotEqual(altered[spec["path"]],before)
            with probe.assertRaises(ValueError):
                resumer.validate_texts(altered,descriptor)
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
    counts.update({"scope":"original_J3_pure_contracts_and_current_envelopes",
        "includes_historical_F_cases":0,"includes_original_I_cases":0,"includes_original_three_cases":0,
        "includes_current_admission_or_acquisition_or_order_tests":0,
        "materialization_stub_used_only_for_current_envelope_tests":True})
    return suite,counts

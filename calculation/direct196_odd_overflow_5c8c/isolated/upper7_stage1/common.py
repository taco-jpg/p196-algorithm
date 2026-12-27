#!/usr/bin/env python3
"""Exact controls for seven upper modules using 331 original accepted inputs."""
import contextlib, hashlib, importlib.util, json, os, re, shutil, subprocess, sys
from pathlib import Path
sys.dont_write_bytecode = True
CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/upper7_stage1"
OLD_CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/post17"
OLD_POLICY = OLD_CONTROL + "/policy.json"
OLD_POLICY_SHA = "9bf38d3cc4716f396a186012be8bc1677309253b4d067b983ed3fdcfa19a7f6c"
OLD_PREPARE = OLD_CONTROL + "/prepare.py"
OLD_PREPARE_SHA = "a19f464784eef476a7bcf11e2d638328b4beec75015122d6b0469b6894a3e41e"
OLD_RESUME = OLD_CONTROL + "/resume_thirty_three.py"
OLD_RESUME_SHA = "4ce1243b2209c7581daf4134d4821419462436e13ad645700e96a0cbe638fb58"
READER = "calculation/x07_adaptive_collision/restore_accepted_objects.py"
READER_SHA = "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"
PACKAGES = "calculation/direct196_odd_overflow_5c8c/isolated/ten_layer/accepted_packages.py"
PACKAGES_SHA = "600af0399636791a3e92071b005ae7445a9becd0106ae7e1becd76dc660f1bf6"
LIMITS = {"threads":1,"cpu_affinity_count":1,"address_space_bytes":8589934592,
          "proof_action_cpu_seconds":1200,"proof_action_wall_seconds":1200,
          "workflow_timeout_minutes":40}

EXPECTED_ORDER = json.loads(r'''["P196.Direct196Overflow.AZeroSixRowMinimalClosure","P196.Direct196Overflow.AZeroSixRowPhysicalColumns","P196.Direct196Overflow.AZeroSixRowPhysicalPrefix","P196.Direct196Overflow.AZeroOlderTGrowthObstruction","P196.Direct196Overflow.AZeroOlderTPrefixStates","P196.Direct196Overflow.AZeroOlderTEightPrefixWords","P196.Direct196Overflow.AZeroOlderTSevenPredecessors"]''')
EXPECTED_TARGETS = json.loads(r'''{"P196.Direct196Overflow.AZeroSixRowMinimalClosure":{"source":"sources/P196/Direct196Overflow/AZeroSixRowMinimalClosure.lean","object":"lib/P196/Direct196Overflow/AZeroSixRowMinimalClosure.olean","source_file":"calculation/direct196_odd_overflow_5c8c/isolated/upper7_stage1/sources/AZeroSixRowMinimalClosure.lean.txt","source_sha256":"174a4285c06aaf13901b0e89e38fb9b351b261cd0a45110d8680db6d7fb7a16a","audit_file":"calculation/direct196_odd_overflow_5c8c/isolated/upper7_stage1/audits/AZeroSixRowMinimalClosure.lean.txt","audit_sha256":"57f34f226430ee39181134df42b3e2ed9fc9da700448d2492590be9e71d27950","imports":["P196.Direct196Overflow.AZeroProductChoiceCompleteness"],"endpoints":["Direct196Overflow.AZeroSixRowMinimalClosure.finite_prefix_included","Direct196Overflow.AZeroSixRowMinimalClosure.finite_neutral_closed","Direct196Overflow.AZeroSixRowMinimalClosure.finite_tails_rejected","Direct196Overflow.AZeroSixRowMinimalClosure.neutral_reach_closed","Direct196Overflow.AZeroSixRowMinimalClosure.neutral_reach_rejects_six_tails"],"verification_role":"new_mathematical_target","new_endpoints":["Direct196Overflow.AZeroSixRowMinimalClosure.finite_prefix_included","Direct196Overflow.AZeroSixRowMinimalClosure.finite_neutral_closed","Direct196Overflow.AZeroSixRowMinimalClosure.finite_tails_rejected","Direct196Overflow.AZeroSixRowMinimalClosure.neutral_reach_closed","Direct196Overflow.AZeroSixRowMinimalClosure.neutral_reach_rejects_six_tails"],"retained_endpoints":[],"definition_endpoints":[]},"P196.Direct196Overflow.AZeroSixRowPhysicalColumns":{"source":"sources/P196/Direct196Overflow/AZeroSixRowPhysicalColumns.lean","object":"lib/P196/Direct196Overflow/AZeroSixRowPhysicalColumns.olean","source_file":"calculation/direct196_odd_overflow_5c8c/isolated/upper7_stage1/sources/AZeroSixRowPhysicalColumns.lean.txt","source_sha256":"68bd324f9c3d86f5faba107d4519e21e3e9efca02ebd7f6d08d9c554990b542a","audit_file":"calculation/direct196_odd_overflow_5c8c/isolated/upper7_stage1/audits/AZeroSixRowPhysicalColumns.lean.txt","audit_sha256":"335f70787190eccc307b96ed3bb1353d264424db4b984f104bb1adf0d9904d98","imports":["P196.Direct196Overflow.AZeroSixRowMinimalClosure","P196.Direct196Overflow.AZeroFullColumns"],"endpoints":["Direct196Overflow.AZeroSixRowPhysicalColumns.physical_six_row_column","Direct196Overflow.AZeroSixRowPhysicalColumns.physical_six_row_choice","Direct196Overflow.AZeroSixRowPhysicalColumns.physical_six_row_initial"],"verification_role":"new_mathematical_target","new_endpoints":["Direct196Overflow.AZeroSixRowPhysicalColumns.physical_six_row_column","Direct196Overflow.AZeroSixRowPhysicalColumns.physical_six_row_choice","Direct196Overflow.AZeroSixRowPhysicalColumns.physical_six_row_initial"],"retained_endpoints":[],"definition_endpoints":[]},"P196.Direct196Overflow.AZeroSixRowPhysicalPrefix":{"source":"sources/P196/Direct196Overflow/AZeroSixRowPhysicalPrefix.lean","object":"lib/P196/Direct196Overflow/AZeroSixRowPhysicalPrefix.olean","source_file":"calculation/direct196_odd_overflow_5c8c/isolated/upper7_stage1/sources/AZeroSixRowPhysicalPrefix.lean.txt","source_sha256":"92ab92f1c15d7a37e81021588dda7448a11966176cebf788f9deb065c562a5fb","audit_file":"calculation/direct196_odd_overflow_5c8c/isolated/upper7_stage1/audits/AZeroSixRowPhysicalPrefix.lean.txt","audit_sha256":"31b9da42673664111222637c65851ca803ae897b4140ba09136b5cf67f0d058d","imports":["P196.Direct196Overflow.AZeroSixRowPhysicalColumns"],"endpoints":["Direct196Overflow.AZeroSixRowPhysicalPrefix.physical_six_row_prefix_gates","Direct196Overflow.AZeroSixRowPhysicalPrefix.physical_six_row_prefix","Direct196Overflow.AZeroSixRowPhysicalPrefix.physical_six_row_neutral_run"],"verification_role":"new_mathematical_target","new_endpoints":["Direct196Overflow.AZeroSixRowPhysicalPrefix.physical_six_row_prefix_gates","Direct196Overflow.AZeroSixRowPhysicalPrefix.physical_six_row_prefix","Direct196Overflow.AZeroSixRowPhysicalPrefix.physical_six_row_neutral_run"],"retained_endpoints":[],"definition_endpoints":[]},"P196.Direct196Overflow.AZeroOlderTGrowthObstruction":{"source":"sources/P196/Direct196Overflow/AZeroOlderTGrowthObstruction.lean","object":"lib/P196/Direct196Overflow/AZeroOlderTGrowthObstruction.olean","source_file":"calculation/direct196_odd_overflow_5c8c/isolated/upper7_stage1/sources/AZeroOlderTGrowthObstruction.lean.txt","source_sha256":"67b396405fceebfdc3621db1b7a4873c9686f88f1d31399ba40f43e1226490c3","audit_file":"calculation/direct196_odd_overflow_5c8c/isolated/upper7_stage1/audits/AZeroOlderTGrowthObstruction.lean.txt","audit_sha256":"757265d8deeea42ac6e3f2cbbbb267b53cd4e88a9aed12ec69d1c5401a8e2330","imports":["P196.Direct196Overflow.AZeroSixRowPhysicalPrefix"],"endpoints":["Direct196Overflow.AZeroOlderTGrowthObstruction.growing_T_five_prefix_empty","Direct196Overflow.AZeroOlderTGrowthObstruction.physical_eight_column","Direct196Overflow.AZeroOlderTGrowthObstruction.physical_five_columns_force_T_nongrowing"],"verification_role":"new_mathematical_target","new_endpoints":["Direct196Overflow.AZeroOlderTGrowthObstruction.growing_T_five_prefix_empty","Direct196Overflow.AZeroOlderTGrowthObstruction.physical_eight_column","Direct196Overflow.AZeroOlderTGrowthObstruction.physical_five_columns_force_T_nongrowing"],"retained_endpoints":[],"definition_endpoints":[]},"P196.Direct196Overflow.AZeroOlderTPrefixStates":{"source":"sources/P196/Direct196Overflow/AZeroOlderTPrefixStates.lean","object":"lib/P196/Direct196Overflow/AZeroOlderTPrefixStates.olean","source_file":"calculation/direct196_odd_overflow_5c8c/isolated/upper7_stage1/sources/AZeroOlderTPrefixStates.lean.txt","source_sha256":"5a1bc2940f0e4999d54b097a148b956536fcaa414b9d0ee06df9e224b1fa76c5","audit_file":"calculation/direct196_odd_overflow_5c8c/isolated/upper7_stage1/audits/AZeroOlderTPrefixStates.lean.txt","audit_sha256":"1e3f48f642a251f17a5113bfa7db0f5fedfd5c37f17bedbb76fd9bd1bde02319","imports":["P196.Direct196Overflow.AZeroOlderSPrefixStates"],"endpoints":["Direct196Overflow.AZeroOlderTPrefixStates.actual_traceChoices_member","Direct196Overflow.AZeroOlderTPrefixStates.prefix_four_nine_fifteen_complete_predecessor","Direct196Overflow.AZeroOlderTPrefixStates.prefix_four_fourteen_fifteen_complete_predecessor","Direct196Overflow.AZeroOlderTPrefixStates.prefix_four_either_fifteen_complete_predecessor"],"verification_role":"new_mathematical_target","new_endpoints":["Direct196Overflow.AZeroOlderTPrefixStates.actual_traceChoices_member","Direct196Overflow.AZeroOlderTPrefixStates.prefix_four_nine_fifteen_complete_predecessor","Direct196Overflow.AZeroOlderTPrefixStates.prefix_four_fourteen_fifteen_complete_predecessor","Direct196Overflow.AZeroOlderTPrefixStates.prefix_four_either_fifteen_complete_predecessor"],"retained_endpoints":[],"definition_endpoints":[]},"P196.Direct196Overflow.AZeroOlderTEightPrefixWords":{"source":"sources/P196/Direct196Overflow/AZeroOlderTEightPrefixWords.lean","object":"lib/P196/Direct196Overflow/AZeroOlderTEightPrefixWords.olean","source_file":"calculation/direct196_odd_overflow_5c8c/isolated/upper7_stage1/sources/AZeroOlderTEightPrefixWords.lean.txt","source_sha256":"d9fc704d98517e5b505ce010a5346a8fe347533b49384fc906b549092e672002","audit_file":"calculation/direct196_odd_overflow_5c8c/isolated/upper7_stage1/audits/AZeroOlderTEightPrefixWords.lean.txt","audit_sha256":"079e8e6a2edbfd6dd8aecca7834391bdb1f19a74b70d185cc5cd3a26ffd75a64","imports":["P196.Direct196Overflow.AZeroOlderTGrowthObstruction","P196.Direct196Overflow.AZeroOlderTPrefixStates"],"endpoints":["Direct196Overflow.AZeroOlderTEightPrefixWords.eight_input_word_value","Direct196Overflow.AZeroOlderTEightPrefixWords.literal_product_trace_member","Direct196Overflow.AZeroOlderTEightPrefixWords.physical_T_prefix_seed_member"],"verification_role":"new_mathematical_target","new_endpoints":["Direct196Overflow.AZeroOlderTEightPrefixWords.eight_input_word_value","Direct196Overflow.AZeroOlderTEightPrefixWords.literal_product_trace_member","Direct196Overflow.AZeroOlderTEightPrefixWords.physical_T_prefix_seed_member"],"retained_endpoints":[],"definition_endpoints":[]},"P196.Direct196Overflow.AZeroOlderTSevenPredecessors":{"source":"sources/P196/Direct196Overflow/AZeroOlderTSevenPredecessors.lean","object":"lib/P196/Direct196Overflow/AZeroOlderTSevenPredecessors.olean","source_file":"calculation/direct196_odd_overflow_5c8c/isolated/upper7_stage1/sources/AZeroOlderTSevenPredecessors.lean.txt","source_sha256":"4413e1911d2bc55190bb71b676024a68e06c8441299a525195c4e29e19dbf36a","audit_file":"calculation/direct196_odd_overflow_5c8c/isolated/upper7_stage1/audits/AZeroOlderTSevenPredecessors.lean.txt","audit_sha256":"df5969ce270e58ed60885f120d962c532bc4e56de2c2c7c865370e29bfb3be4a","imports":["P196.Direct196Overflow.AZeroOlderTEightPrefixWords"],"endpoints":["Direct196Overflow.AZeroOlderTSevenPredecessors.seventh_predecessor_generation_empty","Direct196Overflow.AZeroOlderTSevenPredecessors.actual_prior_word_member","Direct196Overflow.AZeroOlderTSevenPredecessors.actual_backward_step_member"],"verification_role":"new_mathematical_target","new_endpoints":["Direct196Overflow.AZeroOlderTSevenPredecessors.seventh_predecessor_generation_empty","Direct196Overflow.AZeroOlderTSevenPredecessors.actual_prior_word_member","Direct196Overflow.AZeroOlderTSevenPredecessors.actual_backward_step_member"],"retained_endpoints":[],"definition_endpoints":[]}}''')
FIXED_SCOPE = json.loads(r'''{"accepted_inputs":331,"original323_inputs":323,"original_finite8_inputs":8,"target_modules":7,"closure_modules":338,"new_mathematical_modules":7,"new_mathematical_endpoints":24,"new_definition_support_modules":0,"definition_api_checks":0,"context_revalidation_modules":0,"context_revalidation_endpoints":0,"expected_full_type_audits":7,"expected_nonempty_full_type_audits":7,"zero_endpoint_support_import_audits":0}''')
RETAINED_STAGE1 = json.loads(r'''{"policy_file":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/policy.json","policy_sha256":"9ab3a7775d189493812e8994b8092e320a81e434d5867dc3d091df62bbdd4335","native_workflow_file":".github/workflows/research-direct196-a-post36-stage1-isolated.yml","native_workflow_sha256":"cf946196a5edcd5aecb716d6d90f99dcfa990c62dcee2167e7cfdb97c841d181","target_modules":38,"full_theorem_assertions":92,"completed_original_contracts":23,"completed_original_full_assertions":56,"completed_original_actions":92,"custody_commit":"ee16bcbeb76e483a11079d2bbb22ecc31d131084","custody_manifest_sha256":"06bd847680cc801be825e3b00b7d06c9706e58880618065df3d3ae2b03ff8892","custody_review":{"commit":"51a46eb1dc8d891be0c061f7cec00e9a09921790","tree":"cc07309e4d5e4e3c620bdd95eddc75e721cf1fb8","path":"calculation/direct196_odd_overflow_5c8c/verification/post36_stage1_gate22_completed_original/repo_survey.original_custody_review.json","bytes":345187,"sha256":"82d2e75a7d3cb074f1154962c14f290e34d372d6c0e65ad14c8c280ae2f43c13","git_blob":"f6a8a08d005a0e48b9d75d90a6c123665e0056fc","checks":613},"native_status":"FAILED_INCOMPLETE","objects_restored_for_finite_gate":0,"original_actions_repeated":0,"output_workflow_file":".github/workflows/research-direct196-a-post36-stage1-outputs.yml","output_workflow_sha256":"c21d6c9ccb4e811ac0d752d2914e445d7efcb03ef5101db3a789badb20d2de4a"}''')

REUSE_EIGHT = json.loads(r'''{"schema":"p196.upper7.reuse-original-eight.v1","descriptor_file":"calculation/direct196_odd_overflow_5c8c/isolated/upper7_stage1/original_eight.json","descriptor_sha256":"644a10ba7b239a1fbd24c2e20c17011e301f62b4aad454c4a1c5bdda8a8f5973","transport_source_commit":"252b1b30e01c74f101be599790e3ea878589a51e","transport_run_id":52025439464,"transport_job_id":160859230102,"artifact_id":17941059328,"artifact_name":"finite8-completed-eight-original-outputs-52025439464","artifact_bytes":758911,"artifact_sha256":"b103599c466e1df09c3695cd408298051c6f2d5bbaf92fcb0f86aaf01e286555","original_source_commit":"782af1fa279ba440c4602e16261689fde9067378","original_run_id":52022688019,"original_job_id":160850461140,"completed_modules":["P196.Direct196Overflow.AZeroFoldedPredecessorExperiment","P196.Direct196Overflow.AZeroMinimalWidthExperiment","P196.Direct196Overflow.AZeroMinimalPrefixCarryProduct","P196.Direct196Overflow.AZeroTenRowCentreCounterpath","P196.Direct196Overflow.AZeroProductChoiceCompleteness","P196.Direct196Overflow.AZeroOlderRPrefixObstruction","P196.Direct196Overflow.AZeroOlderCentreCounterpath","P196.Direct196Overflow.AZeroOlderSPrefixStates"],"original_actions":32,"original_mathematical_assertions":19,"original_definition_signatures":2,"original_definition_theorem_credit":0,"accepted_original_context":331,"fresh_modules":["P196.Direct196Overflow.AZeroSixRowMinimalClosure","P196.Direct196Overflow.AZeroSixRowPhysicalColumns","P196.Direct196Overflow.AZeroSixRowPhysicalPrefix","P196.Direct196Overflow.AZeroOlderTGrowthObstruction","P196.Direct196Overflow.AZeroOlderTPrefixStates","P196.Direct196Overflow.AZeroOlderTEightPrefixWords","P196.Direct196Overflow.AZeroOlderTSevenPredecessors"],"fresh_actions":28,"fresh_mathematical_assertions":24}''')
RETAINED_FINITE8 = json.loads(r'''{"policy_file":"calculation/direct196_odd_overflow_5c8c/isolated/finite8_stage1/policy.json","policy_sha256":"9b093db5abb5d1eae18334fbaa974edd67e37d652c7fd0b7392b9725e85de47a","native_workflow_file":".github/workflows/research-direct196-finite8-native.yml","native_workflow_sha256":"2352257511e154e7ab3e0da3bc193b6a67a4aae8a7eda8cc86be12ac10ca1502","successful_native_workflow_sha256":"37b3119e0bd26e2ad46d193ef6d9efd9b6db2baf56140ce2a351898030776d41","source_commit":"782af1fa279ba440c4602e16261689fde9067378","run_id":52022688019,"job_id":160850461140,"evidence_commit":"2bb45faad0f60f4f7d11c9efd9cdd7e128827189","custody_commit":"04a0e6887c33fe16930f831e8a1ba1b509523c89","custody_manifest_sha256":"0cf4c9e46482ea8d7f74318729f3e3892392d41dfb9e1ba898d4bcc8390f9617","completed_original_contracts":8,"completed_original_mathematical_modules":7,"completed_original_full_assertions":19,"completed_original_definition_signatures":2,"definition_theorem_credit":0,"completed_original_actions":32,"native_status":"ISOLATED_ACCEPTANCE","historical_prerequisite_commands":25,"historical_prerequisite_tests":4716,"historical_prerequisites_repeated":false,"original_actions_repeated":0}''')

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1048576), b""):
            h.update(block)
    return h.hexdigest()

def jread(path):
    return json.loads(path.read_bytes())

def atomic(path, value):
    temp = path.with_name(path.name + ".tmp")
    need(not temp.exists() and not temp.is_symlink(), "fresh temporary receipt")
    temp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    temp.replace(path)

def pinned(root, path, wanted):
    p = root / path
    need(p.is_file() and not p.is_symlink() and digest(p) == wanted,
         "exact pinned file: " + path)
    return p

def load(root, path, wanted, label):
    p = pinned(root, path, wanted)
    spec = importlib.util.spec_from_file_location(label, p)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def copy_exact(source, dest, wanted):
    need(source.is_file() and not source.is_symlink() and digest(source) == wanted,
         "authenticated original or selected source bytes")
    need(not dest.exists() and not dest.is_symlink(), "exclusive input copy")
    dest.parent.mkdir(parents=True, exist_ok=True)
    with source.open("rb") as incoming, dest.open("xb") as outgoing:
        shutil.copyfileobj(incoming, outgoing, length=1048576)
    need(digest(dest) == wanted, "copied bytes unchanged")
    dest.chmod(0o444)

def old_policy(root):
    return jread(pinned(root, OLD_POLICY, OLD_POLICY_SHA))

@contextlib.contextmanager
def original_policy_environment():
    current = os.environ["PINS_SHA256"]
    os.environ["PINS_SHA256"] = OLD_POLICY_SHA
    try:
        yield
    finally:
        os.environ["PINS_SHA256"] = current

def original_inputs(root, out, policy):
    old = old_policy(root)
    need(policy["legacy_policy"] == {"path":OLD_POLICY, "sha256":OLD_POLICY_SHA},
         "exact unchanged original policy binding")
    prior = load(root, OLD_PREPARE, OLD_PREPARE_SHA, "unchanged_post17_input_validator")
    with original_policy_environment():
        accepted, counts = prior.validate_prepared_inputs(root, out / "original_post17", old)
    need(len(accepted) == 314 and all(not b["new_compilation"] and not b["new_replay"]
                                    for b in accepted.values()), "314 original input records")
    return old, accepted, counts

def exact_json(left,right):
    return json.dumps(left,sort_keys=True,separators=(",",":")) == json.dumps(right,sort_keys=True,separators=(",",":"))

def scope(policy):
    order, targets = policy["target_order"], policy["targets"]
    need(order == EXPECTED_ORDER and targets == EXPECTED_TARGETS,
         "exact seven selected source, audit, import and declaration bindings")
    need(policy["new_mathematical_modules"] == order and
         policy["new_definition_support_modules"] == [] and
         policy["cumulative_successor_modules"] == [] and
         policy["context_revalidation_modules"] == [], "seven mathematical targets only")
    endpoints = [e for n in order for e in targets[n]["endpoints"]]
    mathematical = [e for n in order for e in targets[n]["new_endpoints"]]
    need(len(order) == 7 and len(endpoints) == len(set(endpoints)) == 24 and
         endpoints == mathematical and all(not targets[n]["definition_endpoints"] and
         not targets[n]["retained_endpoints"] for n in order),
         "twenty-four new theorem assertions and no definition credit")
    groups = policy["input_modules"]
    need(set(groups) == {"original314","completed36","fullhigh","finite8"} and
         [len(groups[k]) for k in ("original314","completed36","fullhigh","finite8")] == [311,11,1,8] and
         groups["finite8"] == REUSE_EIGHT["completed_modules"], "exact original331 selection")
    inputs = [n for g in groups.values() for n in g]
    need(len(inputs) == len(set(inputs)) == 331 and not set(inputs).intersection(order),
         "disjoint 331 accepted inputs and seven fresh targets")
    need(exact_json(policy["scope"],FIXED_SCOPE) and
         exact_json(policy["retained_stage1"],RETAINED_STAGE1) and
         exact_json(policy["retained_finite8"],RETAINED_FINITE8),
         "new upper scope and separately preserved prior gates")
    need(exact_json(policy["limits"],LIMITS), "unchanged action and workflow limits")
    need(exact_json(policy["reuse_eight"],REUSE_EIGHT), "exact original-eight input authority")

def retained_controls(root,policy):
    frozen = RETAINED_STAGE1
    prior = jread(pinned(root,frozen["policy_file"],frozen["policy_sha256"]))
    base_groups = {k:policy["input_modules"][k] for k in ("original314","completed36","fullhigh")}
    base_counts = dict(policy["expected_provenance_counts"])
    need(base_counts.pop("original_finite8_isolated_contract",None) == 8,
         "eight accepted finite contracts in provenance")
    need(base_groups == prior["input_modules"] and
         base_counts == prior["expected_provenance_counts"] and
         all(policy["program_sha256"].get(p) == h for p,h in prior["program_sha256"].items()),
         "all original Stage1 program and accepted-input selections unchanged")
    expected = {frozen["policy_file"]:frozen["policy_sha256"],
                frozen["native_workflow_file"]:frozen["native_workflow_sha256"],
                frozen["output_workflow_file"]:frozen["output_workflow_sha256"]}
    for binding in prior["targets"].values():
        expected[binding["source_file"]] = binding["source_sha256"]
        expected[binding["audit_file"]] = binding["audit_sha256"]
    finite = RETAINED_FINITE8
    old = jread(pinned(root,finite["policy_file"],finite["policy_sha256"]))
    need(old["target_order"] == REUSE_EIGHT["completed_modules"] and
         old["input_modules"] == base_groups and
         old["expected_provenance_counts"] == base_counts and
         all(policy["program_sha256"].get(p) == h for p,h in old["program_sha256"].items()),
         "complete finite8 source/program and original323 selections unchanged")
    expected[finite["policy_file"]] = finite["policy_sha256"]
    expected[finite["native_workflow_file"]] = finite["native_workflow_sha256"]
    for binding in old["targets"].values():
        expected[binding["source_file"]] = binding["source_sha256"]
        expected[binding["audit_file"]] = binding["audit_sha256"]
    need(policy["preserved_file_sha256"] == expected,
         "complete unchanged Stage1 and finite8 source, audit, policy and inactive workflows")
    for path,wanted in expected.items():
        pinned(root,path,wanted)
    return prior

def verify(root, out, policy_path, policy):
    scope(policy)
    need(out.is_relative_to(Path(os.environ["RUNNER_TEMP"]).resolve()) and
         not out.is_relative_to(root) and not out.is_symlink(), "isolated stage root")
    need(os.environ["GITHUB_REPOSITORY"] == policy["repository"] ==
         "taco-jpg/p196-algorithm" and
         os.environ["GITHUB_REF_NAME"] == policy["branch"] ==
         "ci/direct196-upper7-04a0e688-5c8c105226cc" and
         os.environ["GITHUB_RUN_ATTEMPT"] == "1", "exact reserved temporary native workflow")
    need(digest(policy_path) == os.environ["PINS_SHA256"], "frozen current policy")
    need(subprocess.check_output(["git","rev-parse","HEAD"], text=True).strip() ==
         os.environ["GITHUB_SHA"], "actual current checkout")
    old = old_policy(root)
    need(policy["runtime"] == old["runtime"] and policy["limits"] == old["limits"] and
         policy["utility_path"] == old["utility_path"] and
         policy["utility_sha256"] == old["utility_sha256"] and
         policy["legacy_history_zip_sha256"] == old["original"]["zip_sha256"],
         "original runtime and action utility")
    need(all(policy["program_sha256"].get(p) == h for p,h in old["program_sha256"].items()) and
         policy["protected_sha256"] == old["original"]["protected_sha256"],
         "all 84 original program pins and protected inputs unchanged")
    retained_controls(root,policy)
    for p,h in dict(policy["program_sha256"], **policy["protected_sha256"]).items():
        pinned(root,p,h)
    for b in policy["targets"].values():
        pinned(root,b["source_file"],b["source_sha256"])
        pinned(root,b["audit_file"],b["audit_sha256"])
    need(not (root/"lean/lakefile.lean").exists() and
         not (root/"lean/.lake/kernel-replay-ok.json").exists() and
         not (root/"lean/.lake/build/lib/lean/P196").exists(),
         "no canonical build or replay state")
    return old

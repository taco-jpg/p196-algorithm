#!/usr/bin/env python3
"""Exact controls for eight finite modules using the original accepted323 context."""
import contextlib, hashlib, importlib.util, json, os, re, shutil, subprocess, sys
from pathlib import Path
sys.dont_write_bytecode = True
CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/finite8_stage1"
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

EXPECTED_ORDER = json.loads(r'''["P196.Direct196Overflow.AZeroFoldedPredecessorExperiment","P196.Direct196Overflow.AZeroMinimalWidthExperiment","P196.Direct196Overflow.AZeroMinimalPrefixCarryProduct","P196.Direct196Overflow.AZeroTenRowCentreCounterpath","P196.Direct196Overflow.AZeroProductChoiceCompleteness","P196.Direct196Overflow.AZeroOlderRPrefixObstruction","P196.Direct196Overflow.AZeroOlderCentreCounterpath","P196.Direct196Overflow.AZeroOlderSPrefixStates"]''')
EXPECTED_TARGETS = json.loads(r'''{"P196.Direct196Overflow.AZeroFoldedPredecessorExperiment":{"source":"sources/P196/Direct196Overflow/AZeroFoldedPredecessorExperiment.lean","object":"lib/P196/Direct196Overflow/AZeroFoldedPredecessorExperiment.olean","source_file":"calculation/direct196_odd_overflow_5c8c/isolated/finite8_stage1/sources/AZeroFoldedPredecessorExperiment.lean.txt","source_sha256":"44327a60550845bcd0282c2b3dd8757e133c043132159341777cf1ba483ba464","audit_file":"calculation/direct196_odd_overflow_5c8c/isolated/finite8_stage1/audits/AZeroFoldedPredecessorExperiment.lean.txt","audit_sha256":"16b30e25a5f898e24496d9efa297f9fd284b68134c0b81d6a0dd33564096c7fd","imports":["P196.Agent107FoldedTransducer.Agent107TransducerDefs"],"endpoints":["Direct196Overflow.AZeroFoldedPredecessorExperiment.predecessorWords","Direct196Overflow.AZeroFoldedPredecessorExperiment.pCandidates"],"verification_role":"new_definition_support","new_endpoints":[],"retained_endpoints":[],"definition_endpoints":["Direct196Overflow.AZeroFoldedPredecessorExperiment.predecessorWords","Direct196Overflow.AZeroFoldedPredecessorExperiment.pCandidates"]},"P196.Direct196Overflow.AZeroMinimalWidthExperiment":{"source":"sources/P196/Direct196Overflow/AZeroMinimalWidthExperiment.lean","object":"lib/P196/Direct196Overflow/AZeroMinimalWidthExperiment.olean","source_file":"calculation/direct196_odd_overflow_5c8c/isolated/finite8_stage1/sources/AZeroMinimalWidthExperiment.lean.txt","source_sha256":"8eb042e3b90f53759c30c0701a52705a5edafff66a2c4f9f5c2091c32a84169b","audit_file":"calculation/direct196_odd_overflow_5c8c/isolated/finite8_stage1/audits/AZeroMinimalWidthExperiment.lean.txt","audit_sha256":"b1b40751ef0eec58b90eaf9376f52e72f87a1566a26dca564a8871850ac0442b","imports":["P196.Direct196Overflow.AZeroFoldedPredecessorExperiment"],"endpoints":["Direct196Overflow.AZeroMinimalWidthExperiment.six_m4_templates_pass_lower_check"],"verification_role":"new_mathematical_target","new_endpoints":["Direct196Overflow.AZeroMinimalWidthExperiment.six_m4_templates_pass_lower_check"],"retained_endpoints":[],"definition_endpoints":[]},"P196.Direct196Overflow.AZeroMinimalPrefixCarryProduct":{"source":"sources/P196/Direct196Overflow/AZeroMinimalPrefixCarryProduct.lean","object":"lib/P196/Direct196Overflow/AZeroMinimalPrefixCarryProduct.olean","source_file":"calculation/direct196_odd_overflow_5c8c/isolated/finite8_stage1/sources/AZeroMinimalPrefixCarryProduct.lean.txt","source_sha256":"12aed84f9f4e378342b4577290cce23358c02ccb7fe8211c5f96e44a9d913852","audit_file":"calculation/direct196_odd_overflow_5c8c/isolated/finite8_stage1/audits/AZeroMinimalPrefixCarryProduct.lean.txt","audit_sha256":"9155ee6ca44d0e578213514103000e516a41bd4489cf024f82ebe15f494c73f5","imports":["P196.Direct196Overflow.AZeroMinimalWidthExperiment"],"endpoints":["Direct196Overflow.AZeroMinimalPrefixCarryProduct.seventeen_five_normalization_maps","Direct196Overflow.AZeroMinimalPrefixCarryProduct.seventeen_word_and_lower_checks","Direct196Overflow.AZeroMinimalPrefixCarryProduct.seventeen_original_prefix_gates_through_P","Direct196Overflow.AZeroMinimalPrefixCarryProduct.seventeen_first_P_has_empty_R_search"],"verification_role":"new_mathematical_target","new_endpoints":["Direct196Overflow.AZeroMinimalPrefixCarryProduct.seventeen_five_normalization_maps","Direct196Overflow.AZeroMinimalPrefixCarryProduct.seventeen_word_and_lower_checks","Direct196Overflow.AZeroMinimalPrefixCarryProduct.seventeen_original_prefix_gates_through_P","Direct196Overflow.AZeroMinimalPrefixCarryProduct.seventeen_first_P_has_empty_R_search"],"retained_endpoints":[],"definition_endpoints":[]},"P196.Direct196Overflow.AZeroTenRowCentreCounterpath":{"source":"sources/P196/Direct196Overflow/AZeroTenRowCentreCounterpath.lean","object":"lib/P196/Direct196Overflow/AZeroTenRowCentreCounterpath.olean","source_file":"calculation/direct196_odd_overflow_5c8c/isolated/finite8_stage1/sources/AZeroTenRowCentreCounterpath.lean.txt","source_sha256":"d4ec9daf4a9c8d3cc30511814e8b75f01b7149f985474e81bea8cd2ce651bec5","audit_file":"calculation/direct196_odd_overflow_5c8c/isolated/finite8_stage1/audits/AZeroTenRowCentreCounterpath.lean.txt","audit_sha256":"9354e425db6847ceb0eda31b226d81ec40e7e4cd2f8b492b95e690e181ddf8b5","imports":["P196.Direct196Overflow.AZeroMinimalPrefixCarryProduct"],"endpoints":["Direct196Overflow.AZeroTenRowCentreCounterpath.ten_complete_normalization_maps","Direct196Overflow.AZeroTenRowCentreCounterpath.folded_words_widths_and_growths","Direct196Overflow.AZeroTenRowCentreCounterpath.all_six_original_upper_prefix_gates","Direct196Overflow.AZeroTenRowCentreCounterpath.first_G_is_at_H_centre_and_D_is_binary"],"verification_role":"new_mathematical_target","new_endpoints":["Direct196Overflow.AZeroTenRowCentreCounterpath.ten_complete_normalization_maps","Direct196Overflow.AZeroTenRowCentreCounterpath.folded_words_widths_and_growths","Direct196Overflow.AZeroTenRowCentreCounterpath.all_six_original_upper_prefix_gates","Direct196Overflow.AZeroTenRowCentreCounterpath.first_G_is_at_H_centre_and_D_is_binary"],"retained_endpoints":[],"definition_endpoints":[]},"P196.Direct196Overflow.AZeroProductChoiceCompleteness":{"source":"sources/P196/Direct196Overflow/AZeroProductChoiceCompleteness.lean","object":"lib/P196/Direct196Overflow/AZeroProductChoiceCompleteness.olean","source_file":"calculation/direct196_odd_overflow_5c8c/isolated/finite8_stage1/sources/AZeroProductChoiceCompleteness.lean.txt","source_sha256":"82b1ecd82ec1e8cd70ccf8b64b3f76c911f01d4c890311ee260e72810f249a4e","audit_file":"calculation/direct196_odd_overflow_5c8c/isolated/finite8_stage1/audits/AZeroProductChoiceCompleteness.lean.txt","audit_sha256":"2f0e8d11bd8d63996cb1c4f24fad8d8ffe7f56c78fd954d8e2d733efa81f5737","imports":["P196.Direct196Overflow.AZeroMinimalPrefixCarryProduct"],"endpoints":["Direct196Overflow.AZeroProductChoiceCompleteness.stepChoices_complete","Direct196Overflow.AZeroProductChoiceCompleteness.productStep_complete"],"verification_role":"new_mathematical_target","new_endpoints":["Direct196Overflow.AZeroProductChoiceCompleteness.stepChoices_complete","Direct196Overflow.AZeroProductChoiceCompleteness.productStep_complete"],"retained_endpoints":[],"definition_endpoints":[]},"P196.Direct196Overflow.AZeroOlderRPrefixObstruction":{"source":"sources/P196/Direct196Overflow/AZeroOlderRPrefixObstruction.lean","object":"lib/P196/Direct196Overflow/AZeroOlderRPrefixObstruction.olean","source_file":"calculation/direct196_odd_overflow_5c8c/isolated/finite8_stage1/sources/AZeroOlderRPrefixObstruction.lean.txt","source_sha256":"c6d22378b70cf98f7133605f34f76a2024cd55234c95f4d7d2b1b59ccea2d4eb","audit_file":"calculation/direct196_odd_overflow_5c8c/isolated/finite8_stage1/audits/AZeroOlderRPrefixObstruction.lean.txt","audit_sha256":"0888285fdaa72000a6fd20dba36ca7aff4f525cfc4e9591ca8242de83cbf1db1","imports":["P196.Direct196Overflow.AZeroProductChoiceCompleteness","P196.Direct196Overflow.AZeroFullColumns","P196.Direct196Overflow.AZeroTenRowCentreCounterpath"],"endpoints":["Direct196Overflow.AZeroOlderRPrefixObstruction.actual_pairPaths_member","Direct196Overflow.AZeroOlderRPrefixObstruction.prefix_nine_nine_eleven_forces_no_growth","Direct196Overflow.AZeroOlderRPrefixObstruction.counterpath_R_has_no_admissible_predecessor"],"verification_role":"new_mathematical_target","new_endpoints":["Direct196Overflow.AZeroOlderRPrefixObstruction.actual_pairPaths_member","Direct196Overflow.AZeroOlderRPrefixObstruction.prefix_nine_nine_eleven_forces_no_growth","Direct196Overflow.AZeroOlderRPrefixObstruction.counterpath_R_has_no_admissible_predecessor"],"retained_endpoints":[],"definition_endpoints":[]},"P196.Direct196Overflow.AZeroOlderCentreCounterpath":{"source":"sources/P196/Direct196Overflow/AZeroOlderCentreCounterpath.lean","object":"lib/P196/Direct196Overflow/AZeroOlderCentreCounterpath.olean","source_file":"calculation/direct196_odd_overflow_5c8c/isolated/finite8_stage1/sources/AZeroOlderCentreCounterpath.lean.txt","source_sha256":"ebbe5aeb22122f11fa276c6aadf840cfebbbe38c798b578de65df1e883ab9b76","audit_file":"calculation/direct196_odd_overflow_5c8c/isolated/finite8_stage1/audits/AZeroOlderCentreCounterpath.lean.txt","audit_sha256":"10e1ffe17798710b1985ac5a3514ab25a80f70d59438f5af73da74bfbaf14416","imports":["P196.Direct196Overflow.AZeroTenRowCentreCounterpath"],"endpoints":["Direct196Overflow.AZeroOlderCentreCounterpath.four_older_normalization_maps","Direct196Overflow.AZeroOlderCentreCounterpath.thirteen_complete_normalization_maps","Direct196Overflow.AZeroOlderCentreCounterpath.older_folded_words_widths_and_growths","Direct196Overflow.AZeroOlderCentreCounterpath.alternate_R_retains_original_upper_gates"],"verification_role":"new_mathematical_target","new_endpoints":["Direct196Overflow.AZeroOlderCentreCounterpath.four_older_normalization_maps","Direct196Overflow.AZeroOlderCentreCounterpath.thirteen_complete_normalization_maps","Direct196Overflow.AZeroOlderCentreCounterpath.older_folded_words_widths_and_growths","Direct196Overflow.AZeroOlderCentreCounterpath.alternate_R_retains_original_upper_gates"],"retained_endpoints":[],"definition_endpoints":[]},"P196.Direct196Overflow.AZeroOlderSPrefixStates":{"source":"sources/P196/Direct196Overflow/AZeroOlderSPrefixStates.lean","object":"lib/P196/Direct196Overflow/AZeroOlderSPrefixStates.olean","source_file":"calculation/direct196_odd_overflow_5c8c/isolated/finite8_stage1/sources/AZeroOlderSPrefixStates.lean.txt","source_sha256":"279361dc29915e51344a5b723b1b5fa8ca7e1f4fcd154c02603056f1e1e92c13","audit_file":"calculation/direct196_odd_overflow_5c8c/isolated/finite8_stage1/audits/AZeroOlderSPrefixStates.lean.txt","audit_sha256":"254d682e059522bc84b01ae321104f1e59b728babdfea7f8af6cf797a537072a","imports":["P196.Direct196Overflow.AZeroOlderRPrefixObstruction"],"endpoints":["Direct196Overflow.AZeroOlderSPrefixStates.prefix_nine_nine_eleven_complete_predecessor"],"verification_role":"new_mathematical_target","new_endpoints":["Direct196Overflow.AZeroOlderSPrefixStates.prefix_nine_nine_eleven_complete_predecessor"],"retained_endpoints":[],"definition_endpoints":[]}}''')
FIXED_SCOPE = json.loads(r'''{"accepted_inputs":323,"target_modules":8,"closure_modules":331,"new_mathematical_modules":7,"new_mathematical_endpoints":19,"new_definition_support_modules":1,"definition_api_checks":2,"context_revalidation_modules":0,"context_revalidation_endpoints":0,"expected_full_type_audits":8,"expected_nonempty_full_type_audits":8,"zero_endpoint_support_import_audits":0}''')
RETAINED_STAGE1 = json.loads(r'''{"policy_file":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/policy.json","policy_sha256":"9ab3a7775d189493812e8994b8092e320a81e434d5867dc3d091df62bbdd4335","native_workflow_file":".github/workflows/research-direct196-a-post36-stage1-isolated.yml","native_workflow_sha256":"cf946196a5edcd5aecb716d6d90f99dcfa990c62dcee2167e7cfdb97c841d181","target_modules":38,"full_theorem_assertions":92,"completed_original_contracts":23,"completed_original_full_assertions":56,"completed_original_actions":92,"custody_commit":"ee16bcbeb76e483a11079d2bbb22ecc31d131084","custody_manifest_sha256":"06bd847680cc801be825e3b00b7d06c9706e58880618065df3d3ae2b03ff8892","custody_review":{"commit":"51a46eb1dc8d891be0c061f7cec00e9a09921790","tree":"cc07309e4d5e4e3c620bdd95eddc75e721cf1fb8","path":"calculation/direct196_odd_overflow_5c8c/verification/post36_stage1_gate22_completed_original/repo_survey.original_custody_review.json","bytes":345187,"sha256":"82d2e75a7d3cb074f1154962c14f290e34d372d6c0e65ad14c8c280ae2f43c13","git_blob":"f6a8a08d005a0e48b9d75d90a6c123665e0056fc","checks":613},"native_status":"FAILED_INCOMPLETE","objects_restored_for_finite_gate":0,"original_actions_repeated":0,"output_workflow_file":".github/workflows/research-direct196-a-post36-stage1-outputs.yml","output_workflow_sha256":"c21d6c9ccb4e811ac0d752d2914e445d7efcb03ef5101db3a789badb20d2de4a"}''')

RESUME_FOUR = {"schema":"p196.finite8.resume-original-four.v1","descriptor_file":"calculation/direct196_odd_overflow_5c8c/isolated/finite8_stage1/original_four.json","descriptor_sha256":"c91e2ee8c238e9661c99325de42bc370fbdf5fde48fd0d4aaee63ba0fce614c9","transport_source_commit":"89221285915d0c3b86931def5cdcde65557b5598","transport_run_id":52016370948,"transport_job_id":160830249864,"artifact_id":17938401871,"artifact_name":"finite8-original-four-outputs-52016370948","artifact_bytes":461413,"artifact_sha256":"813897049bb4e3b25e176508b41e3b559ea1b3044cc800b64dbae2e55bf998ff","original_source_commit":"dc2880adb7f49fa19465cca9f065972efcda562d","original_run_id":52012378792,"original_job_id":160817531430,"completed_modules":["P196.Direct196Overflow.AZeroFoldedPredecessorExperiment","P196.Direct196Overflow.AZeroMinimalWidthExperiment","P196.Direct196Overflow.AZeroMinimalPrefixCarryProduct","P196.Direct196Overflow.AZeroTenRowCentreCounterpath"],"original_actions":16,"original_mathematical_assertions":9,"original_definition_signatures":2,"fresh_modules":["P196.Direct196Overflow.AZeroProductChoiceCompleteness","P196.Direct196Overflow.AZeroOlderRPrefixObstruction","P196.Direct196Overflow.AZeroOlderCentreCounterpath","P196.Direct196Overflow.AZeroOlderSPrefixStates"],"fresh_actions":16,"fresh_mathematical_assertions":10}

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
         "exact eight selected source, audit, import and declaration bindings")
    need(policy["new_mathematical_modules"] == order[1:] and
         policy["new_definition_support_modules"] == order[:1] and
         policy["cumulative_successor_modules"] == [] and
         policy["context_revalidation_modules"] == [], "seven theorem modules and one definition provider")
    endpoints = [e for n in order for e in targets[n]["endpoints"]]
    mathematical = [e for n in order for e in targets[n]["new_endpoints"]]
    definitions = [e for n in order for e in targets[n]["definition_endpoints"]]
    need(len(endpoints) == len(set(endpoints)) == 21 and
         len(mathematical) == len(set(mathematical)) == 19 and
         len(definitions) == len(set(definitions)) == 2 and
         not set(mathematical).intersection(definitions),
         "nineteen theorem assertions and two separate definition signature checks")
    groups = policy["input_modules"]
    need(set(groups) == {"original314","completed36","fullhigh"} and
         [len(groups[k]) for k in ("original314","completed36","fullhigh")] == [311,11,1],
         "exact 311 plus 11 plus 1 original inputs")
    inputs = [n for g in groups.values() for n in g]
    need(len(inputs) == len(set(inputs)) == 323 and not set(inputs).intersection(order),
         "disjoint 323 original inputs and eight fresh targets")
    need(exact_json(policy["scope"],FIXED_SCOPE) and exact_json(policy["retained_stage1"],RETAINED_STAGE1),
         "fixed finite scope and separately preserved Stage1 boundary")
    need(exact_json(policy["limits"],LIMITS), "unchanged action and workflow limits")
    need(exact_json(policy["resume_four"],RESUME_FOUR), "exact original-four reuse and remaining-four scope")

def retained_controls(root,policy):
    frozen = RETAINED_STAGE1
    prior = jread(pinned(root,frozen["policy_file"],frozen["policy_sha256"]))
    need(policy["input_modules"] == prior["input_modules"] and
         policy["expected_provenance_counts"] == prior["expected_provenance_counts"] and
         all(policy["program_sha256"].get(p) == h for p,h in prior["program_sha256"].items()),
         "all original Stage1 program and accepted-input selections unchanged")
    expected = {frozen["policy_file"]:frozen["policy_sha256"],
                frozen["native_workflow_file"]:frozen["native_workflow_sha256"],
                frozen["output_workflow_file"]:frozen["output_workflow_sha256"]}
    for binding in prior["targets"].values():
        expected[binding["source_file"]] = binding["source_sha256"]
        expected[binding["audit_file"]] = binding["audit_sha256"]
    need(policy["preserved_file_sha256"] == expected,
         "complete unchanged Stage1 source, audit, policy and native workflow map")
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
         "ci/direct196-finite8-resume4-ddb6bfdc-5c8c105226cc" and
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

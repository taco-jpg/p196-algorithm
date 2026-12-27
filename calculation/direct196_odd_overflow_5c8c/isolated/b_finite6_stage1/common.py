#!/usr/bin/env python3
"""Exact controls for six new finite B modules over334 authenticated originals."""
import contextlib, hashlib, importlib.util, json, os, re, shutil, subprocess, sys
from pathlib import Path
sys.dont_write_bytecode = True
CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/b_finite6_stage1"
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

EXPECTED_ORDER = json.loads(r'''["P196.Direct196Overflow.BNinthGrowthRelation","P196.Direct196Overflow.BTenthNoGrowthPrefix","P196.Direct196Overflow.BEleventhGrowthRelation","P196.Direct196Overflow.BGrowingYThirteenObstruction","P196.Direct196Overflow.BShortReturnObstructions","P196.Direct196Overflow.BThirteenGrowthRelation"]''')
EXPECTED_TARGETS = json.loads(r'''{"P196.Direct196Overflow.BNinthGrowthRelation":{"source":"sources/P196/Direct196Overflow/BNinthGrowthRelation.lean","object":"lib/P196/Direct196Overflow/BNinthGrowthRelation.olean","source_file":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite6_stage1/sources/BNinthGrowthRelation.lean.txt","source_sha256":"51b1133c5f8f510bccb9903aecbba1426064c4a301de55d2d56e05ddf0d0c92c","audit_file":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite6_stage1/audits/BNinthGrowthRelation.lean.txt","audit_sha256":"e360173d1ff6ad97cef1b56d6b122a5194a2e4ccbc191e4b574d895cf4d84a90","imports":["P196.Direct196Overflow.BFiveMinimalGapParity"],"endpoints":["Direct196Overflow.BNinthGrowthRelation.finite_forbidden_ninth_prefixes","Direct196Overflow.BNinthGrowthRelation.literal_ninth_growth_rule","Direct196Overflow.BNinthGrowthRelation.ninth_growth_complement"],"verification_role":"new_mathematical_target","new_endpoints":["Direct196Overflow.BNinthGrowthRelation.finite_forbidden_ninth_prefixes","Direct196Overflow.BNinthGrowthRelation.literal_ninth_growth_rule","Direct196Overflow.BNinthGrowthRelation.ninth_growth_complement"],"retained_endpoints":[],"definition_endpoints":[]},"P196.Direct196Overflow.BTenthNoGrowthPrefix":{"source":"sources/P196/Direct196Overflow/BTenthNoGrowthPrefix.lean","object":"lib/P196/Direct196Overflow/BTenthNoGrowthPrefix.olean","source_file":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite6_stage1/sources/BTenthNoGrowthPrefix.lean.txt","source_sha256":"a5bc3e4a49316cbcdff1a6873d7ecf0dcee30dbf8bea392f94c65641276997fe","audit_file":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite6_stage1/audits/BTenthNoGrowthPrefix.lean.txt","audit_sha256":"0e11b7219b0222a88357add59040aee7cd213b772db7bdc811aca9d650c43f4d","imports":["P196.Direct196Overflow.BNinthGrowthRelation"],"endpoints":["Direct196Overflow.BTenthNoGrowthPrefix.finite_allowed_ninth_tenth_prefix_empty","Direct196Overflow.BTenthNoGrowthPrefix.growing_tenth_four_columns_impossible"],"verification_role":"new_mathematical_target","new_endpoints":["Direct196Overflow.BTenthNoGrowthPrefix.finite_allowed_ninth_tenth_prefix_empty","Direct196Overflow.BTenthNoGrowthPrefix.growing_tenth_four_columns_impossible"],"retained_endpoints":[],"definition_endpoints":[]},"P196.Direct196Overflow.BEleventhGrowthRelation":{"source":"sources/P196/Direct196Overflow/BEleventhGrowthRelation.lean","object":"lib/P196/Direct196Overflow/BEleventhGrowthRelation.olean","source_file":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite6_stage1/sources/BEleventhGrowthRelation.lean.txt","source_sha256":"3956763648147184e9e08e6ab660ec06f3499e46c2ca4fca2881800390de03a2","audit_file":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite6_stage1/audits/BEleventhGrowthRelation.lean.txt","audit_sha256":"5023621b8b5a3cdaf8db576dcad2019d8fce037fdd603edf560e424386d08c1a","imports":["P196.Direct196Overflow.BNinthGrowthRelation"],"endpoints":["Direct196Overflow.BEleventhGrowthRelation.finite_forbidden_eleventh_prefixes","Direct196Overflow.BEleventhGrowthRelation.literal_eleventh_growth_rule","Direct196Overflow.BEleventhGrowthRelation.eleventh_growth_balance"],"verification_role":"new_mathematical_target","new_endpoints":["Direct196Overflow.BEleventhGrowthRelation.finite_forbidden_eleventh_prefixes","Direct196Overflow.BEleventhGrowthRelation.literal_eleventh_growth_rule","Direct196Overflow.BEleventhGrowthRelation.eleventh_growth_balance"],"retained_endpoints":[],"definition_endpoints":[]},"P196.Direct196Overflow.BGrowingYThirteenObstruction":{"source":"sources/P196/Direct196Overflow/BGrowingYThirteenObstruction.lean","object":"lib/P196/Direct196Overflow/BGrowingYThirteenObstruction.olean","source_file":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite6_stage1/sources/BGrowingYThirteenObstruction.lean.txt","source_sha256":"733ede8091c94c5c962311897745483f4d1cae7dd258c59b2298ac5904cf1201","audit_file":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite6_stage1/audits/BGrowingYThirteenObstruction.lean.txt","audit_sha256":"cc6e6727f09174c1141560c0e1ab49465c59d3f00c1f87505ef31da9af727d84","imports":["P196.Direct196Overflow.BEleventhGrowthRelation"],"endpoints":["Direct196Overflow.BGrowingYThirteenObstruction.finite_thirteen_growing_y_prefix_empty","Direct196Overflow.BGrowingYThirteenObstruction.growing_y_thirteen_five_columns_impossible"],"verification_role":"new_mathematical_target","new_endpoints":["Direct196Overflow.BGrowingYThirteenObstruction.finite_thirteen_growing_y_prefix_empty","Direct196Overflow.BGrowingYThirteenObstruction.growing_y_thirteen_five_columns_impossible"],"retained_endpoints":[],"definition_endpoints":[]},"P196.Direct196Overflow.BShortReturnObstructions":{"source":"sources/P196/Direct196Overflow/BShortReturnObstructions.lean","object":"lib/P196/Direct196Overflow/BShortReturnObstructions.olean","source_file":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite6_stage1/sources/BShortReturnObstructions.lean.txt","source_sha256":"60c48d78ae8b590d46b9e2b79cdf2484c2143b9c259e0c771f6e411052728937","audit_file":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite6_stage1/audits/BShortReturnObstructions.lean.txt","audit_sha256":"874ea6efe187d9394e0c208c91a2c5a9ab7f3742625cbff0f0b9085734b0726d","imports":["P196.Direct196Overflow.BEleventhGrowthRelation","P196.Direct196Overflow.BGrowingYEightObstruction"],"endpoints":["Direct196Overflow.BShortReturnObstructions.finite_short_returns_empty","Direct196Overflow.BShortReturnObstructions.growing_W_five_zeros_impossible","Direct196Overflow.BShortReturnObstructions.nongrowing_W_five_zeros_impossible","Direct196Overflow.BShortReturnObstructions.growing_W_four_zeros_impossible"],"verification_role":"new_mathematical_target","new_endpoints":["Direct196Overflow.BShortReturnObstructions.finite_short_returns_empty","Direct196Overflow.BShortReturnObstructions.growing_W_five_zeros_impossible","Direct196Overflow.BShortReturnObstructions.nongrowing_W_five_zeros_impossible","Direct196Overflow.BShortReturnObstructions.growing_W_four_zeros_impossible"],"retained_endpoints":[],"definition_endpoints":[]},"P196.Direct196Overflow.BThirteenGrowthRelation":{"source":"sources/P196/Direct196Overflow/BThirteenGrowthRelation.lean","object":"lib/P196/Direct196Overflow/BThirteenGrowthRelation.olean","source_file":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite6_stage1/sources/BThirteenGrowthRelation.lean.txt","source_sha256":"df3e5f43d04d9a2ef42a4c6b7ba632003155e6947585c386d04a77fe9b5d0d27","audit_file":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite6_stage1/audits/BThirteenGrowthRelation.lean.txt","audit_sha256":"fe34a3db3d85880e0c4030c1032ed79ee32144600349f10a7515deef052e5c17","imports":["P196.Direct196Overflow.BEleventhGrowthRelation","P196.Direct196Overflow.BGrowingYEightObstruction"],"endpoints":["Direct196Overflow.BThirteenGrowthRelation.finite_forbidden_thirteen_prefixes","Direct196Overflow.BThirteenGrowthRelation.literal_thirteen_growth_rule"],"verification_role":"new_mathematical_target","new_endpoints":["Direct196Overflow.BThirteenGrowthRelation.finite_forbidden_thirteen_prefixes","Direct196Overflow.BThirteenGrowthRelation.literal_thirteen_growth_rule"],"retained_endpoints":[],"definition_endpoints":[]}}''')
FIXED_SCOPE = json.loads(r'''{"accepted_inputs":334,"original323_inputs":323,"original_finite8_inputs":8,"original_b_finite3_inputs":3,"target_modules":6,"closure_modules":340,"new_mathematical_modules":6,"new_mathematical_endpoints":16,"new_definition_support_modules":0,"definition_api_checks":0,"context_revalidation_modules":0,"context_revalidation_endpoints":0,"expected_full_type_audits":6,"expected_nonempty_full_type_audits":6,"zero_endpoint_support_import_audits":0}''')
RETAINED_STAGE1 = json.loads(r'''{"policy_file":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/policy.json","policy_sha256":"9ab3a7775d189493812e8994b8092e320a81e434d5867dc3d091df62bbdd4335","native_workflow_file":".github/workflows/research-direct196-a-post36-stage1-isolated.yml","native_workflow_sha256":"cf946196a5edcd5aecb716d6d90f99dcfa990c62dcee2167e7cfdb97c841d181","target_modules":38,"full_theorem_assertions":92,"completed_original_contracts":23,"completed_original_full_assertions":56,"completed_original_actions":92,"custody_commit":"ee16bcbeb76e483a11079d2bbb22ecc31d131084","custody_manifest_sha256":"06bd847680cc801be825e3b00b7d06c9706e58880618065df3d3ae2b03ff8892","custody_review":{"commit":"51a46eb1dc8d891be0c061f7cec00e9a09921790","tree":"cc07309e4d5e4e3c620bdd95eddc75e721cf1fb8","path":"calculation/direct196_odd_overflow_5c8c/verification/post36_stage1_gate22_completed_original/repo_survey.original_custody_review.json","bytes":345187,"sha256":"82d2e75a7d3cb074f1154962c14f290e34d372d6c0e65ad14c8c280ae2f43c13","git_blob":"f6a8a08d005a0e48b9d75d90a6c123665e0056fc","checks":613},"native_status":"FAILED_INCOMPLETE","objects_restored_for_finite_gate":0,"original_actions_repeated":0,"output_workflow_file":".github/workflows/research-direct196-a-post36-stage1-outputs.yml","output_workflow_sha256":"c21d6c9ccb4e811ac0d752d2914e445d7efcb03ef5101db3a789badb20d2de4a"}''')
RETAINED_FINITE8 = json.loads(r'''{"policy_file":"calculation/direct196_odd_overflow_5c8c/isolated/finite8_stage1/policy.json","policy_sha256":"9b093db5abb5d1eae18334fbaa974edd67e37d652c7fd0b7392b9725e85de47a","native_workflow_file":".github/workflows/research-direct196-finite8-native.yml","native_workflow_sha256":"2352257511e154e7ab3e0da3bc193b6a67a4aae8a7eda8cc86be12ac10ca1502","successful_native_workflow_sha256":"37b3119e0bd26e2ad46d193ef6d9efd9b6db2baf56140ce2a351898030776d41","source_commit":"782af1fa279ba440c4602e16261689fde9067378","run_id":52022688019,"job_id":160850461140,"evidence_commit":"2bb45faad0f60f4f7d11c9efd9cdd7e128827189","custody_commit":"04a0e6887c33fe16930f831e8a1ba1b509523c89","custody_manifest_sha256":"0cf4c9e46482ea8d7f74318729f3e3892392d41dfb9e1ba898d4bcc8390f9617","completed_original_contracts":8,"completed_original_mathematical_modules":7,"completed_original_full_assertions":19,"completed_original_definition_signatures":2,"definition_theorem_credit":0,"completed_original_actions":32,"native_status":"ISOLATED_ACCEPTANCE","historical_prerequisite_commands":25,"historical_prerequisite_tests":4716,"historical_prerequisites_repeated":false,"original_actions_repeated":0}''')
RETAINED_B_FINITE3 = json.loads(r'''{"policy_file":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite3_stage1/policy.json","policy_sha256":"b9ace048ca7d37cb14ba2ab3b1c42e73085fa9140756057cc028aa4ee716fbae","common_file":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite3_stage1/common.py","common_sha256":"9c9a3766c7f33c4c14909b6eaa2b5ddfda8669ae8b4e41f96d2260d6640799b8","native_workflow_file":".github/workflows/research-direct196-b-finite3-native.yml","native_workflow_sha256":"aad3abdad42a168c91af93a8866a22e98cc29281a5418d8d7a22375aeed7c4ea","source_commit":"1c789f72bad38a5a7f7b1e789fe060d82f9a3ffe","run_id":52061096182,"job_id":160974056839,"native_status":"ISOLATED_ACCEPTANCE","completed_original_contracts":3,"completed_original_mathematical_assertions":15,"completed_original_actions":12,"historical_prerequisite_commands":27,"historical_prerequisite_tests":5828,"historical_admission_tests_repeated":false,"original_actions_repeated":0,"custody_commit":"9ffb9fa8db6621fde90f0c510d2c33710bdf3a91","custody_descriptor_path":"calculation/direct196_odd_overflow_5c8c/verification/b_finite3_completed_three_original/original_three.json","custody_descriptor_sha256":"518cf3447979e9cfc39d4c7fc5de6b6c583cd55300a6ab1a6022917e83d43c33"}''')
REUSE_THREE = json.loads(r'''{"schema":"p196.b-finite6.reuse-original-three.v1","descriptor_file":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite6_stage1/original_three.json","descriptor_sha256":"518cf3447979e9cfc39d4c7fc5de6b6c583cd55300a6ab1a6022917e83d43c33","transport_source_commit":"e2012fe70e35e9dc559f67dfd116aaf49f7f3879","transport_run_id":52065596691,"transport_job_id":160988354055,"artifact_id":17957778960,"artifact_name":"b-finite3-completed-three-outputs-52065596691","artifact_bytes":1349019,"artifact_sha256":"5b87c222433c275a0b66ae9d27c30f703c3d0256eba646f23243ccd11d982034","original_source_commit":"1c789f72bad38a5a7f7b1e789fe060d82f9a3ffe","original_run_id":52061096182,"original_job_id":160974056839,"completed_modules":["P196.Direct196Overflow.BFiveMinimalGapParity","P196.Direct196Overflow.BGrowingWMinimalGap","P196.Direct196Overflow.BGrowingYEightObstruction"],"original_actions":12,"original_mathematical_assertions":15,"accepted_original_context":334,"complete_context":340,"fresh_modules":["P196.Direct196Overflow.BNinthGrowthRelation","P196.Direct196Overflow.BTenthNoGrowthPrefix","P196.Direct196Overflow.BEleventhGrowthRelation","P196.Direct196Overflow.BGrowingYThirteenObstruction","P196.Direct196Overflow.BShortReturnObstructions","P196.Direct196Overflow.BThirteenGrowthRelation"],"fresh_actions":24,"fresh_mathematical_assertions":16,"nested_archive_acquisitions":0}''')

RESUME_FOUR = json.loads(r'''{"schema":"p196.b-finite6.resume-four.v1","descriptor_file":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite6_stage1/original_four.json","descriptor_sha256":"5ec993cbd37bb0b426b2228c34137bfc3dd8bee865be03999878717152cb6d79","original_policy_file":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite6_stage1/original_g_policy.json","original_policy_sha256":"d50210464407a5f15e9f20aa6abb06fe156606e36a4391974f5af78a1ad56a04","transport_source_commit":"b15bda633300e54f83f050a3f7eb200f6c5bd843","transport_run_id":52080660898,"transport_job_id":161036344463,"artifact_id":17963504034,"artifact_name":"b-finite6-original-four-outputs-52080660898","artifact_bytes":1659148,"artifact_sha256":"24e4e89156860743606239f929b3de3f7e0a6dfe70a122ac721e8a41d3274d2e","original_source_commit":"dfb46641e52ecfbe3f65cea02e8706f614f1d66e","original_run_id":52075205974,"original_job_id":161018927794,"completed_modules":["P196.Direct196Overflow.BNinthGrowthRelation","P196.Direct196Overflow.BTenthNoGrowthPrefix","P196.Direct196Overflow.BEleventhGrowthRelation","P196.Direct196Overflow.BGrowingYThirteenObstruction"],"original_actions":16,"original_mathematical_assertions":10,"accepted_original_context":334,"ready_context":338,"complete_context":340,"fresh_modules":["P196.Direct196Overflow.BShortReturnObstructions","P196.Direct196Overflow.BThirteenGrowthRelation"],"fresh_actions":8,"fresh_mathematical_assertions":6,"nested_archive_acquisitions":0}''')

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

def historical_context(root, policy):
    need(exact_json(policy["retained_b_finite3"], RETAINED_B_FINITE3),
         "exact historical F policy, source and original acceptance")
    retained = RETAINED_B_FINITE3
    historical = jread(pinned(root, retained["policy_file"], retained["policy_sha256"]))
    helper = load(root, retained["common_file"], retained["common_sha256"],
                  "b_finite6_pinned_historical_F_common")
    helper.scope(historical)
    return helper, historical

def scope(policy):
    order, targets = policy["target_order"], policy["targets"]
    need(order == EXPECTED_ORDER and targets == EXPECTED_TARGETS,
         "exact six selected sources, audits, imports and endpoint bindings")
    need(policy["new_mathematical_modules"] == order and
         policy["new_definition_support_modules"] == [] and
         policy["cumulative_successor_modules"] == [] and
         policy["context_revalidation_modules"] == [], "six new mathematical targets only")
    endpoints = [e for n in order for e in targets[n]["endpoints"]]
    need(len(order) == 6 and len(endpoints) == len(set(endpoints)) == 16 and
         all(targets[n]["new_endpoints"] == targets[n]["endpoints"] and
             targets[n]["definition_endpoints"] == [] and
             targets[n]["retained_endpoints"] == [] for n in order),
         "sixteen full new theorem assertions and zero definition credit")
    groups = policy["input_modules"]
    need(set(groups) == {"original314","completed36","fullhigh","finite8","original_b_finite3"} and
         [len(groups[k]) for k in ("original314","completed36","fullhigh","finite8","original_b_finite3")]
             == [311,11,1,8,3] and groups["original_b_finite3"] == REUSE_THREE["completed_modules"],
         "exact334 original input groups")
    inputs = [n for group in groups.values() for n in group]
    need(len(inputs) == len(set(inputs)) == 334 and not set(inputs).intersection(order),
         "disjoint334 accepted inputs and six new targets")
    need(exact_json(policy["scope"],FIXED_SCOPE) and
         exact_json(policy["limits"],LIMITS) and
         exact_json(policy["retained_stage1"],RETAINED_STAGE1) and
         exact_json(policy["retained_finite8"],RETAINED_FINITE8) and
         exact_json(policy["retained_b_finite3"],RETAINED_B_FINITE3) and
         exact_json(policy["reuse_three"],REUSE_THREE) and
         exact_json(policy["resume_four"],RESUME_FOUR),
         "fixed resources, all retained scopes and complete original-three authority")

def retained_controls(root, policy):
    previous, historical = historical_context(root, policy)
    previous.retained_controls(root, historical)
    groups = {k:v for k,v in policy["input_modules"].items() if k != "original_b_finite3"}
    counts = dict(policy["expected_provenance_counts"])
    need(counts.pop("original_b_finite3_isolated_contract",None) == 3 and
         groups == historical["input_modules"] and
         counts == historical["expected_provenance_counts"] and
         policy["input_modules"]["original_b_finite3"] == historical["target_order"],
         "unchanged331 selection plus the three exact original F contracts")
    need(all(policy["program_sha256"].get(path) == wanted
             for path,wanted in historical["program_sha256"].items()),
         "all383 historical program pins remain unchanged")
    expected = dict(historical["preserved_file_sha256"])
    expected[RETAINED_B_FINITE3["policy_file"]] = RETAINED_B_FINITE3["policy_sha256"]
    expected[RETAINED_B_FINITE3["native_workflow_file"]] = RETAINED_B_FINITE3["native_workflow_sha256"]
    for binding in historical["targets"].values():
        expected[binding["source_file"]] = binding["source_sha256"]
        expected[binding["audit_file"]] = binding["audit_sha256"]
    need(policy["preserved_file_sha256"] == expected,
         "complete unchanged Stage1, finite8 and F source, audit, policy and inactive workflows")
    for path,wanted in expected.items():
        pinned(root,path,wanted)
    return historical

def verify(root, out, policy_path, policy):
    scope(policy)
    need(policy_path == root/CONTROL/"policy.json", "actual G policy path")
    need(out.is_relative_to(Path(os.environ["RUNNER_TEMP"]).resolve()) and
         not out.is_relative_to(root) and not out.is_symlink(), "isolated stage root")
    need(os.environ["GITHUB_REPOSITORY"] == policy["repository"] ==
         "taco-jpg/p196-algorithm" and
         os.environ["GITHUB_REF_NAME"] == policy["branch"] ==
         "ci/direct196-b-finite6-resume4-retry3-874302d1-5c8c105226cc" and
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

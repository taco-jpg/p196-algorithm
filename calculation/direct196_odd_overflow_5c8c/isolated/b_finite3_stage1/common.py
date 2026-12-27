#!/usr/bin/env python3
"""Exact controls for three B modules using 331 original accepted inputs."""
import contextlib, hashlib, importlib.util, json, os, re, shutil, subprocess, sys
from pathlib import Path
sys.dont_write_bytecode = True
CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/b_finite3_stage1"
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

EXPECTED_ORDER = json.loads(r'''["P196.Direct196Overflow.BFiveMinimalGapParity","P196.Direct196Overflow.BGrowingWMinimalGap","P196.Direct196Overflow.BGrowingYEightObstruction"]''')
EXPECTED_TARGETS = json.loads(r'''{"P196.Direct196Overflow.BFiveMinimalGapParity":{"source":"sources/P196/Direct196Overflow/BFiveMinimalGapParity.lean","object":"lib/P196/Direct196Overflow/BFiveMinimalGapParity.olean","source_file":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite3_stage1/sources/BFiveMinimalGapParity.lean.txt","source_sha256":"f07a63e7087de7abfbe03373fbc62d0da30275770a6ef098d83c1a925d428bc0","audit_file":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite3_stage1/audits/BFiveMinimalGapParity.lean.txt","audit_sha256":"6056737e9ee78ecd13c5d588e74c17a8eb259c54dd0d7516b5403e624cdbdc68","imports":["P196.Direct196Overflow.AZeroProductChoiceCompleteness"],"endpoints":["Direct196Overflow.BFiveMinimalGapParity.finite_start_included","Direct196Overflow.BFiveMinimalGapParity.finite_zero_parity_closed","Direct196Overflow.BFiveMinimalGapParity.finite_boundary_checks","Direct196Overflow.BFiveMinimalGapParity.zero_reach_parity","Direct196Overflow.BFiveMinimalGapParity.smallest_odd_centre_requires_even","Direct196Overflow.BFiveMinimalGapParity.smallest_even_centre_impossible"],"verification_role":"new_mathematical_target","new_endpoints":["Direct196Overflow.BFiveMinimalGapParity.finite_start_included","Direct196Overflow.BFiveMinimalGapParity.finite_zero_parity_closed","Direct196Overflow.BFiveMinimalGapParity.finite_boundary_checks","Direct196Overflow.BFiveMinimalGapParity.zero_reach_parity","Direct196Overflow.BFiveMinimalGapParity.smallest_odd_centre_requires_even","Direct196Overflow.BFiveMinimalGapParity.smallest_even_centre_impossible"],"retained_endpoints":[],"definition_endpoints":[]},"P196.Direct196Overflow.BGrowingWMinimalGap":{"source":"sources/P196/Direct196Overflow/BGrowingWMinimalGap.lean","object":"lib/P196/Direct196Overflow/BGrowingWMinimalGap.olean","source_file":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite3_stage1/sources/BGrowingWMinimalGap.lean.txt","source_sha256":"e472b2f5797d9f2f5735c977588fa9f16e7d5a82782a0dfb02545a3630de07c2","audit_file":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite3_stage1/audits/BGrowingWMinimalGap.lean.txt","audit_sha256":"93682ce999d4419afba5ed5544899fb96b16d3766437f29a5134bade3cb6d225","imports":["P196.Direct196Overflow.BFiveMinimalGapParity"],"endpoints":["Direct196Overflow.BGrowingWMinimalGap.finite_centre_classification","Direct196Overflow.BGrowingWMinimalGap.growing_state_member","Direct196Overflow.BGrowingWMinimalGap.adjacent_growth_avoids_dangerous","Direct196Overflow.BGrowingWMinimalGap.smallest_odd_growing_impossible"],"verification_role":"new_mathematical_target","new_endpoints":["Direct196Overflow.BGrowingWMinimalGap.finite_centre_classification","Direct196Overflow.BGrowingWMinimalGap.growing_state_member","Direct196Overflow.BGrowingWMinimalGap.adjacent_growth_avoids_dangerous","Direct196Overflow.BGrowingWMinimalGap.smallest_odd_growing_impossible"],"retained_endpoints":[],"definition_endpoints":[]},"P196.Direct196Overflow.BGrowingYEightObstruction":{"source":"sources/P196/Direct196Overflow/BGrowingYEightObstruction.lean","object":"lib/P196/Direct196Overflow/BGrowingYEightObstruction.olean","source_file":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite3_stage1/sources/BGrowingYEightObstruction.lean.txt","source_sha256":"bd1dcae9f9a182c17a8ca5b1aa8e34c0db2ebf9677220237f0d232e86414640b","audit_file":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite3_stage1/audits/BGrowingYEightObstruction.lean.txt","audit_sha256":"30bd7bb405eb1d139ae0703c653dd97e70422291709ce788476751f5c8f6760e","imports":["P196.Direct196Overflow.BFiveMinimalGapParity"],"endpoints":["Direct196Overflow.BGrowingYEightObstruction.ten_column_prefix_empty","Direct196Overflow.BGrowingYEightObstruction.short_minimal_centres_rejected","Direct196Overflow.BGrowingYEightObstruction.literal_product_prefix_member","Direct196Overflow.BGrowingYEightObstruction.long_zero_prefix_empty","Direct196Overflow.BGrowingYEightObstruction.minimal_gap_growing_y_impossible"],"verification_role":"new_mathematical_target","new_endpoints":["Direct196Overflow.BGrowingYEightObstruction.ten_column_prefix_empty","Direct196Overflow.BGrowingYEightObstruction.short_minimal_centres_rejected","Direct196Overflow.BGrowingYEightObstruction.literal_product_prefix_member","Direct196Overflow.BGrowingYEightObstruction.long_zero_prefix_empty","Direct196Overflow.BGrowingYEightObstruction.minimal_gap_growing_y_impossible"],"retained_endpoints":[],"definition_endpoints":[]}}''')
FIXED_SCOPE = json.loads(r'''{"accepted_inputs":331,"original323_inputs":323,"original_finite8_inputs":8,"target_modules":3,"closure_modules":334,"new_mathematical_modules":3,"new_mathematical_endpoints":15,"new_definition_support_modules":0,"definition_api_checks":0,"context_revalidation_modules":0,"context_revalidation_endpoints":0,"expected_full_type_audits":3,"expected_nonempty_full_type_audits":3,"zero_endpoint_support_import_audits":0}''')
RETAINED_STAGE1 = json.loads(r'''{"policy_file":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/policy.json","policy_sha256":"9ab3a7775d189493812e8994b8092e320a81e434d5867dc3d091df62bbdd4335","native_workflow_file":".github/workflows/research-direct196-a-post36-stage1-isolated.yml","native_workflow_sha256":"cf946196a5edcd5aecb716d6d90f99dcfa990c62dcee2167e7cfdb97c841d181","target_modules":38,"full_theorem_assertions":92,"completed_original_contracts":23,"completed_original_full_assertions":56,"completed_original_actions":92,"custody_commit":"ee16bcbeb76e483a11079d2bbb22ecc31d131084","custody_manifest_sha256":"06bd847680cc801be825e3b00b7d06c9706e58880618065df3d3ae2b03ff8892","custody_review":{"commit":"51a46eb1dc8d891be0c061f7cec00e9a09921790","tree":"cc07309e4d5e4e3c620bdd95eddc75e721cf1fb8","path":"calculation/direct196_odd_overflow_5c8c/verification/post36_stage1_gate22_completed_original/repo_survey.original_custody_review.json","bytes":345187,"sha256":"82d2e75a7d3cb074f1154962c14f290e34d372d6c0e65ad14c8c280ae2f43c13","git_blob":"f6a8a08d005a0e48b9d75d90a6c123665e0056fc","checks":613},"native_status":"FAILED_INCOMPLETE","objects_restored_for_finite_gate":0,"original_actions_repeated":0,"output_workflow_file":".github/workflows/research-direct196-a-post36-stage1-outputs.yml","output_workflow_sha256":"c21d6c9ccb4e811ac0d752d2914e445d7efcb03ef5101db3a789badb20d2de4a"}''')

REUSE_EIGHT = json.loads(r'''{"schema":"p196.b-finite3.reuse-original-eight.v1","descriptor_file":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite3_stage1/original_eight.json","descriptor_sha256":"644a10ba7b239a1fbd24c2e20c17011e301f62b4aad454c4a1c5bdda8a8f5973","transport_source_commit":"252b1b30e01c74f101be599790e3ea878589a51e","transport_run_id":52025439464,"transport_job_id":160859230102,"artifact_id":17941059328,"artifact_name":"finite8-completed-eight-original-outputs-52025439464","artifact_bytes":758911,"artifact_sha256":"b103599c466e1df09c3695cd408298051c6f2d5bbaf92fcb0f86aaf01e286555","original_source_commit":"782af1fa279ba440c4602e16261689fde9067378","original_run_id":52022688019,"original_job_id":160850461140,"completed_modules":["P196.Direct196Overflow.AZeroFoldedPredecessorExperiment","P196.Direct196Overflow.AZeroMinimalWidthExperiment","P196.Direct196Overflow.AZeroMinimalPrefixCarryProduct","P196.Direct196Overflow.AZeroTenRowCentreCounterpath","P196.Direct196Overflow.AZeroProductChoiceCompleteness","P196.Direct196Overflow.AZeroOlderRPrefixObstruction","P196.Direct196Overflow.AZeroOlderCentreCounterpath","P196.Direct196Overflow.AZeroOlderSPrefixStates"],"original_actions":32,"original_mathematical_assertions":19,"original_definition_signatures":2,"original_definition_theorem_credit":0,"accepted_original_context":331,"fresh_modules":["P196.Direct196Overflow.BGrowingWMinimalGap","P196.Direct196Overflow.BGrowingYEightObstruction"],"fresh_actions":8,"fresh_mathematical_assertions":9}''')
RESUME_ONE = json.loads(r'''{"schema":"p196.b-finite3.resume-original-one.v1","descriptor_file":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite3_stage1/original_one.json","descriptor_sha256":"fd39cb7dcac84bc8063602f14124c5d170b596be569b08116c469e32dd29a21b","transport_source_commit":"b78d699d1766655af8e457d07979f81d25dbcee6","transport_run_id":52040940065,"transport_job_id":160909255410,"artifact_id":17947714077,"artifact_name":"b-finite3-original-one-outputs-52040940065","artifact_bytes":955648,"artifact_sha256":"1660eeed4134f0f683af30c5bd6ddf2e1f1ec848947198122ea983561e5bf5f5","original_source_commit":"127d7c8bcb4c516e8c68b52479f36c100ad7bc0a","original_run_id":52037307896,"original_job_id":160897666141,"completed_modules":["P196.Direct196Overflow.BFiveMinimalGapParity"],"fresh_modules":["P196.Direct196Overflow.BGrowingWMinimalGap","P196.Direct196Overflow.BGrowingYEightObstruction"],"original_actions":4,"original_mathematical_assertions":6,"fresh_actions":8,"fresh_mathematical_assertions":9,"accepted_original_context":331,"complete_context":334}''')
RETAINED_FINITE8 = json.loads(r'''{"policy_file":"calculation/direct196_odd_overflow_5c8c/isolated/finite8_stage1/policy.json","policy_sha256":"9b093db5abb5d1eae18334fbaa974edd67e37d652c7fd0b7392b9725e85de47a","native_workflow_file":".github/workflows/research-direct196-finite8-native.yml","native_workflow_sha256":"2352257511e154e7ab3e0da3bc193b6a67a4aae8a7eda8cc86be12ac10ca1502","successful_native_workflow_sha256":"37b3119e0bd26e2ad46d193ef6d9efd9b6db2baf56140ce2a351898030776d41","source_commit":"782af1fa279ba440c4602e16261689fde9067378","run_id":52022688019,"job_id":160850461140,"evidence_commit":"2bb45faad0f60f4f7d11c9efd9cdd7e128827189","custody_commit":"04a0e6887c33fe16930f831e8a1ba1b509523c89","custody_manifest_sha256":"0cf4c9e46482ea8d7f74318729f3e3892392d41dfb9e1ba898d4bcc8390f9617","completed_original_contracts":8,"completed_original_mathematical_modules":7,"completed_original_full_assertions":19,"completed_original_definition_signatures":2,"definition_theorem_credit":0,"completed_original_actions":32,"native_status":"ISOLATED_ACCEPTANCE","historical_prerequisite_commands":25,"historical_prerequisite_tests":4716,"historical_prerequisites_repeated":false,"original_actions_repeated":0}''')

RESUME_TWO = json.loads(r'''{"schema":"p196.b-finite3.resume-original-two.v1","descriptor_file":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite3_stage1/original_two.json","descriptor_sha256":"50da27c32939415c7a07ed95095e270564ba6cf4ff4afc5c5817cecdcd95d190","transport_source_commit":"7d8f357e42123b1c4fc05fde28776d2ce7958519","transport_run_id":52053935773,"transport_job_id":160951213275,"artifact_id":17953692498,"artifact_name":"b-finite3-original-two-outputs-52053935773","artifact_bytes":1189107,"artifact_sha256":"c7b0c381952905bf8d88aace860e6b183df318dd72e2825f907dc2874de41d26","original_source_commit":"8e092096a46daf837d807315fa336c1b440e70c2","original_run_id":52050797308,"original_job_id":160941139634,"completed_modules":["P196.Direct196Overflow.BFiveMinimalGapParity","P196.Direct196Overflow.BGrowingWMinimalGap"],"fresh_modules":["P196.Direct196Overflow.BGrowingYEightObstruction"],"original_actions":8,"original_mathematical_assertions":10,"fresh_actions":4,"fresh_mathematical_assertions":5,"accepted_original_context":331,"complete_context":334,"legacy_original_one_plan_retained":true,"legacy_original_eight_plan_retained":true}''')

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
         "exact three selected source, audit, import and declaration bindings")
    need(policy["new_mathematical_modules"] == order and
         policy["new_definition_support_modules"] == [] and
         policy["cumulative_successor_modules"] == [] and
         policy["context_revalidation_modules"] == [], "three mathematical targets only")
    endpoints = [e for n in order for e in targets[n]["endpoints"]]
    mathematical = [e for n in order for e in targets[n]["new_endpoints"]]
    need(len(order) == 3 and len(endpoints) == len(set(endpoints)) == 15 and
         endpoints == mathematical and all(not targets[n]["definition_endpoints"] and
         not targets[n]["retained_endpoints"] for n in order),
         "fifteen new theorem assertions and no definition credit")
    groups = policy["input_modules"]
    need(set(groups) == {"original314","completed36","fullhigh","finite8"} and
         [len(groups[k]) for k in ("original314","completed36","fullhigh","finite8")] == [311,11,1,8] and
         groups["finite8"] == REUSE_EIGHT["completed_modules"], "exact original331 selection")
    inputs = [n for g in groups.values() for n in g]
    need(len(inputs) == len(set(inputs)) == 331 and not set(inputs).intersection(order),
         "disjoint 331 accepted inputs and three fresh targets")
    need(exact_json(policy["scope"],FIXED_SCOPE) and
         exact_json(policy["retained_stage1"],RETAINED_STAGE1) and
         exact_json(policy["retained_finite8"],RETAINED_FINITE8),
         "new B scope and separately preserved prior gates")
    need(exact_json(policy["limits"],LIMITS), "unchanged action and workflow limits")
    need(exact_json(policy["reuse_eight"],REUSE_EIGHT), "exact original-eight input authority")
    need(exact_json(policy["resume_one"],RESUME_ONE), "unchanged original-one restore protocol")
    need(exact_json(policy["resume_two"],RESUME_TWO), "two original contracts and only Y fresh")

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
         "ci/direct196-b-finite3-resume2-3add8b60-5c8c105226cc" and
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

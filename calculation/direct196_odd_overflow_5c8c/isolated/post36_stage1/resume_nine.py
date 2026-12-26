#!/usr/bin/env python3
"""Restore nine complete original contracts without repeating any proof action."""
import argparse, copy, hashlib, importlib.util, json, os, shutil, subprocess, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1"
BASE_POLICY = "calculation/direct196_odd_overflow_5c8c/verification/post36_stage1_gate10_completed_original/policy.json"
BASE_POLICY_SHA = "4cc447e327be1f2b2ab8c01f4ba916f82e9a3e052fe2222896e5c391e73ef2d0"
PREVIOUS_HELPER_SHA = "44286c03ea17bf38dc5b67b45c651874009999181bd3706f11c77dd32303cf88"
TRANSPORT_GUARD = CONTROL + "/extract_gate10_outputs.py"
TRANSPORT_GUARD_SHA = "9d339a07466d8a20a4042a0ae75b174322a4eab1b69ddf6201aaeacf5a6df817"
MIXED_MODULE = "P196.Direct196Overflow.AZeroZeroOneNineRun"
FRESH_MODULE = "P196.Direct196Overflow.AZeroFourteenNineForkZero"
FAILED_MODULE = "P196.Direct196Overflow.AZeroForkZeroNineNext"
MODULES = tuple(json.loads("[\"P196.Direct196Overflow.AZeroZeroOneNineExit\",\"P196.Direct196Overflow.AZeroZeroOneNineBalance\",\"P196.Direct196Overflow.AZeroZeroOneNineTail\",\"P196.Direct196Overflow.AZeroZeroOneFullExit\",\"P196.Direct196Overflow.AZeroZeroOneNineRun\",\"P196.Direct196Overflow.AZeroFourteenNineForced\",\"P196.Direct196Overflow.AZeroFourteenNineForkFour\",\"P196.Direct196Overflow.AZeroFourteenNineForkNext\",\"P196.Direct196Overflow.AZeroFourteenNineForkZero\"]"))
NODE = "targets/08_AZeroFourteenNineForkZero/"
META = ("artifact.original.json", "run.original.json", "job.original.json", "receipt.json")
SOURCE_REPAIR = (
    FAILED_MODULE,
    "12e3b3243c981f09151d7ffe6707b15d4dd4ed4dd5c5ecbdfc1a787d88fe2fe1",
    "23697013424f0522b2966dce4e705f44d60598d6b445a4b85346812e5480ad95",
)
PROGRAM_INVERSE = {
    CONTROL + "/run.py": "e7143f9a3c44dd0d213a66b455b91364c42dd222e4e887578624e4318f3a1149",
    CONTROL + "/test_resume_eight.py": "ce36ebe435aa6952e6b58494bb9304f7d24fb278c24db05721b227f4d5f2dac1",
}
ADDED_PROGRAMS = {CONTROL + "/resume_nine.py", CONTROL + "/test_resume_nine.py",
    TRANSPORT_GUARD, CONTROL + "/common_temporary.py", CONTROL + "/prepare_temporary.py",
    CONTROL + "/prepare_original314_temporary.py", CONTROL + "/test_temporary_ci.py"}
TEXT_MEMBERS = set(json.loads("[\"targets/09_AZeroForkZeroNineNext/strict-build-0.log\",\"execution.json\",\"accepted_inputs.json\",\"policy.json\",\"intake.json\",\"accepted_input_origin_receipt.json\",\"runtime.json\",\"original_post17/original_pins.json\",\"parsed_imports.json\",\"completed36/staging_receipt.json\",\"full_high_original/receipt.json\",\"eight_resume/receipt.json\",\"targets/08_AZeroFourteenNineForkZero/execution.json\",\"targets/08_AZeroFourteenNineForkZero/target-0.json\",\"targets/08_AZeroFourteenNineForkZero/strict-build-0.log\",\"targets/08_AZeroFourteenNineForkZero/official-same-object-replay-0.log\",\"targets/08_AZeroFourteenNineForkZero/audit-imported-endpoints-0.log\",\"targets/08_AZeroFourteenNineForkZero/AuditTarget0.lean\",\"targets/08_AZeroFourteenNineForkZero/explicit-full-type-and-axiom-audit.log\",\"audits/AZeroFourteenNineForkZero.lean\",\"payload/sources/P196/Direct196Overflow/AZeroFourteenNineForkZero.lean\",\"targets/09_AZeroForkZeroNineNext/execution.json\",\"audits/AZeroForkZeroNineNext.lean\",\"payload/sources/P196/Direct196Overflow/AZeroForkZeroNineNext.lean\"]"))
BINARY_MEMBERS = set(json.loads("[\"payload/lib/P196/Direct196Overflow/AZeroFourteenNineForkZero.olean\",\"eight_resume/original-outputs.zip\"]"))
EXACT_TRANSPORT = json.loads("{\"source_commit\":\"fea9990e62476c4088ea53f2ea05adc8d008bab3\",\"run_id\":51911233228,\"job_id\":160496764744,\"run_attempt\":1,\"conclusion\":\"success\",\"artifact_id\":17896848798,\"artifact_name\":\"post36-stage1-gate10-original-outputs-51911233228\",\"artifact_bytes\":4334408,\"artifact_sha256\":\"9d25a6bf36dda7756b4e907fb7c97cf0ce4196164dc4fe1110aa0a456801f32b\"}")

PHASE_LOGS = {
    "build": "strict-build-0.log",
    "replay": "official-same-object-replay-0.log",
    "endpoint_audit": "audit-imported-endpoints-0.log",
}

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1048576), b""):
            h.update(block)
    return h.hexdigest()

def read_json(path):
    return json.loads(path.read_bytes())

def load_pinned(root, rel, wanted, label):
    path = root / rel
    need(path.is_file() and not path.is_symlink() and sha(path) == wanted,
         "pinned helper: " + label)
    spec = importlib.util.spec_from_file_location(label, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def validate_archive(base, cfg, text, binary):
    archive, original = base / "original-outputs.zip", base / "original"
    need(archive.is_file() and not archive.is_symlink() and
         archive.stat().st_size == cfg["transport"]["artifact_bytes"] and
         sha(archive) == cfg["transport"]["artifact_sha256"],
         "exact retained transport ZIP")
    expected = set(text) | set(binary) | set(META)
    need(set(cfg["files"]) == set(text) | set(binary), "exact selected-member pins")
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        need(len(names) == len(set(names)) and len(names) <= 100 and
             {x.filename for x in z.infolist() if not x.is_dir()} == expected,
             "complete unique selected transport inventory")
        for name in expected:
            need(not Path(name).is_absolute() and ".." not in Path(name).parts,
                 "fixed confined original member")
            path, info = original / name, z.getinfo(name)
            need(path.is_file() and not path.is_symlink() and
                 info.file_size <= (16 * 1048576 if name in binary else 1048576),
                 "bounded original transport member")
            with z.open(name) as stream:
                h = hashlib.sha256()
                for block in iter(lambda: stream.read(1048576), b""):
                    h.update(block)
            need(path.stat().st_size == info.file_size and sha(path) == h.hexdigest(),
                 "original ZIP and saved member identical: " + name)
            if name in cfg["files"]:
                need(path.stat().st_size == cfg["files"][name]["bytes"] and
                     sha(path) == cfg["files"][name]["sha256"],
                     "exact original selected bytes: " + name)

def fetch_api(reader, old, base, cfg, repository):
    api = "https://api.github.com/repos/" + repository
    for kind in ("original", "transport"):
        origin, got = cfg[kind], {}
        for label, endpoint in (("artifact", "/actions/artifacts/" + str(origin["artifact_id"])),
                                ("run", "/actions/runs/" + str(origin["run_id"])),
                                ("job", "/actions/jobs/" + str(origin["job_id"]))):
            raw = reader.get(api + endpoint)
            path = base / ("api-" + kind + "-" + label + ".json")
            with path.open("xb") as stream:
                stream.write(raw)
            got[label] = json.loads(raw)
        old.check_api(got["artifact"], got["run"], got["job"], origin)

def unpack_fixed(archive, original, text, binary):
    need(not original.exists(), "fresh original-member directory")
    original.mkdir()
    expected = set(text) | set(binary) | set(META)
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        need(len(names) == len(set(names)) and len(names) <= 100 and
             {x.filename for x in z.infolist() if not x.is_dir()} == expected,
             "complete unique fixed transport inventory before writes")
        for name in sorted(expected):
            need(not Path(name).is_absolute() and ".." not in Path(name).parts,
                 "fixed relative member")
            info = z.getinfo(name)
            need(info.file_size <= (16 * 1048576 if name in binary else 1048576),
                 "unchanged per-member bound")
            dest = original / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            with z.open(name) as source, dest.open("xb") as target:
                total = 0
                for block in iter(lambda: source.read(1048576), b""):
                    total += len(block)
                    need(total <= info.file_size, "bounded original stream")
                    target.write(block)
            need(total == info.file_size, "complete original stream")

def copy_original(source, dest, wanted, byte_count):
    need(source.is_file() and not source.is_symlink() and
         source.stat().st_size == byte_count and sha(source) == wanted,
         "authenticated original before exclusive copy")
    need(not dest.exists() and not dest.is_symlink(), "never overwrite an original object or carrier")
    dest.parent.mkdir(parents=True, exist_ok=True)
    with source.open("rb") as incoming, dest.open("xb") as outgoing:
        total = 0
        for block in iter(lambda: incoming.read(1048576), b""):
            total += len(block)
            need(total <= byte_count, "bounded original copy")
            outgoing.write(block)
    need(total == byte_count and sha(dest) == wanted, "byte-identical original copy")
    dest.chmod(0o444)

def predecessor_policy(root, policy):
    path = root / BASE_POLICY
    need(path.is_file() and not path.is_symlink() and sha(path) == BASE_POLICY_SHA,
         "exact original ab137 policy bytes")
    original = read_json(path)
    current = copy.deepcopy(policy)
    descriptor = current.pop("resume_nine")
    need(current["branch"] == "ci/direct196-resume9-f93be386-5c8c105226cc" and
         original["branch"] == "research/direct196-a-suffix-outputs5-5c8c105226cc",
         "exact reserved temporary ref and unchanged predecessor branch")
    current["branch"] = original["branch"]
    need(descriptor["modules"] == list(MODULES) and
         descriptor["previous_policy_file"] == BASE_POLICY and
         descriptor["previous_policy_sha256"] == BASE_POLICY_SHA,
         "exact nine-original policy descriptor")
    need(set(current["program_sha256"]) == set(original["program_sha256"]) | ADDED_PROGRAMS and
         not ADDED_PROGRAMS.intersection(original["program_sha256"]),
         "only seven additional pinned programs")
    for name in ADDED_PROGRAMS:
        del current["program_sha256"][name]
    for name, wanted in PROGRAM_INVERSE.items():
        need(original["program_sha256"][name] == wanted, "exact predecessor program")
        current["program_sha256"][name] = wanted
    name, before, after = SOURCE_REPAIR
    need(original["targets"][name]["source_sha256"] == before and
         current["targets"][name]["source_sha256"] == after,
         "only reviewed pending ForkZeroNineNext scalar projection")
    current["targets"][name]["source_sha256"] = before
    need(current == original, "complete semantic inverse to exact original ab137 policy")
    need(policy["target_order"][:9] == list(MODULES) and
         len(policy["target_order"]) == 38 and policy["scope"]["accepted_inputs"] == 323 and
         sum(len(names) for names in policy["input_modules"].values()) == 323,
         "same nine originals within frozen38/323")
    return original

def previous_helper(root, original):
    need(original["program_sha256"][CONTROL + "/resume_eight.py"] ==
         PREVIOUS_HELPER_SHA, "unchanged original-eight validator")
    previous = load_pinned(root, CONTROL + "/resume_eight.py", PREVIOUS_HELPER_SHA,
                           "unchanged_original_eight_validator")
    need(list(previous.MODULES) == list(MODULES[:8]) and
         previous.MIXED_MODULE == MIXED_MODULE, "exact prior eight contract order")
    return previous

def fixed_members():
    return set(TEXT_MEMBERS), set(BINARY_MEMBERS)

def fresh_contract(records, policy):
    r = policy["resume_nine"]
    name, index = FRESH_MODULE, 8
    full, runtime = records["execution.json"], records["runtime.json"]
    need(runtime["status"] == "passed" and
         runtime["compiler_sha256"] == policy["runtime"]["compiler_sha256"] and
         runtime["checker_sha256"] == policy["runtime"]["checker_sha256"],
         "same original compiler and official checker")
    b, pin = policy["targets"][name], r["target"]
    short = name.rsplit(".",1)[1]
    prefix = "targets/" + str(index).zfill(2) + "_" + short + "/"
    need(pin["target_receipt"] == prefix + "target-0.json" and
         pin["local_receipt"] == prefix + "execution.json" and
         pin["source_member"] == "payload/" + b["source"] and
         pin["object_member"] == "payload/" + b["object"] and
         pin["audit_source"] == "audits/" + short + ".lean" and
         pin["audit_log"] == prefix + "explicit-full-type-and-axiom-audit.log",
         "fixed original target member paths")
    target, local = records[pin["target_receipt"]], records[pin["local_receipt"]]
    need(target["module"] == name and target["status"] == "passed" and
         target["stage"] == "complete", "original three native phases passed")
    need(target["source_sha256"] == b["source_sha256"] == pin["source_sha256"] and
         target["object_sha256"] == pin["object_sha256"] and
         b["audit_sha256"] == pin["audit_sha256"], "same source/object/full-type audit")
    need(target["endpoints"] == b["endpoints"] and
         target["completed_predecessors"] == [] and target["predecessor_objects"] == {},
         "exact original single-target utility scope")
    for flag in ("source_unchanged", "object_unchanged", "object_unchanged_after_replay",
                 "strict_object_and_replayed_object_identical"):
        need(target[flag] is True, "original immutable object: " + flag)
    need(target["axioms"] == target["build_axioms"] == pin["expected_axioms"] and
         set(target["axioms"]) == set(b["endpoints"]) and
         all(set(v) <= {"propext","Classical.choice","Quot.sound"}
             for v in target["axioms"].values()), "original standard axiom map")
    need(local["status"] == "ISOLATED_ACCEPTANCE" and
         local["completed_targets"] == [name] and local["targets"] == {name:target} and
         local["actions"] == [target["build"],target["replay"],target["endpoint_audit"]],
         "original same-object three-action sequence")
    actions = [(key, prefix + filename, target[key]) for key,filename in PHASE_LOGS.items()]
    actions.append(("full_type_audit", pin["audit_log"], local["full_type_audit"]))
    original_out = Path(target["source"]).parents[4]
    need(target["source"] == str(original_out / "payload" / b["source"]) and
         target["object"] == str(original_out / "payload" / b["object"]),
         "one original physical payload")
    for key, logname, action in actions:
        need(action["name"] == Path(logname).stem and
             action["status"] == "passed" and action["exit_code"] == 0 and
             action["wall_timeout"] is False and action["LEAN_NUM_THREADS"] == "1" and
             action["cpu_limit_seconds"] == 1200 and action["wall_limit_seconds"] == 1200 and
             action["address_space_limit_bytes"] == 8589934592 and
             len(action["cpu_affinity"]) == 1, "original bounded successful action: " + key)
        need(action["cwd"] == str(original_out / "payload/sources") and
             action["LEAN_PATH"] == str(original_out / "payload/lib") and
             action["log"] == str(original_out / logname) and
             action["log_sha256"] == r["files"][logname]["sha256"],
             "same original action environment and log")
    need(target["build"]["command"] == [runtime["compiler"],"-j1",
         "-DwarningAsError=true","-o",target["object"],target["source"]] and
         target["replay"]["command"] == [runtime["checker"],name] and
         target["endpoint_audit"]["command"] == [runtime["compiler"],"-j1",
         "-DwarningAsError=true",str(original_out / prefix / "AuditTarget0.lean")] and
         local["full_type_audit"]["command"] == [runtime["compiler"],"-j1",
         "-DwarningAsError=true",str(original_out / pin["audit_source"])],
         "original strict/replay/imported/full-type commands")
    leaf = full["targets"][name]
    need(leaf == {"status":"ISOLATED_ACCEPTANCE",
        "verification_role":b["verification_role"],
        "new_mathematical_credit":bool(b["new_endpoints"]),
        "new_module_name":name in policy["new_mathematical_modules"],
        "new_endpoints":b["new_endpoints"],"retained_endpoints":b["retained_endpoints"],
        "source_sha256":pin["source_sha256"],"object_sha256":pin["object_sha256"],
        "endpoints":b["endpoints"],"axioms":pin["expected_axioms"],
        "full_type_audit_sha256":pin["audit_sha256"],"receipt":pin["local_receipt"],
        "receipt_sha256":r["files"][pin["local_receipt"]]["sha256"]},
        "exact completed leaf receipt and accounting")
    need(local["actions"] + [local["full_type_audit"]] == r["successful_actions"],
         "all four actions equal the authenticated original job records")
    return dict(leaf, receipt="nine_resume/original/" + leaf["receipt"])

def validate_contracts(records, original_policy, policy, old_leaves):
    r, full = policy["resume_nine"], records["execution.json"]
    origin = r["original"]
    need(records["policy.json"] == original_policy and
         full["source_commit"] == origin["source_commit"] and
         str(full["run_id"]) == str(origin["run_id"]) and full["run_attempt"] == 1 and
         full["policy_sha256"] == BASE_POLICY_SHA and
         full["status"] == "FAILED_INCOMPLETE" and full["active_target"] == FAILED_MODULE,
         "exact original ForkZero-success run and later ForkZeroNineNext failure")
    need(full["target_order"] == policy["target_order"] and
         full["completed_targets"] == list(MODULES) and
         full["completed_full_type_audits"] == list(MODULES) and
         full["reused_native_modules"] == list(MODULES[:8]) and
         full["fresh_native_modules"] == [FRESH_MODULE] and
         set(full["targets"]) == set(MODULES),
         "exact nine completed originals and no later acceptance")
    need(full["accepted_inputs"] == 323 and len(records["accepted_inputs.json"]) == 323 and
         full["accepted_provenance_counts"] == policy["expected_provenance_counts"] and
         full["original_completed_actions_reused"] == 32 and
         full["original_actions_repeated"] == 0 and
         full["canonical_full_gate_pass"] is False and
         full["native_ledger_entries_created"] is False and
         full["accepted_dependency_compilation"] is False and
         full["accepted_dependency_replay"] is False and full["p196_status"] == "UNDECIDED" and
         full["utility_sha256"] == policy["utility_sha256"] and
         full["new_mathematical_targets"] == policy["new_mathematical_modules"] and
         full["cumulative_source_successors"] == policy["cumulative_successor_modules"] and
         full["context_revalidation_targets"] == policy["context_revalidation_modules"],
         "original isolated scope and no successful-action replay")
    need(list(old_leaves) == list(MODULES[:8]), "exact prior-eight validated order")
    for name in MODULES[:8]:
        leaf = old_leaves[name]
        need(full["targets"][name] == leaf, "unchanged original contract: " + name)
        native_origin = (original_policy["resume_four"]["original"] if name in MODULES[:4]
                         else original_policy["resume_five"]["original"] if name == MIXED_MODULE
                         else original_policy["resume_six"]["original"] if name == MODULES[5]
                         else original_policy["resume_seven"]["original"] if name == MODULES[6]
                         else original_policy["resume_eight"]["original"])
        need(full["reused_contract_origins"][name] == {
            "source_commit":native_origin["source_commit"], "run_id":native_origin["run_id"],
            "receipt":leaf["receipt"], "receipt_sha256":leaf["receipt_sha256"]},
            "exact prior original action origin")
    mixed = dict(old_leaves[MIXED_MODULE]["reused_partial_phase_origin"],
        full_type_audit_source_commit=original_policy["resume_five"]["original"]["source_commit"],
        full_type_audit_run_id=original_policy["resume_five"]["original"]["run_id"])
    need(full["reused_mixed_phase_origins"] == {MIXED_MODULE:mixed},
         "NineRun three old phases and later full5 keep their distinct origins")
    leaves = dict(old_leaves)
    leaves[FRESH_MODULE] = fresh_contract(records, policy)
    return leaves

def validate_saved(root, out, policy, object_required=True):
    original_policy = predecessor_policy(root, policy)
    previous = previous_helper(root, original_policy)
    previous_policy = previous.predecessor_policy(root, original_policy)
    earlier = previous.previous_helper(root, previous_policy)
    earlier_policy = earlier.predecessor_policy(root, previous_policy)
    oldest = earlier.previous_helper(root, earlier_policy)
    oldest_policy = oldest.predecessor_policy(root, earlier_policy)
    initial = oldest.previous_helper(root, oldest_policy)
    initial_policy = initial.predecessor_policy(root, oldest_policy)
    partial, old, _ = initial.previous_helpers(root, initial_policy)
    r, pin = policy["resume_nine"], policy["resume_nine"]["target"]
    base, original = out / "nine_resume", out / "nine_resume/original"
    text, binary = fixed_members()
    need(len(text) == 24 and len(binary) == 2, "fixed one-new-plus-eight-original custody")
    exact_transport(r["transport"])
    validate_archive(base, r, text, binary)
    exported, origin = read_json(original / "receipt.json"), r["original"]
    need(exported["status"] == "EXACT_FAILED_RUN_OUTPUTS_EXTRACTED" and
         exported["source_commit"] == origin["source_commit"] and
         exported["run_id"] == origin["run_id"] and exported["job_id"] == origin["job_id"] and
         exported["artifact_id"] == origin["artifact_id"] and
         exported["artifact_sha256"] == origin["artifact_sha256"] and
         exported["artifact_bytes"] == origin["artifact_bytes"] and
         exported["Lean_invocations"] == 0 and exported["ledger_writes"] == 0 and
         exported["ref_updates"] == 0 and exported["new_acceptance_claimed"] is False,
         "exact original read-only exporter contract")
    need(len(exported["members"]) == 26 and
         all(x["member"].startswith("post36-stage1-isolated/") for x in exported["members"]),
         "exact original exporter member scope")
    observed = {x["member"].removeprefix("post36-stage1-isolated/"):
                {"bytes":x["bytes"], "sha256":x["sha256"]} for x in exported["members"]}
    need(observed == r["files"], "all exact original text, object and prior-eight carrier identities")
    old.check_api(read_json(original / "artifact.original.json"),
                  read_json(original / "run.original.json"),
                  read_json(original / "job.original.json"), origin)
    for kind in ("original", "transport"):
        old.check_api(read_json(base / ("api-" + kind + "-artifact.json")),
                      read_json(base / ("api-" + kind + "-run.json")),
                      read_json(base / ("api-" + kind + "-job.json")), r[kind])
    need(sha(original / "policy.json") == BASE_POLICY_SHA and
         (original / "accepted_inputs.json").read_bytes() ==
         (out / "accepted_inputs.json").read_bytes(),
         "exact original policy and same complete323 input map")
    intake = read_json(original / "intake.json")
    need(intake["status"] == "EXACT_ORIGINAL_INPUTS_PREPARED_NO_LEAN" and
         intake["source_commit"] == origin["source_commit"] and
         intake["policy_sha256"] == BASE_POLICY_SHA and intake["accepted_inputs"] == 323 and
         intake["full_type_assertions"] == 92 and intake["parsed_closure_count"] == 361 and
         intake["Lean_invocations"] == 0 and intake["canonical_full_gate_pass"] is False and
         intake["p196_status"] == "UNDECIDED",
         "original frozen38 dependency staging has no native acceptance credit")
    need(policy["program_sha256"][TRANSPORT_GUARD] == TRANSPORT_GUARD_SHA,
         "exact successful original transport program")
    guard = load_pinned(root, TRANSPORT_GUARD, TRANSPORT_GUARD_SHA,
                        "unchanged_original_forkzero_transport_guard")
    need(set(guard.MEMBERS) == text and set(guard.BINARY_MEMBERS) == binary and
         guard.SOURCE == origin["source_commit"] and guard.RUN == origin["run_id"] and
         guard.JOB == origin["job_id"] and guard.ARTIFACT == origin["artifact_id"] and
         guard.SIZE == origin["artifact_bytes"] and guard.ZIP_SHA == origin["artifact_sha256"] and
         guard.AUDIT_SHA == r["files"]["targets/09_AZeroForkZeroNineNext/strict-build-0.log"]["sha256"],
         "same executed original exporter and fixed failed diagnostic")
    old_leaves = previous.validate_saved(root, out, original_policy, object_required=False)
    records = {name:read_json(original / name) for name in text if name.endswith(".json")}
    leaves = validate_contracts(records, original_policy, policy, old_leaves)
    prior_stage = previous.stage_record(original_policy, old_leaves)
    prior_stage["source_commit"], prior_stage["policy_sha256"] = origin["source_commit"], BASE_POLICY_SHA
    need(records["eight_resume/receipt.json"] == prior_stage,
         "original run restored all eight exact contracts without repeated actions")
    binding = policy["targets"][FRESH_MODULE]
    source, audit = out / "payload" / binding["source"], out / pin["audit_source"]
    need(source.is_file() and not source.is_symlink() and
         source.read_bytes() == (original / pin["source_member"]).read_bytes() and
         sha(root / binding["source_file"]) == sha(source) == pin["source_sha256"] and
         audit.is_file() and not audit.is_symlink() and
         audit.read_bytes() == (original / pin["audit_source"]).read_bytes() and
         sha(root / binding["audit_file"]) == sha(audit) == pin["audit_sha256"],
         "same original ForkZero source and complete full3 audit")
    utility = load_pinned(root, policy["utility_path"], policy["utility_sha256"],
                          "unchanged_original_full3_axiom_parser")
    need(utility.audit_axioms((original / pin["audit_log"]).read_text(),
                              binding["endpoints"]) == pin["expected_axioms"],
         "three successful original complete-type axiom prints")
    obj = original / pin["object_member"]
    need(obj.is_file() and not obj.is_symlink() and
         obj.stat().st_size == pin["object_bytes"] and sha(obj) == pin["object_sha256"],
         "original ForkZero object authenticated before any copy")
    if object_required:
        for name in MODULES:
            obj = out / "payload" / policy["targets"][name]["object"]
            need(obj.is_file() and not obj.is_symlink() and sha(obj) == leaves[name]["object_sha256"],
                 "same restored original object: " + name)
    return leaves

def stage_record(policy, leaves):
    r = policy["resume_nine"]
    return {"status":"ORIGINAL_NINE_COMPLETE_CONTRACTS_STAGED_NO_LEAN",
        "source_commit":os.environ["GITHUB_SHA"], "policy_sha256":os.environ["PINS_SHA256"],
        "modules":list(MODULES), "bindings":{name:{
            "source_sha256":leaves[name]["source_sha256"],
            "object_sha256":leaves[name]["object_sha256"],
            "audit_sha256":leaves[name]["full_type_audit_sha256"],
            "original_receipt_sha256":leaves[name]["receipt_sha256"]} for name in MODULES},
        "original_run":r["original"]["run_id"], "transport_run":r["transport"]["run_id"],
        "first_four_original_run":policy["resume_four"]["original"]["run_id"],
        "mixed_phase_origin":leaves[MIXED_MODULE]["reused_partial_phase_origin"],
        "mixed_full_audit_origin":{
            "source_commit":policy["resume_five"]["original"]["source_commit"],
            "run_id":policy["resume_five"]["original"]["run_id"],
            "job_id":policy["resume_five"]["original"]["job_id"],
            "local_receipt_sha256":leaves[MIXED_MODULE]["receipt_sha256"],
            "action":policy["resume_five"]["full_type_audit_action"]},
        "current_accepted_dependency_count":323, "original_complete_contracts":9,
        "original_full_assertions":24, "original_completed_actions":36,
        "original_whole_gate_status":"FAILED_INCOMPLETE",
        "native_phases_repeated":False, "full_type_audits_repeated":False,
        "Lean_invocations":0, "ledger_writes":0, "traces_created":False,
        "new_mathematical_acceptance_claimed":False}

def validate_staged(root, out, policy):
    leaves = validate_saved(root, out, policy)
    need(read_json(out / "nine_resume/receipt.json") == stage_record(policy, leaves),
         "exact current nine-contract original-only staging")
    return leaves

def fixed_inputs(root, out):
    original = read_json(root / BASE_POLICY)
    previous = previous_helper(root, original)
    paths = [p for p in (out / "nine_resume").rglob("*") if p.is_file()]
    return {**previous.fixed_inputs(root, out),
            root / BASE_POLICY:BASE_POLICY_SHA,
            root / TRANSPORT_GUARD:TRANSPORT_GUARD_SHA,
            **{p:sha(p) for p in paths}}

def exact_transport(cfg):
    need(cfg == EXACT_TRANSPORT and cfg["artifact_bytes"] == 4334408,
         "only the exact named ForkZero original transport exceeds the prior compact bound")

def restore_previous(reader, previous, earlier, oldest, initial, partial, old, out,
                     original_policy, previous_policy, earlier_policy, oldest_policy,
                     initial_policy):
    base, cfg = out / "eight_resume", original_policy["resume_eight"]
    need(not base.exists(), "fresh retained eight-original layer")
    previous.exact_transport(cfg["transport"])
    base.mkdir()
    previous.fetch_api(reader, old, base, cfg, original_policy["repository"])
    archive = base / "original-outputs.zip"
    copy_original(out / "nine_resume/original/eight_resume/original-outputs.zip", archive,
                  cfg["transport"]["artifact_sha256"], cfg["transport"]["artifact_bytes"])
    text, binary = previous.fixed_members()
    need(set(cfg["files"]) == text | binary, "unchanged original-eight parser membership")
    previous.unpack_fixed(archive, base / "original", text, binary)
    previous.restore_previous(reader, earlier, oldest, initial, partial, old, out,
                              previous_policy, earlier_policy, oldest_policy, initial_policy)

def restore_nine(root, out, policy, original_policy, previous, previous_policy,
                 earlier, earlier_policy, oldest, oldest_policy, initial, initial_policy,
                 partial, old):
    reader = load_pinned(root, old.READER, old.READER_SHA, "unchanged_nine_originals_reader")
    base, r = out / "nine_resume", policy["resume_nine"]
    need(not base.exists(), "fresh nine-original custody directory")
    base.mkdir()
    cfg = r["transport"]
    exact_transport(cfg)
    fetch_api(reader, old, base, r, policy["repository"])
    raw = reader.get("https://api.github.com/repos/" + policy["repository"] +
                     "/actions/artifacts/" + str(cfg["artifact_id"]) + "/zip")
    need(len(raw) == 4334408 and len(raw) == cfg["artifact_bytes"] and
         hashlib.sha256(raw).hexdigest() == cfg["artifact_sha256"],
         "one exact named original ForkZero carrier")
    archive = base / "original-outputs.zip"
    with archive.open("xb") as stream:
        stream.write(raw)
    del raw
    text, binary = fixed_members()
    unpack_fixed(archive, base / "original", text, binary)
    restore_previous(reader, previous, earlier, oldest, initial, partial, old, out,
                     original_policy, previous_policy, earlier_policy, oldest_policy,
                     initial_policy)
    leaves = validate_saved(root, out, policy, object_required=False)
    for name in MODULES:
        if name == FRESH_MODULE:
            pin = r["target"]
            source = base / "original" / pin["object_member"]
        elif name == previous.FRESH_MODULE:
            pin = original_policy["resume_eight"]["target"]
            source = out / "eight_resume/original" / pin["object_member"]
        elif name == earlier.FRESH_MODULE:
            pin = original_policy["resume_seven"]["target"]
            source = out / "seven_resume/original" / pin["object_member"]
        elif name == oldest.FRESH_MODULE:
            pin = original_policy["resume_six"]["target"]
            source = out / "six_resume/original" / pin["object_member"]
        elif name == MIXED_MODULE:
            pin = original_policy["resume_five"]["target"]
            source = out / "five_resume/original" / pin["object_member"]
        else:
            pin = original_policy["resume_four"]["targets"][name]
            source = out / "complete_resume/original" / pin["object_member"]
        need(pin["object_sha256"] == leaves[name]["object_sha256"],
             "original contract binding before object copy")
        copy_original(source, out / "payload" / policy["targets"][name]["object"],
                      pin["object_sha256"], pin["object_bytes"])
    record = stage_record(policy, leaves)
    with (base / "receipt.json").open("x") as stream:
        stream.write(json.dumps(record, indent=2, sort_keys=True) + "\n")
    validate_staged(root, out, policy)
    print(json.dumps(record, sort_keys=True), flush=True)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--policy", required=True)
    parser.add_argument("--out", required=True)
    args = parser.parse_args()
    root, out = Path.cwd().resolve(), Path(args.out).resolve()
    policy_path = Path(args.policy).resolve()
    policy = read_json(policy_path)
    need(os.environ["GITHUB_REPOSITORY"] == policy["repository"] and
         os.environ["GITHUB_REF_NAME"] == policy["branch"] and
         os.environ["GITHUB_RUN_ATTEMPT"] == "1" and
         subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip() ==
             os.environ["GITHUB_SHA"], "exact current workflow")
    need(out.is_relative_to(Path(os.environ["RUNNER_TEMP"]).resolve()) and
         not out.is_relative_to(root), "isolated original-contract root")
    need(sha(policy_path) == os.environ["PINS_SHA256"] == sha(out / "policy.json"),
         "frozen current policy")
    intake = read_json(out / "intake.json")
    need(intake["status"] == "EXACT_ORIGINAL_INPUTS_PREPARED_NO_LEAN" and
         intake["source_commit"] == os.environ["GITHUB_SHA"] and
         intake["policy_sha256"] == os.environ["PINS_SHA256"],
         "current original dependency intake completed")
    need(sha(Path(__file__)) == policy["program_sha256"][CONTROL + "/resume_nine.py"],
         "pinned completed-nine staging program")
    original_policy = predecessor_policy(root, policy)
    previous = previous_helper(root, original_policy)
    previous_policy = previous.predecessor_policy(root, original_policy)
    earlier = previous.previous_helper(root, previous_policy)
    earlier_policy = earlier.predecessor_policy(root, previous_policy)
    oldest = earlier.previous_helper(root, earlier_policy)
    oldest_policy = oldest.predecessor_policy(root, earlier_policy)
    initial = oldest.previous_helper(root, oldest_policy)
    initial_policy = initial.predecessor_policy(root, oldest_policy)
    partial, old, _ = initial.previous_helpers(root, initial_policy)
    restore_nine(root, out, policy, original_policy, previous, previous_policy,
                 earlier, earlier_policy, oldest, oldest_policy, initial, initial_policy,
                 partial, old)

if __name__ == "__main__":
    main()

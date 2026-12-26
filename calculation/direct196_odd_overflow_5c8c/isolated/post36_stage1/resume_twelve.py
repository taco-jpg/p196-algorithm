#!/usr/bin/env python3
"""Restore twelve complete original contracts without repeating any proof action."""
import argparse, copy, hashlib, importlib.util, json, os, shutil, subprocess, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1"
BASE_POLICY = "calculation/direct196_odd_overflow_5c8c/verification/post36_stage1_gate12_completed_original/policy.json"
BASE_POLICY_SHA = "314d10f15238bf3a30a80fe081cd25558c1f0b4ac45ff41662980831bce938eb"
PREVIOUS_HELPER_SHA = "b4074c018efda04451bdf7f5ae983c779d074e9e32937b2599e9a0a1f403e758"
TRANSPORT_GUARD = CONTROL + "/extract_gate12_outputs.py"
TRANSPORT_GUARD_SHA = "5c7731c4c4a75f7a6db48bb82c34e2fea7e00108fb189de3697e98fbb93ff599"
MIXED_MODULE = "P196.Direct196Overflow.AZeroZeroOneNineRun"
FRESH_MODULES = tuple(json.loads("[\"P196.Direct196Overflow.AZeroForkNineHighNext\"]"))
FRESH_MODULE = FRESH_MODULES[0]
FAILED_MODULE = "P196.Direct196Overflow.AZeroForkNineLowNext"
MODULES = tuple(json.loads("[\"P196.Direct196Overflow.AZeroZeroOneNineExit\",\"P196.Direct196Overflow.AZeroZeroOneNineBalance\",\"P196.Direct196Overflow.AZeroZeroOneNineTail\",\"P196.Direct196Overflow.AZeroZeroOneFullExit\",\"P196.Direct196Overflow.AZeroZeroOneNineRun\",\"P196.Direct196Overflow.AZeroFourteenNineForced\",\"P196.Direct196Overflow.AZeroFourteenNineForkFour\",\"P196.Direct196Overflow.AZeroFourteenNineForkNext\",\"P196.Direct196Overflow.AZeroFourteenNineForkZero\",\"P196.Direct196Overflow.AZeroForkZeroNineNext\",\"P196.Direct196Overflow.AZeroHighZeroUpperChain\",\"P196.Direct196Overflow.AZeroForkNineHighNext\"]"))
NODE = "targets/11_AZeroForkNineHighNext/"
META = ("artifact.original.json", "run.original.json", "job.original.json", "receipt.json")
SOURCE_REPAIRS = tuple(json.loads("[[\"P196.Direct196Overflow.AZeroForkNineLowNext\",\"982ac9776db6bd018157529df0dbab34ddfdf96324cfe43be0a5c0353e166137\",\"21e5ae89b383e9631d4e931fbe8dd9fd08b26233ee7df8e2c0fb5d1787556387\"]]"))
PROGRAM_INVERSE = {
    CONTROL + "/run.py": "7df33bf9edbfeb2f21922a1223a087b8c950514d3c544498b4af1c04c1424829",
    CONTROL + "/test_resume_eleven.py": "a52c92500ab943b285656e528abff312c0f10619c0a1934e27983f31a80fafc6",
    CONTROL + "/test_temporary_ci.py": "35372dc46ac96f2b9a2223c74cf135e95b97877af2f7a87845df95c52376c5f8",
}
ADDED_PROGRAMS = {CONTROL + "/resume_twelve.py", CONTROL + "/test_resume_twelve.py",
    TRANSPORT_GUARD, CONTROL + "/common_resume12.py", CONTROL + "/prepare_resume12.py",
    CONTROL + "/prepare_original314_resume12.py"}
TEXT_MEMBERS = set(json.loads("[\"targets/12_AZeroForkNineLowNext/strict-build-0.log\",\"execution.json\",\"accepted_inputs.json\",\"policy.json\",\"intake.json\",\"accepted_input_origin_receipt.json\",\"runtime.json\",\"original_post17/original_pins.json\",\"parsed_imports.json\",\"completed36/staging_receipt.json\",\"full_high_original/receipt.json\",\"eleven_resume/receipt.json\",\"targets/11_AZeroForkNineHighNext/execution.json\",\"targets/11_AZeroForkNineHighNext/target-0.json\",\"targets/11_AZeroForkNineHighNext/strict-build-0.log\",\"targets/11_AZeroForkNineHighNext/official-same-object-replay-0.log\",\"targets/11_AZeroForkNineHighNext/audit-imported-endpoints-0.log\",\"targets/11_AZeroForkNineHighNext/AuditTarget0.lean\",\"targets/11_AZeroForkNineHighNext/explicit-full-type-and-axiom-audit.log\",\"audits/AZeroForkNineHighNext.lean\",\"payload/sources/P196/Direct196Overflow/AZeroForkNineHighNext.lean\",\"targets/12_AZeroForkNineLowNext/execution.json\",\"audits/AZeroForkNineLowNext.lean\",\"payload/sources/P196/Direct196Overflow/AZeroForkNineLowNext.lean\"]"))
BINARY_MEMBERS = set(json.loads("[\"payload/lib/P196/Direct196Overflow/AZeroForkNineHighNext.olean\",\"eleven_resume/original-outputs.zip\"]"))
EXACT_TRANSPORT = json.loads("{\"source_commit\":\"1367fc838ef6df33e4eeb033ac0da72e730bb712\",\"run_id\":51926308235,\"job_id\":160544980273,\"run_attempt\":1,\"conclusion\":\"success\",\"artifact_id\":17903114033,\"artifact_name\":\"post36-stage1-gate12-original-outputs-51926308235\",\"artifact_bytes\":6415161,\"artifact_sha256\":\"227c649da0fcd2a47543149a3d4c63a95d1d74086b0dd9ce2ef9910be4a1d6b1\"}")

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
         "exact original103531 policy bytes")
    original = read_json(path)
    current = copy.deepcopy(policy)
    descriptor = current.pop("resume_twelve")
    need(current["branch"] == "ci/direct196-resume12-404c1512-5c8c105226cc" and
         original["branch"] == "ci/direct196-resume11-5b5214b7-5c8c105226cc",
         "exact reserved temporary ref and unchanged predecessor branch")
    current["branch"] = original["branch"]
    need(descriptor["modules"] == list(MODULES) and
         descriptor["previous_policy_file"] == BASE_POLICY and
         descriptor["previous_policy_sha256"] == BASE_POLICY_SHA,
         "exact twelve-original policy descriptor")
    need(set(current["program_sha256"]) == set(original["program_sha256"]) | ADDED_PROGRAMS and
         not ADDED_PROGRAMS.intersection(original["program_sha256"]),
         "only six additional pinned programs")
    for name in ADDED_PROGRAMS:
        del current["program_sha256"][name]
    for name, wanted in PROGRAM_INVERSE.items():
        need(original["program_sha256"][name] == wanted, "exact predecessor program")
        current["program_sha256"][name] = wanted
    for name, before, after in SOURCE_REPAIRS:
        need(original["targets"][name]["source_sha256"] == before and
             current["targets"][name]["source_sha256"] == after,
             "only reviewed observed LowNext source repair")
        current["targets"][name]["source_sha256"] = before
    need(current == original, "complete semantic inverse to exact original103531 policy")
    need(policy["target_order"][:12] == list(MODULES) and
         policy["target_order"][11:12] == list(FRESH_MODULES) and
         len(policy["target_order"]) == 38 and policy["scope"]["accepted_inputs"] == 323 and
         sum(len(names) for names in policy["input_modules"].values()) == 323,
         "same twelve originals within frozen38/323")
    return original

def previous_helper(root, original):
    need(original["program_sha256"][CONTROL + "/resume_eleven.py"] ==
         PREVIOUS_HELPER_SHA, "unchanged original-eleven validator")
    previous = load_pinned(root, CONTROL + "/resume_eleven.py", PREVIOUS_HELPER_SHA,
                           "unchanged_original_eleven_validator")
    need(list(previous.MODULES) == list(MODULES[:11]) and
         previous.MIXED_MODULE == MIXED_MODULE, "exact prior eleven contract order")
    return previous

def fixed_members():
    return set(TEXT_MEMBERS), set(BINARY_MEMBERS)

def fresh_contract(records, policy, name, index):
    r = policy["resume_twelve"]
    need(name in FRESH_MODULES and MODULES[index] == name, "fixed original target index")
    full, runtime = records["execution.json"], records["runtime.json"]
    need(runtime["status"] == "passed" and
         runtime["compiler_sha256"] == policy["runtime"]["compiler_sha256"] and
         runtime["checker_sha256"] == policy["runtime"]["checker_sha256"],
         "same original compiler and official checker")
    b, pin = policy["targets"][name], r["targets"][name]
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
    need(local["actions"] + [local["full_type_audit"]] == r["successful_actions"][name],
         "all four actions equal the authenticated original job records")
    return dict(leaf, receipt="twelve_resume/original/" + leaf["receipt"])

def validate_contracts(records, original_policy, policy, old_leaves):
    r, full = policy["resume_twelve"], records["execution.json"]
    origin = r["original"]
    need(records["policy.json"] == original_policy and
         full["source_commit"] == origin["source_commit"] and
         str(full["run_id"]) == str(origin["run_id"]) and full["run_attempt"] == 1 and
         full["policy_sha256"] == BASE_POLICY_SHA and
         full["status"] == "FAILED_INCOMPLETE" and full["active_target"] == FAILED_MODULE,
         "exact original one-success run and later LowNext failure")
    need(full["target_order"] == policy["target_order"] and
         full["completed_targets"] == list(MODULES) and
         full["completed_full_type_audits"] == list(MODULES) and
         full["reused_native_modules"] == list(MODULES[:11]) and
         full["fresh_native_modules"] == list(FRESH_MODULES) and
         set(full["targets"]) == set(MODULES),
         "exact twelve completed originals and no later acceptance")
    need(full["accepted_inputs"] == 323 and len(records["accepted_inputs.json"]) == 323 and
         full["accepted_provenance_counts"] == policy["expected_provenance_counts"] and
         full["original_completed_actions_reused"] == 44 and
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
    need(list(old_leaves) == list(MODULES[:11]), "exact prior-eleven validated order")
    for name in MODULES[:11]:
        leaf = old_leaves[name]
        need(full["targets"][name] == leaf, "unchanged original contract: " + name)
        native_origin = (original_policy["resume_four"]["original"] if name in MODULES[:4]
                         else original_policy["resume_five"]["original"] if name == MIXED_MODULE
                         else original_policy["resume_six"]["original"] if name == MODULES[5]
                         else original_policy["resume_seven"]["original"] if name == MODULES[6]
                         else original_policy["resume_eight"]["original"] if name == MODULES[7]
                         else original_policy["resume_nine"]["original"] if name == MODULES[8]
                         else original_policy["resume_eleven"]["original"])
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
    for index, name in enumerate(FRESH_MODULES, 11):
        leaves[name] = fresh_contract(records, policy, name, index)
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
    foundation = initial.previous_helper(root, initial_policy)
    foundation_policy = foundation.predecessor_policy(root, initial_policy)
    anchor = foundation.previous_helper(root, foundation_policy)
    anchor_policy = anchor.predecessor_policy(root, foundation_policy)
    partial, old, _ = anchor.previous_helpers(root, anchor_policy)
    r = policy["resume_twelve"]
    base, original = out / "twelve_resume", out / "twelve_resume/original"
    text, binary = fixed_members()
    need(len(text) == 24 and len(binary) == 2, "fixed one-new-plus-eleven-original custody")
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
    need(observed == r["files"], "all exact original text, object and prior-eleven carrier identities")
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
                        "unchanged_original_high_next_transport_guard")
    need(set(guard.MEMBERS) == text and set(guard.BINARY_MEMBERS) == binary and
         guard.SOURCE == origin["source_commit"] and guard.RUN == origin["run_id"] and
         guard.JOB == origin["job_id"] and guard.ARTIFACT == origin["artifact_id"] and
         guard.SIZE == origin["artifact_bytes"] and guard.ZIP_SHA == origin["artifact_sha256"] and
         guard.AUDIT_SHA == r["files"]["targets/12_AZeroForkNineLowNext/strict-build-0.log"]["sha256"],
         "same executed original exporter and fixed failed diagnostic")
    old_leaves = previous.validate_saved(root, out, original_policy, object_required=False)
    records = {name:read_json(original / name) for name in text if name.endswith(".json")}
    leaves = validate_contracts(records, original_policy, policy, old_leaves)
    prior_stage = previous.stage_record(original_policy, old_leaves)
    prior_stage["source_commit"], prior_stage["policy_sha256"] = origin["source_commit"], BASE_POLICY_SHA
    need(records["eleven_resume/receipt.json"] == prior_stage,
         "original run restored all eleven exact contracts without repeated actions")
    utility = load_pinned(root, policy["utility_path"], policy["utility_sha256"],
                          "unchanged_original_full_type_axiom_parser")
    for name in FRESH_MODULES:
        binding, pin = policy["targets"][name], r["targets"][name]
        source, audit = out / "payload" / binding["source"], out / pin["audit_source"]
        need(source.is_file() and not source.is_symlink() and
             source.read_bytes() == (original / pin["source_member"]).read_bytes() and
             sha(root / binding["source_file"]) == sha(source) == pin["source_sha256"] and
             audit.is_file() and not audit.is_symlink() and
             audit.read_bytes() == (original / pin["audit_source"]).read_bytes() and
             sha(root / binding["audit_file"]) == sha(audit) == pin["audit_sha256"],
             "same original source and complete full2 audit: " + name)
        need(utility.audit_axioms((original / pin["audit_log"]).read_text(),
                                  binding["endpoints"]) == pin["expected_axioms"],
             "successful original complete-type axiom prints: " + name)
        obj = original / pin["object_member"]
        need(obj.is_file() and not obj.is_symlink() and
             obj.stat().st_size == pin["object_bytes"] and sha(obj) == pin["object_sha256"],
             "original object authenticated before any copy: " + name)
    if object_required:
        for name in MODULES:
            obj = out / "payload" / policy["targets"][name]["object"]
            need(obj.is_file() and not obj.is_symlink() and sha(obj) == leaves[name]["object_sha256"],
                 "same restored original object: " + name)
    return leaves

def stage_record(policy, leaves):
    r = policy["resume_twelve"]
    return {"status":"ORIGINAL_TWELVE_COMPLETE_CONTRACTS_STAGED_NO_LEAN",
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
        "current_accepted_dependency_count":323, "original_complete_contracts":12,
        "original_full_assertions":30, "original_completed_actions":48,
        "original_whole_gate_status":"FAILED_INCOMPLETE",
        "native_phases_repeated":False, "full_type_audits_repeated":False,
        "Lean_invocations":0, "ledger_writes":0, "traces_created":False,
        "new_mathematical_acceptance_claimed":False}

def validate_staged(root, out, policy):
    leaves = validate_saved(root, out, policy)
    need(read_json(out / "twelve_resume/receipt.json") == stage_record(policy, leaves),
         "exact current twelve-contract original-only staging")
    return leaves

def fixed_inputs(root, out):
    original = read_json(root / BASE_POLICY)
    previous = previous_helper(root, original)
    paths = [p for p in (out / "twelve_resume").rglob("*") if p.is_file()]
    return {**previous.fixed_inputs(root, out),
            root / BASE_POLICY:BASE_POLICY_SHA,
            root / TRANSPORT_GUARD:TRANSPORT_GUARD_SHA,
            **{p:sha(p) for p in paths}}

def exact_transport(cfg):
    need(cfg == EXACT_TRANSPORT and cfg["artifact_bytes"] == 6415161,
         "only the exact named HighNext original transport exceeds the prior compact bound")

def restore_previous(reader, previous, earlier, oldest, initial, foundation, anchor, partial, old, out,
                     original_policy, previous_policy, earlier_policy, oldest_policy,
                     initial_policy, foundation_policy, anchor_policy):
    base, cfg = out / "eleven_resume", original_policy["resume_eleven"]
    need(not base.exists(), "fresh retained eleven-original layer")
    previous.exact_transport(cfg["transport"])
    base.mkdir()
    previous.fetch_api(reader, old, base, cfg, original_policy["repository"])
    archive = base / "original-outputs.zip"
    copy_original(out / "twelve_resume/original/eleven_resume/original-outputs.zip", archive,
                  cfg["transport"]["artifact_sha256"], cfg["transport"]["artifact_bytes"])
    text, binary = previous.fixed_members()
    need(set(cfg["files"]) == text | binary, "unchanged original-eleven parser membership")
    previous.unpack_fixed(archive, base / "original", text, binary)
    previous.restore_previous(reader, earlier, oldest, initial, foundation, anchor, partial, old, out,
                              previous_policy, earlier_policy, oldest_policy, initial_policy,
                              foundation_policy, anchor_policy)

def restore_twelve(root, out, policy, original_policy, previous, previous_policy,
                 earlier, earlier_policy, oldest, oldest_policy, initial, initial_policy,
                 foundation, foundation_policy, anchor, anchor_policy, partial, old):
    reader = load_pinned(root, old.READER, old.READER_SHA, "unchanged_twelve_originals_reader")
    base, r = out / "twelve_resume", policy["resume_twelve"]
    need(not base.exists(), "fresh twelve-original custody directory")
    base.mkdir()
    cfg = r["transport"]
    exact_transport(cfg)
    fetch_api(reader, old, base, r, policy["repository"])
    raw = reader.get("https://api.github.com/repos/" + policy["repository"] +
                     "/actions/artifacts/" + str(cfg["artifact_id"]) + "/zip")
    need(len(raw) == 6415161 and len(raw) == cfg["artifact_bytes"] and
         hashlib.sha256(raw).hexdigest() == cfg["artifact_sha256"],
         "one exact named original HighNext carrier")
    archive = base / "original-outputs.zip"
    with archive.open("xb") as stream:
        stream.write(raw)
    del raw
    text, binary = fixed_members()
    unpack_fixed(archive, base / "original", text, binary)
    restore_previous(reader, previous, earlier, oldest, initial, foundation, anchor, partial, old, out,
                     original_policy, previous_policy, earlier_policy, oldest_policy,
                     initial_policy, foundation_policy, anchor_policy)
    leaves = validate_saved(root, out, policy, object_required=False)
    for name in MODULES:
        if name in FRESH_MODULES:
            pin = r["targets"][name]
            source = base / "original" / pin["object_member"]
        elif name in previous.FRESH_MODULES:
            pin = original_policy["resume_eleven"]["targets"][name]
            source = out / "eleven_resume/original" / pin["object_member"]
        elif name == earlier.FRESH_MODULE:
            pin = original_policy["resume_nine"]["target"]
            source = out / "nine_resume/original" / pin["object_member"]
        elif name == oldest.FRESH_MODULE:
            pin = original_policy["resume_eight"]["target"]
            source = out / "eight_resume/original" / pin["object_member"]
        elif name == initial.FRESH_MODULE:
            pin = original_policy["resume_seven"]["target"]
            source = out / "seven_resume/original" / pin["object_member"]
        elif name == foundation.FRESH_MODULE:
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
    need(sha(Path(__file__)) == policy["program_sha256"][CONTROL + "/resume_twelve.py"],
         "pinned completed-twelve staging program")
    original_policy = predecessor_policy(root, policy)
    previous = previous_helper(root, original_policy)
    previous_policy = previous.predecessor_policy(root, original_policy)
    earlier = previous.previous_helper(root, previous_policy)
    earlier_policy = earlier.predecessor_policy(root, previous_policy)
    oldest = earlier.previous_helper(root, earlier_policy)
    oldest_policy = oldest.predecessor_policy(root, earlier_policy)
    initial = oldest.previous_helper(root, oldest_policy)
    initial_policy = initial.predecessor_policy(root, oldest_policy)
    foundation = initial.previous_helper(root, initial_policy)
    foundation_policy = foundation.predecessor_policy(root, initial_policy)
    anchor = foundation.previous_helper(root, foundation_policy)
    anchor_policy = anchor.predecessor_policy(root, foundation_policy)
    partial, old, _ = anchor.previous_helpers(root, anchor_policy)
    restore_twelve(root, out, policy, original_policy, previous, previous_policy,
                   earlier, earlier_policy, oldest, oldest_policy, initial, initial_policy,
                   foundation, foundation_policy, anchor, anchor_policy, partial, old)

if __name__ == "__main__":
    main()

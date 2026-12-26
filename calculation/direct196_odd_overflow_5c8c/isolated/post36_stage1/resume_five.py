#!/usr/bin/env python3
"""Restore five complete original contracts, including one mixed-origin contract; no Lean."""
import argparse, copy, hashlib, importlib.util, json, os, shutil, subprocess, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1"
BASE_POLICY = "calculation/direct196_odd_overflow_5c8c/verification/post36_stage1_gate5/policy.original.json"
BASE_POLICY_SHA = "6feb7361e6ee3e53ffea2508bf03cf55e66d85c9dbbfeb8b5ff246f46b30a870"
PARTIAL_HELPER_SHA = "c61c0a0f4887955c18720e98d40d78c69ec89d5d3c3cf7727747faf4f29de7ff"
TRANSPORT_GUARD = CONTROL + "/extract_gate5_outputs.py"
TRANSPORT_GUARD_SHA = "5b1dbe77ba6cc0d9b8fad2cf8fefded669d41111ab5b2f96a98e0ba7ad52a00e"
MIXED_MODULE = "P196.Direct196Overflow.AZeroZeroOneNineRun"
FAILED_MODULE = "P196.Direct196Overflow.AZeroFourteenNineForced"
MODULES = (
    "P196.Direct196Overflow.AZeroZeroOneNineExit",
    "P196.Direct196Overflow.AZeroZeroOneNineBalance",
    "P196.Direct196Overflow.AZeroZeroOneNineTail",
    "P196.Direct196Overflow.AZeroZeroOneFullExit",
    MIXED_MODULE,
)
NODE = "targets/04_AZeroZeroOneNineRun/"
META = ("artifact.original.json", "run.original.json", "job.original.json", "receipt.json")
SOURCE_REPAIR = (
    FAILED_MODULE,
    "c35b018565fea32aabb4d3db9204e75b9eb2cea1a69021e76e97704c254480e6",
    "a79becd2d32648090a4259093ccab7b1d6323b07e591df8bd482807a0f0d4282",
)
PROGRAM_INVERSE = {
    CONTROL + "/run.py": "a9807d2b80ad0d3f1c337a8b3768d3491e1f8e8819a3b494649482ab05b46036",
    CONTROL + "/test_resume_nine_run_partial.py": "4db0f4bbbd726921e16ed66031bcd19b87b5dec3d75c04d2bb754c19b76eec85",
}
ADDED_PROGRAMS = {CONTROL + "/resume_five.py", CONTROL + "/test_resume_five.py", TRANSPORT_GUARD}
TEXT_MEMBERS = set(json.loads("[\"targets/05_AZeroFourteenNineForced/strict-build-0.log\",\"execution.json\",\"accepted_inputs.json\",\"policy.json\",\"intake.json\",\"accepted_input_origin_receipt.json\",\"runtime.json\",\"original_post17/original_pins.json\",\"parsed_imports.json\",\"completed36/staging_receipt.json\",\"full_high_original/receipt.json\",\"complete_resume/receipt.json\",\"partial_resume/receipt.json\",\"targets/04_AZeroZeroOneNineRun/execution.json\",\"targets/04_AZeroZeroOneNineRun/target-0.json\",\"targets/04_AZeroZeroOneNineRun/strict-build-0.log\",\"targets/04_AZeroZeroOneNineRun/official-same-object-replay-0.log\",\"targets/04_AZeroZeroOneNineRun/audit-imported-endpoints-0.log\",\"targets/04_AZeroZeroOneNineRun/AuditTarget0.lean\",\"targets/04_AZeroZeroOneNineRun/explicit-full-type-and-axiom-audit.log\",\"audits/AZeroZeroOneNineRun.lean\",\"payload/sources/P196/Direct196Overflow/AZeroZeroOneNineRun.lean\",\"targets/05_AZeroFourteenNineForced/execution.json\",\"audits/AZeroFourteenNineForced.lean\",\"payload/sources/P196/Direct196Overflow/AZeroFourteenNineForced.lean\"]"))
BINARY_MEMBERS = set(json.loads("[\"payload/lib/P196/Direct196Overflow/AZeroZeroOneNineRun.olean\",\"complete_resume/original-outputs.zip\",\"partial_resume/original-outputs.zip\"]"))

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

def predecessor_policy(root, policy):
    path = root / BASE_POLICY
    need(path.is_file() and not path.is_symlink() and sha(path) == BASE_POLICY_SHA,
         "exact original 74cab policy bytes")
    original = read_json(path)
    current = copy.deepcopy(policy)
    descriptor = current.pop("resume_five")
    need(descriptor["modules"] == list(MODULES) and
         descriptor["previous_policy_file"] == BASE_POLICY and
         descriptor["previous_policy_sha256"] == BASE_POLICY_SHA,
         "exact five-original policy descriptor")
    need(set(current["program_sha256"]) == set(original["program_sha256"]) | ADDED_PROGRAMS and
         not ADDED_PROGRAMS.intersection(original["program_sha256"]),
         "only three additional pinned programs")
    for name in ADDED_PROGRAMS:
        del current["program_sha256"][name]
    for name, wanted in PROGRAM_INVERSE.items():
        need(original["program_sha256"][name] == wanted, "exact predecessor program")
        current["program_sha256"][name] = wanted
    name, before, after = SOURCE_REPAIR
    need(original["targets"][name]["source_sha256"] == before and
         current["targets"][name]["source_sha256"] == after,
         "only the reviewed pending Forced source repair")
    current["targets"][name]["source_sha256"] = before
    need(current == original, "complete semantic inverse to exact original 74cab policy")
    need(policy["target_order"][:5] == list(MODULES) and
         len(policy["target_order"]) == 38 and policy["scope"]["accepted_inputs"] == 323 and
         sum(len(names) for names in policy["input_modules"].values()) == 323,
         "same five originals within frozen38/323")
    return original

def previous_helpers(root, original):
    need(original["program_sha256"][CONTROL + "/resume_nine_run_partial.py"] ==
         PARTIAL_HELPER_SHA, "unchanged original three-phase validator")
    partial = load_pinned(root, CONTROL + "/resume_nine_run_partial.py",
                          PARTIAL_HELPER_SHA, "unchanged_original_partial_validator")
    old = partial.old_helper(root, original)
    old_policy = partial.predecessor_policy(root, original)
    return partial, old, old_policy

def fixed_members():
    return set(TEXT_MEMBERS), set(BINARY_MEMBERS)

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


def validate_contracts(records, original_policy, policy, old_leaves, original_native):
    r, full = policy["resume_five"], records["execution.json"]
    origin = r["original"]
    local, native = records[NODE + "execution.json"], records[NODE + "target-0.json"]
    binding, pin = policy["targets"][MIXED_MODULE], r["target"]
    previous = original_policy["resume_nine_run_partial"]
    need(records["policy.json"] == original_policy and
         full["source_commit"] == origin["source_commit"] and
         str(full["run_id"]) == str(origin["run_id"]) and full["run_attempt"] == 1 and
         full["policy_sha256"] == BASE_POLICY_SHA and
         full["status"] == "FAILED_INCOMPLETE" and full["active_target"] == FAILED_MODULE,
         "exact original mixed-origin run and incomplete whole gate")
    need(full["target_order"] == policy["target_order"] and
         full["completed_targets"] == list(MODULES) and
         full["completed_full_type_audits"] == list(MODULES) and
         full["reused_native_modules"] == list(MODULES[:4]) and
         full["fresh_native_modules"] == [] and
         full["reused_partial_native_modules"] == [MIXED_MODULE] and
         full["partial_full_audit_completed_modules"] == [MIXED_MODULE] and
         set(full["targets"]) == set(MODULES),
         "exact first five complete originals and no later acceptance")
    need(full["accepted_inputs"] == 323 and len(records["accepted_inputs.json"]) == 323 and
         full["original_completed_actions_reused"] == 16 and
         full["original_partial_actions_reused"] == 3 and
         full["original_actions_repeated"] == 0 and
         full["canonical_full_gate_pass"] is False and
         full["native_ledger_entries_created"] is False and
         full["accepted_dependency_compilation"] is False and
         full["accepted_dependency_replay"] is False and full["p196_status"] == "UNDECIDED" and
         full["utility_sha256"] == policy["utility_sha256"] and
         full["new_mathematical_targets"] == policy["new_mathematical_modules"] and
         full["cumulative_source_successors"] == policy["cumulative_successor_modules"] and
         full["context_revalidation_targets"] == policy["context_revalidation_modules"],
         "original scope, no replay, and unchanged acceptance boundary")
    leaves = {}
    need(list(old_leaves) == list(MODULES[:4]), "four prior originals in exact order")
    for name in MODULES[:4]:
        leaf = dict(old_leaves[name])
        leaf["receipt"] = "complete_resume/original/" + leaf["receipt"]
        need(full["targets"][name] == leaf, "exact prior original contract: " + name)
        old_origin = {"source_commit":original_policy["resume_four"]["original"]["source_commit"],
            "run_id":original_policy["resume_four"]["original"]["run_id"],
            "receipt":old_leaves[name]["receipt"],
            "receipt_sha256":old_leaves[name]["receipt_sha256"]}
        need(full["reused_contract_origins"][name] == old_origin,
             "prior contract retains its original producer")
        leaves[name] = leaf
    phase_origin = {"source_commit":previous["original"]["source_commit"],
        "run_id":previous["original"]["run_id"], "job_id":previous["original"]["job_id"],
        "target_receipt_sha256":previous["files"][NODE + "target-0.json"]["sha256"],
        "successful_original_actions_reused":3, "successful_actions_repeated":0,
        "original_full_type_audit_passed":False}
    need(native == original_native and local["status"] == "ISOLATED_ACCEPTANCE" and
         local["completed_targets"] == [MIXED_MODULE] and
         local["targets"] == {MIXED_MODULE:native} and
         local["actions"] == previous["successful_actions"] and
         local["partial_phase_origin"] == phase_origin and
         full["reused_partial_phase_origin"] == {
             "source_commit":phase_origin["source_commit"], "run_id":phase_origin["run_id"],
             "job_id":phase_origin["job_id"],
             "target_receipt_sha256":phase_origin["target_receipt_sha256"],
             "original_successful_actions":3, "original_full_type_audit_passed":False},
         "three authentic old phases stay distinct from the new full audit")
    action = local["full_type_audit"]
    need(action == r["full_type_audit_action"] and
         action["name"] == "explicit-full-type-and-axiom-audit" and
         action["status"] == "passed" and action["exit_code"] == 0 and
         action["wall_timeout"] is False and action["wall_limit_seconds"] == 1200 and
         action["cpu_limit_seconds"] == 1200 and
         action["address_space_limit_bytes"] == 8 * 1024**3 and
         action["cpu_affinity"] == [0] and action["LEAN_NUM_THREADS"] == "1" and
         action["seconds"] <= 1200 and
         action["log_sha256"] == r["files"][pin["audit_log"]]["sha256"],
         "exact one successful original bounded full5 audit")
    runtime = records["runtime.json"]
    need(runtime["compiler_sha256"] == policy["runtime"]["compiler_sha256"] and
         runtime["checker_sha256"] == policy["runtime"]["checker_sha256"] and
         action["command"] == [runtime["compiler"], "-j1", "-DwarningAsError=true",
                              "/home/runner/work/_temp/post36-stage1-isolated/" + pin["audit_source"]] and
         action["cwd"] == "/home/runner/work/_temp/post36-stage1-isolated/payload/sources" and
         action["LEAN_PATH"] == "/home/runner/work/_temp/post36-stage1-isolated/payload/lib",
         "same original runtime and full expected-type audit command")
    need(binding["source_sha256"] == pin["source_sha256"] == native["source_sha256"] and
         binding["audit_sha256"] == pin["audit_sha256"] and
         native["object_sha256"] == pin["object_sha256"] and
         native["endpoints"] == binding["endpoints"] and
         native["axioms"] == pin["expected_axioms"],
         "same source, full5, endpoints, and original object")
    leaf = {"status":"ISOLATED_ACCEPTANCE",
        "verification_role":binding["verification_role"],
        "new_mathematical_credit":bool(binding["new_endpoints"]),
        "new_module_name":MIXED_MODULE in policy["new_mathematical_modules"],
        "new_endpoints":binding["new_endpoints"], "retained_endpoints":binding["retained_endpoints"],
        "source_sha256":pin["source_sha256"], "object_sha256":pin["object_sha256"],
        "endpoints":binding["endpoints"], "axioms":pin["expected_axioms"],
        "full_type_audit_sha256":pin["audit_sha256"], "receipt":NODE + "execution.json",
        "receipt_sha256":r["files"][NODE + "execution.json"]["sha256"],
        "reused_partial_phase_origin":phase_origin}
    need(full["targets"][MIXED_MODULE] == leaf, "exact completed mixed-origin contract")
    leaf["receipt"] = "five_resume/original/" + leaf["receipt"]
    leaves[MIXED_MODULE] = leaf
    return leaves

def validate_saved(root, out, policy, object_required=True):
    original_policy = predecessor_policy(root, policy)
    partial, old, old_policy = previous_helpers(root, original_policy)
    r, pin = policy["resume_five"], policy["resume_five"]["target"]
    base, original = out / "five_resume", out / "five_resume/original"
    text, binary = fixed_members()
    need(len(text) == 25 and len(binary) == 3, "fixed mixed-origin custody scope")
    validate_archive(base, r, text, binary)
    exported, origin = read_json(original / "receipt.json"), r["original"]
    need(exported["status"] == "EXACT_FAILED_RUN_MIXED_ORIGIN_OUTPUTS_EXTRACTED" and
         exported["source_commit"] == origin["source_commit"] and
         exported["run_id"] == origin["run_id"] and exported["job_id"] == origin["job_id"] and
         exported["artifact_id"] == origin["artifact_id"] and
         exported["artifact_sha256"] == origin["artifact_sha256"] and
         exported["artifact_bytes"] == origin["artifact_bytes"] and
         exported["completed_mixed_origin_module"] == MIXED_MODULE and
         exported["same_original_object_sha256"] == pin["object_sha256"] and
         exported["original_complete_contracts"] == 5 and
         exported["original_complete_actions"] == 20 and
         exported["original_successful_phases_reused"] == 3 and
         exported["original_phase_run"] == original_policy["resume_nine_run_partial"]["original"]["run_id"] and
         exported["original_full_type_audit_run"] == origin["run_id"] and
         exported["full_type_contract_complete"] is True and
         exported["successful_actions_repeated"] == 0 and exported["Lean_invocations"] == 0 and
         exported["ledger_writes"] == 0 and exported["ref_updates"] == 0 and
         exported["new_acceptance_claimed"] is False,
         "exact original complete mixed-origin exporter contract")
    observed = {x["member"].removeprefix("post36-stage1-isolated/"):
                {"bytes":x["bytes"], "sha256":x["sha256"]} for x in exported["members"]}
    need(len(exported["members"]) == 28 and observed == r["files"],
         "all exact original text, object, and nested carrier identities")
    old.check_api(read_json(original / "artifact.original.json"),
                  read_json(original / "run.original.json"),
                  read_json(original / "job.original.json"), origin)
    for kind in ("original", "transport"):
        old.check_api(read_json(base / ("api-" + kind + "-artifact.json")),
                      read_json(base / ("api-" + kind + "-run.json")),
                      read_json(base / ("api-" + kind + "-job.json")), r[kind])
    need((original / "accepted_inputs.json").read_bytes() ==
         (out / "accepted_inputs.json").read_bytes(), "same complete323 original input map")
    need(policy["program_sha256"][TRANSPORT_GUARD] == TRANSPORT_GUARD_SHA,
         "exact already-executed mixed-origin transport guard")
    guard = load_pinned(root, TRANSPORT_GUARD, TRANSPORT_GUARD_SHA,
                        "unchanged_successful_mixed_origin_transport_guard")
    need(guard.authenticate_completed_records(original) ==
         {name:r["files"][name] for name in binary},
         "unchanged executed original mixed-origin authentication")
    old_leaves = old.validate_saved(root, out, old_policy, object_required=False)
    native = partial.validate_partial_saved(root, out, original_policy, old_leaves,
                                           object_required=False)
    records = {name:read_json(original / name) for name in text if name.endswith(".json")}
    leaves = validate_contracts(records, original_policy, policy, old_leaves, native)
    four_stage = old.stage_record(old_policy, old_leaves)
    partial_stage = partial.partial_stage_record(original_policy, native)
    for record in (four_stage, partial_stage):
        record["source_commit"], record["policy_sha256"] = origin["source_commit"], BASE_POLICY_SHA
    need(records["complete_resume/receipt.json"] == four_stage and
         records["partial_resume/receipt.json"] == partial_stage,
         "historical staging receipts retain the original pending-phase status")
    binding = policy["targets"][MIXED_MODULE]
    source, audit = out / "payload" / binding["source"], out / pin["audit_source"]
    need(source.is_file() and not source.is_symlink() and
         source.read_bytes() == (original / pin["source_member"]).read_bytes() and
         sha(root / binding["source_file"]) == sha(source) == pin["source_sha256"] and
         audit.is_file() and not audit.is_symlink() and
         audit.read_bytes() == (original / pin["audit_source"]).read_bytes() and
         sha(root / binding["audit_file"]) == sha(audit) == pin["audit_sha256"],
         "same compiled source and successful full5 audit source")
    utility = load_pinned(root, policy["utility_path"], policy["utility_sha256"],
                          "unchanged_completed_full5_axiom_parser")
    need(utility.audit_axioms((original / pin["audit_log"]).read_text(),
                              binding["endpoints"]) == pin["expected_axioms"],
         "all five successful expected-type axiom prints")
    for name in MODULES:
        b = policy["targets"][name]
        path = ((original / pin["object_member"]) if name == MIXED_MODULE else
                out / "complete_resume/original" /
                original_policy["resume_four"]["targets"][name]["object_member"])
        need(path.is_file() and not path.is_symlink() and sha(path) == leaves[name]["object_sha256"],
             "each original accepted object authenticated before any copy")
        if object_required:
            obj = out / "payload" / b["object"]
            need(obj.is_file() and not obj.is_symlink() and sha(obj) == leaves[name]["object_sha256"],
                 "same restored original complete object")
    return leaves

def stage_record(policy, leaves):
    r = policy["resume_five"]
    return {"status":"ORIGINAL_FIVE_COMPLETE_CONTRACTS_STAGED_NO_LEAN",
        "source_commit":os.environ["GITHUB_SHA"], "policy_sha256":os.environ["PINS_SHA256"],
        "modules":list(MODULES), "bindings":{name:{
            "source_sha256":leaves[name]["source_sha256"],
            "object_sha256":leaves[name]["object_sha256"],
            "audit_sha256":leaves[name]["full_type_audit_sha256"],
            "original_receipt_sha256":leaves[name]["receipt_sha256"]} for name in MODULES},
        "original_run":r["original"]["run_id"], "transport_run":r["transport"]["run_id"],
        "first_four_original_run":policy["resume_four"]["original"]["run_id"],
        "mixed_phase_origin":leaves[MIXED_MODULE]["reused_partial_phase_origin"],
        "mixed_full_audit_origin":{"source_commit":r["original"]["source_commit"],
            "run_id":r["original"]["run_id"], "job_id":r["original"]["job_id"],
            "local_receipt_sha256":leaves[MIXED_MODULE]["receipt_sha256"],
            "action":r["full_type_audit_action"]},
        "current_accepted_dependency_count":323, "original_complete_contracts":5,
        "original_full_assertions":14, "original_completed_actions":20,
        "original_whole_gate_status":"FAILED_INCOMPLETE",
        "native_phases_repeated":False, "full_type_audits_repeated":False,
        "Lean_invocations":0, "ledger_writes":0, "traces_created":False,
        "new_mathematical_acceptance_claimed":False}

def validate_staged(root, out, policy):
    leaves = validate_saved(root, out, policy)
    need(read_json(out / "five_resume/receipt.json") == stage_record(policy, leaves),
         "exact current five-contract original-only staging")
    return leaves

def fixed_inputs(root, out):
    paths = [p for name in ("complete_resume", "partial_resume", "five_resume")
             for p in (out / name).rglob("*") if p.is_file()]
    original = read_json(root / BASE_POLICY)
    partial, old, old_policy = previous_helpers(root, original)
    return {root / BASE_POLICY:BASE_POLICY_SHA,
            root / partial.BASE_POLICY:partial.BASE_POLICY_SHA,
            root / TRANSPORT_GUARD:TRANSPORT_GUARD_SHA,
            **{p:sha(p) for p in paths}}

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

def restore_nested(reader, old, out, original_policy, partial):
    source = out / "five_resume/original"
    for directory, key, parser in (
        ("complete_resume", "resume_four", old),
        ("partial_resume", "resume_nine_run_partial", partial),
    ):
        base, cfg = out / directory, original_policy[key]
        need(not base.exists(), "fresh retained original layer")
        base.mkdir()
        fetch_api(reader, old, base, cfg, original_policy["repository"])
        archive = base / "original-outputs.zip"
        need(cfg["transport"]["artifact_bytes"] <= 2 * 1048576,
             "unchanged compact retained-carrier bound")
        copy_original(source / directory / "original-outputs.zip", archive,
                      cfg["transport"]["artifact_sha256"], cfg["transport"]["artifact_bytes"])
        text, binary = parser.fixed_members()
        need(set(cfg["files"]) == text | binary, "unchanged original parser membership")
        unpack_fixed(archive, base / "original", text, binary)

def restore_five(root, out, policy, original_policy, partial, old):
    reader = load_pinned(root, old.READER, old.READER_SHA, "unchanged_five_originals_reader")
    base, r = out / "five_resume", policy["resume_five"]
    need(not base.exists(), "fresh five-original custody directory")
    base.mkdir()
    fetch_api(reader, old, base, r, policy["repository"])
    cfg = r["transport"]
    need(cfg["artifact_bytes"] <= 2 * 1048576, "unchanged compact transport acquisition bound")
    raw = reader.get("https://api.github.com/repos/" + policy["repository"] +
                     "/actions/artifacts/" + str(cfg["artifact_id"]) + "/zip")
    need(len(raw) == cfg["artifact_bytes"] and
         hashlib.sha256(raw).hexdigest() == cfg["artifact_sha256"],
         "one exact complete original mixed-origin carrier")
    archive = base / "original-outputs.zip"
    with archive.open("xb") as stream:
        stream.write(raw)
    del raw
    text, binary = fixed_members()
    unpack_fixed(archive, base / "original", text, binary)
    restore_nested(reader, old, out, original_policy, partial)
    leaves = validate_saved(root, out, policy, object_required=False)
    for name in MODULES:
        if name == MIXED_MODULE:
            pin = r["target"]
            source = base / "original" / pin["object_member"]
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
    need(sha(Path(__file__)) == policy["program_sha256"][CONTROL + "/resume_five.py"],
         "pinned completed-five staging program")
    original_policy = predecessor_policy(root, policy)
    partial, old, old_policy = previous_helpers(root, original_policy)
    restore_five(root, out, policy, original_policy, partial, old)

if __name__ == "__main__":
    main()

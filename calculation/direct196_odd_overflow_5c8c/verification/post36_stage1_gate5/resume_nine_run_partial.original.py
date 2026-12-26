#!/usr/bin/env python3
"""Restore four complete originals and three NineRun phases; never invoke Lean."""
import argparse, copy, hashlib, importlib.util, json, os, shutil, subprocess, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1"
BASE_POLICY = "calculation/direct196_odd_overflow_5c8c/verification/post36_stage1_gate4/policy.original.json"
BASE_POLICY_SHA = "135559b2e47ceb9b7158c69641afc94d108aba872f80c41d72aa1e446e6c56a2"
OLD_HELPER_SHA = "dfd689c6ab2cb38e447592311aa7c79acf50618d78ca2665a5aaa16b06053e0f"
MODULES = (
    "P196.Direct196Overflow.AZeroZeroOneNineExit",
    "P196.Direct196Overflow.AZeroZeroOneNineBalance",
    "P196.Direct196Overflow.AZeroZeroOneNineTail",
    "P196.Direct196Overflow.AZeroZeroOneFullExit",
)
PARTIAL_MODULE = "P196.Direct196Overflow.AZeroZeroOneNineRun"
NODE = "targets/04_AZeroZeroOneNineRun/"
SOURCE_SHA = "c51b80295b95af3e82c64bb875c23e3bf242040fa0f6eb23112846b609ba119d"
OLD_AUDIT_SHA = "aab0a2d3d096e50276770848a1d27d02824b10509828f40319a46bdd761a32a9"
META = ("artifact.original.json", "run.original.json", "job.original.json", "receipt.json")
PHASE_LOGS = {
    "build": "strict-build-0.log",
    "replay": "official-same-object-replay-0.log",
    "endpoint_audit": "audit-imported-endpoints-0.log",
}
AUDIT_REPAIRS = (
    {"module": PARTIAL_MODULE, "old_sha256": OLD_AUDIT_SHA,
     "new_sha256": "9eb3ced4ef2f6cf232f293c59245d0f535fd532e89aacf9995b2a8e54a4884ee"},
    {"module": "P196.Direct196Overflow.AZeroFourteenPrefixRoom",
     "old_sha256": "ee2af99d32dce2c52fe300de35ce3b80bb98f4b39585adbcf930dc3767725a9d",
     "new_sha256": "ef0bf93d81defb286f0a38e0d6ae0336a846ba4aad7e1e8a48e5d50f5bb2ddf8"},
)
PROGRAM_INVERSE = {
    CONTROL + "/run.py": "538bed71263532c247d4263bec5995270a80b4cbea97ce3ea1285b6ac5ac825c",
    CONTROL + "/test_resume_four.py": "5915f18ff298a2cc784835542c38df14e78320ad633177bf559baf09f5127fc4",
}
ADDED_PROGRAMS = {CONTROL + "/resume_nine_run_partial.py",
                  CONTROL + "/test_resume_nine_run_partial.py"}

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
         "exact original 2c policy bytes")
    original = read_json(path)
    current = copy.deepcopy(policy)
    descriptor = current.pop("resume_nine_run_partial")
    need(descriptor["module"] == PARTIAL_MODULE and
         descriptor["previous_policy_file"] == BASE_POLICY and
         descriptor["previous_policy_sha256"] == BASE_POLICY_SHA and
         descriptor["audit_repairs"] == list(AUDIT_REPAIRS),
         "only the explicit partial phase and two namespace repairs")
    need(set(current["program_sha256"]) == set(original["program_sha256"]) | ADDED_PROGRAMS and
         not ADDED_PROGRAMS.intersection(original["program_sha256"]),
         "exact two additional programs")
    for path in ADDED_PROGRAMS:
        del current["program_sha256"][path]
    for path, wanted in PROGRAM_INVERSE.items():
        need(original["program_sha256"][path] == wanted, "exact predecessor program")
        current["program_sha256"][path] = wanted
    for repair in AUDIT_REPAIRS:
        name = repair["module"]
        need(original["targets"][name]["audit_sha256"] == repair["old_sha256"] and
             current["targets"][name]["audit_sha256"] == repair["new_sha256"],
             "only exact reviewed audit repair")
        current["targets"][name]["audit_sha256"] = repair["old_sha256"]
        audit_path = original["targets"][name]["audit_file"]
        need(original["program_sha256"][audit_path] == repair["old_sha256"] and
             current["program_sha256"][audit_path] == repair["new_sha256"],
             "exact full-audit program pins")
        current["program_sha256"][audit_path] = repair["old_sha256"]
    need(current == original, "complete current-policy inverse to original 2c")
    need(policy["targets"][PARTIAL_MODULE]["source_sha256"] == SOURCE_SHA and
         policy["target_order"][:4] == list(MODULES) and
         policy["target_order"][4] == PARTIAL_MODULE,
         "same compiled source and original order")
    return original

def old_helper(root, policy):
    need(policy["program_sha256"][CONTROL + "/resume_four.py"] == OLD_HELPER_SHA,
         "unchanged original-four validator")
    return load_pinned(root, CONTROL + "/resume_four.py", OLD_HELPER_SHA,
                       "unchanged_original_four_validator")

def validate_staged(root, out, policy):
    original = predecessor_policy(root, policy)
    return old_helper(root, policy).validate_staged(root, out, original)

def fixed_members():
    text = {
        "targets/04_AZeroZeroOneNineRun/explicit-full-type-and-axiom-audit.log",
        "execution.json", "accepted_inputs.json", "policy.json", "intake.json",
        "accepted_input_origin_receipt.json", "runtime.json",
        "original_post17/original_pins.json", "parsed_imports.json",
        "completed36/staging_receipt.json", "full_high_original/receipt.json",
        "complete_resume/receipt.json",
        NODE + "execution.json", NODE + "target-0.json",
        NODE + "strict-build-0.log", NODE + "official-same-object-replay-0.log",
        NODE + "audit-imported-endpoints-0.log", NODE + "AuditTarget0.lean",
        "audits/AZeroZeroOneNineRun.lean",
        "payload/sources/P196/Direct196Overflow/AZeroZeroOneNineRun.lean",
    }
    binary = {"payload/lib/P196/Direct196Overflow/AZeroZeroOneNineRun.olean"}
    return text, binary

def validate_contracts(records, original_policy, runtime, policy, original_leaves):
    r = policy["resume_nine_run_partial"]
    full, local = records["execution.json"], records[NODE + "execution.json"]
    native = records[NODE + "target-0.json"]
    binding, pin = policy["targets"][PARTIAL_MODULE], r["target"]
    origin = r["original"]
    need(records["policy.json"] == original_policy and
         original_policy["targets"][PARTIAL_MODULE]["source_sha256"] ==
             binding["source_sha256"] == pin["source_sha256"] == SOURCE_SHA and
         original_policy["targets"][PARTIAL_MODULE]["audit_sha256"] ==
             pin["original_audit_sha256"] == OLD_AUDIT_SHA and
         binding["audit_sha256"] == pin["resumed_audit_sha256"] ==
             AUDIT_REPAIRS[0]["new_sha256"], "same source with exact audit-only repair")
    need(full["source_commit"] == origin["source_commit"] and
         str(full["run_id"]) == str(origin["run_id"]) and full["run_attempt"] == 1 and
         full["policy_sha256"] == BASE_POLICY_SHA and
         full["status"] == "FAILED_INCOMPLETE" and
         full["active_target"] == PARTIAL_MODULE,
         "exact original incomplete run and pending full audit")
    need(full["target_order"] == policy["target_order"] and
         full["completed_targets"] == list(MODULES) and
         full["completed_full_type_audits"] == list(MODULES) and
         full["reused_native_modules"] == list(MODULES) and
         full["fresh_native_modules"] == [] and
         full["original_completed_actions_reused"] == 16 and
         full["original_actions_repeated"] == 0 and
         set(full["targets"]) == set(MODULES),
         "original four complete contracts only")
    expected_leaves = {name:dict(leaf, receipt="complete_resume/original/" + leaf["receipt"])
                       for name,leaf in original_leaves.items()}
    need(list(original_leaves) == list(MODULES) and full["targets"] == expected_leaves,
         "exact previously authenticated original four leaves")
    need(full["accepted_inputs"] == 323 and
         full["accepted_provenance_counts"] == policy["expected_provenance_counts"] and
         full["utility_sha256"] == policy["utility_sha256"] and
         full["canonical_full_gate_pass"] is False and
         full["native_ledger_entries_created"] is False and
         full["accepted_dependency_compilation"] is False and
         full["accepted_dependency_replay"] is False and full["p196_status"] == "UNDECIDED",
         "same isolated original context without canonical promotion")
    need(full["new_mathematical_targets"] == policy["new_mathematical_modules"] and
         full["cumulative_source_successors"] == policy["cumulative_successor_modules"] and
         full["context_revalidation_targets"] == policy["context_revalidation_modules"],
         "unchanged mathematical accounting")
    need(runtime["status"] == "passed" and
         runtime["compiler_sha256"] == policy["runtime"]["compiler_sha256"] and
         runtime["checker_sha256"] == policy["runtime"]["checker_sha256"],
         "same original runtime")
    need(native["status"] == "passed" and native["stage"] == "complete" and
         native["module"] == PARTIAL_MODULE and
         native["source_sha256"] == SOURCE_SHA and
         native["object_sha256"] == pin["object_sha256"] and
         native["endpoints"] == binding["endpoints"] and
         native["completed_predecessors"] == [] and native["predecessor_objects"] == {},
         "exact original three-phase target record")
    need(all(native[k] is True for k in ("source_unchanged", "object_unchanged",
         "object_unchanged_after_replay", "strict_object_and_replayed_object_identical")),
         "same original compiled and replayed object")
    need(native["axioms"] == native["build_axioms"] == pin["expected_axioms"] and
         set(native["axioms"]) == set(binding["endpoints"]) and
         all(set(v) <= {"propext", "Classical.choice", "Quot.sound"}
             for v in native["axioms"].values()), "original standard axiom map")
    actions = [native[k] for k in PHASE_LOGS]
    failed = local["full_type_audit"]
    need(local["completed_targets"] == [PARTIAL_MODULE] and
         local["targets"] == {PARTIAL_MODULE:native} and
         local["actions"] == actions == r["successful_actions"] and
         failed == r["failed_action"], "exact original three successes and failed fourth")
    need(local["status"] == "running", "exact original partial status; no full contract")
    original_out = Path(native["source"]).parents[4]
    need(native["source"] == str(original_out / "payload" / binding["source"]) and
         native["object"] == str(original_out / "payload" / binding["object"]),
         "same original physical object and source")
    for key, filename in PHASE_LOGS.items():
        action = native[key]
        need(action["name"] == Path(filename).stem and action["status"] == "passed" and
             action["exit_code"] == 0 and action["wall_timeout"] is False and
             action["LEAN_NUM_THREADS"] == "1" and action["cpu_limit_seconds"] == 1200 and
             action["wall_limit_seconds"] == 1200 and
             action["address_space_limit_bytes"] == 8589934592 and
             len(action["cpu_affinity"]) == 1, "bounded successful original phase: " + key)
        need(action["cwd"] == str(original_out / "payload/sources") and
             action["LEAN_PATH"] == str(original_out / "payload/lib") and
             action["log"] == str(original_out / NODE / filename) and
             action["log_sha256"] == r["files"][NODE + filename]["sha256"],
             "original phase environment and log")
    need(native["build"]["command"] == [runtime["compiler"], "-j1",
         "-DwarningAsError=true", "-o", native["object"], native["source"]] and
         native["replay"]["command"] == [runtime["checker"], PARTIAL_MODULE] and
         native["endpoint_audit"]["command"] == [runtime["compiler"], "-j1",
         "-DwarningAsError=true", str(original_out / NODE / "AuditTarget0.lean")],
         "only the authentic original strict, replay and endpoint commands")
    need(failed["name"] == "explicit-full-type-and-axiom-audit" and
         failed["status"] == "failed" and failed["exit_code"] == 1 and
         failed["wall_timeout"] is False and
         failed["log_sha256"] == r["files"][NODE + "explicit-full-type-and-axiom-audit.log"]["sha256"] and
         failed["command"] == [runtime["compiler"], "-j1", "-DwarningAsError=true",
                              str(original_out / "audits/AZeroZeroOneNineRun.lean")],
         "original failed final audit remains explicit")
    need(pin["source_member"] == "payload/" + binding["source"] and
         pin["object_member"] == "payload/" + binding["object"] and
         pin["target_receipt"] == NODE + "target-0.json" and
         pin["local_receipt"] == NODE + "execution.json" and
         pin["original_audit_member"] == "audits/AZeroZeroOneNineRun.lean",
         "fixed original member paths")
    return native

def validate_partial_saved(root, out, policy, original_leaves, object_required=True):
    original_policy = predecessor_policy(root, policy)
    old = old_helper(root, policy)
    r, binding = policy["resume_nine_run_partial"], policy["targets"][PARTIAL_MODULE]
    pin, origin = r["target"], r["original"]
    base, original = out / "partial_resume", out / "partial_resume/original"
    archive = base / "original-outputs.zip"
    need(sha(archive) == r["transport"]["artifact_sha256"] and
         archive.stat().st_size == r["transport"]["artifact_bytes"],
         "exact partial transport ZIP")
    text, binary = fixed_members()
    need(len(text) == 20 and len(binary) == 1 and set(r["files"]) == text | binary,
         "fixed twenty texts and one partial object")
    expected = text | binary | set(META)
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        need(len(names) == len(set(names)) and len(names) <= 100 and
             {x.filename for x in z.infolist() if not x.is_dir()} == expected,
             "complete unique partial transport member set")
        for name in expected:
            path, info = original / name, z.getinfo(name)
            need(path.is_file() and not path.is_symlink() and
                 info.file_size <= (16 * 1048576 if name in binary else 1048576),
                 "bounded original partial member")
            with z.open(name) as stream:
                h = hashlib.sha256()
                for block in iter(lambda: stream.read(1048576), b""):
                    h.update(block)
            need(info.file_size == path.stat().st_size and h.hexdigest() == sha(path),
                 "unchanged partial original member: " + name)
            if name in r["files"]:
                need(path.stat().st_size == r["files"][name]["bytes"] and
                     sha(path) == r["files"][name]["sha256"],
                     "pinned original partial bytes: " + name)
    exported = read_json(original / "receipt.json")
    need(exported["status"] == "EXACT_FAILED_FULL_AUDIT_PARTIAL_PHASE_OUTPUTS_EXTRACTED" and
         exported["source_commit"] == origin["source_commit"] and
         exported["run_id"] == origin["run_id"] and exported["job_id"] == origin["job_id"] and
         exported["artifact_id"] == origin["artifact_id"] and
         exported["artifact_sha256"] == origin["artifact_sha256"] and
         exported["artifact_bytes"] == origin["artifact_bytes"] and
         exported["partial_module"] == PARTIAL_MODULE and
         exported["partial_object_sha256"] == pin["object_sha256"] and
         exported["original_successful_phases"] == 3 and
         exported["original_failed_phase"] == "explicit-full-type-and-axiom-audit" and
         exported["full_type_contract_complete"] is False and
         exported["original_complete_contracts"] == 4 and
         exported["original_complete_actions"] == 16 and
         exported["successful_actions_repeated"] == 0 and
         exported["Lean_invocations"] == 0 and exported["ledger_writes"] == 0 and
         exported["ref_updates"] == 0 and exported["new_acceptance_claimed"] is False,
         "exact original partial transport without acceptance promotion")
    observed = {x["member"].removeprefix("post36-stage1-isolated/"):
                {"bytes":x["bytes"], "sha256":x["sha256"]} for x in exported["members"]}
    need(len(exported["members"]) == 21 and observed == r["files"],
         "every original exported partial member")
    old.check_api(read_json(original / "artifact.original.json"),
                  read_json(original / "run.original.json"),
                  read_json(original / "job.original.json"), origin)
    for kind in ("original", "transport"):
        old.check_api(read_json(base / ("api-" + kind + "-artifact.json")),
                      read_json(base / ("api-" + kind + "-run.json")),
                      read_json(base / ("api-" + kind + "-job.json")), r[kind])
    need((original / "accepted_inputs.json").read_bytes() ==
         (out / "accepted_inputs.json").read_bytes(), "same complete323 accepted input map")
    need(sha(original / "policy.json") == BASE_POLICY_SHA,
         "exact original source/audit policy")
    records = {name:read_json(original / name) for name in text if name.endswith(".json")}
    native = validate_contracts(records, original_policy, records["runtime.json"],
                                policy, original_leaves)
    stage = old.stage_record(original_policy, original_leaves)
    stage["source_commit"], stage["policy_sha256"] = origin["source_commit"], BASE_POLICY_SHA
    need(records["complete_resume/receipt.json"] == stage,
         "exact original four-contract staging receipt")
    utility = load_pinned(root, policy["utility_path"], policy["utility_sha256"],
                          "unchanged_partial_contract_parser")
    source, audit = out / "payload" / binding["source"], out / pin["original_audit_member"]
    need(source.is_file() and not source.is_symlink() and
         source.read_bytes() == (original / pin["source_member"]).read_bytes() and
         sha(root / binding["source_file"]) == sha(source) == SOURCE_SHA,
         "same original compiled source")
    need(audit.is_file() and not audit.is_symlink() and
         sha(root / binding["audit_file"]) == sha(audit) == pin["resumed_audit_sha256"] and
         sha(original / pin["original_audit_member"]) == OLD_AUDIT_SHA,
         "exact selected full5 audit and retained original failed audit")
    addition = ("open Direct196Overflow.AZeroZeroOneNineTail (ZeroOneTail)\n"
                "open Direct196Overflow.AZeroAbsorbingHigh (HighTrapped)\n")
    selected_text = audit.read_text()
    need(selected_text.count(addition) == 1 and
         selected_text.replace(addition, "", 1).encode() ==
             (original / pin["original_audit_member"]).read_bytes(),
         "two namespace opens only; every full expected type unchanged")
    generated = original / NODE / "AuditTarget0.lean"
    need(sha(generated) == native["audit_source_sha256"] and
         generated.read_text() == "import " + PARTIAL_MODULE + "\n" +
             "".join("#print axioms " + e + "\n" for e in binding["endpoints"]),
         "original exact generated endpoint audit")
    for key, filename in PHASE_LOGS.items():
        path = original / NODE / filename
        need(sha(path) == native[key]["log_sha256"], "original phase log")
        if key != "replay":
            need(utility.audit_axioms(path.read_text(), binding["endpoints"]) ==
                 pin["expected_axioms"], "original successful phase axiom map")
    need(sha(original / pin["object_member"]) == pin["object_sha256"],
         "same original compiled partial object")
    if object_required:
        obj = out / "payload" / binding["object"]
        need(obj.is_file() and not obj.is_symlink() and sha(obj) == pin["object_sha256"],
             "same staged partial object")
    return native

def partial_stage_record(policy, native):
    r = policy["resume_nine_run_partial"]
    return {"status":"ORIGINAL_THREE_PHASES_STAGED_FULL_AUDIT_PENDING_NO_LEAN",
        "source_commit":os.environ["GITHUB_SHA"], "policy_sha256":os.environ["PINS_SHA256"],
        "module":PARTIAL_MODULE, "source_sha256":native["source_sha256"],
        "object_sha256":native["object_sha256"],
        "original_target_receipt_sha256":r["files"][NODE + "target-0.json"]["sha256"],
        "original_local_receipt_sha256":r["files"][NODE + "execution.json"]["sha256"],
        "original_full_type_audit_sha256":OLD_AUDIT_SHA,
        "selected_full_type_audit_sha256":policy["targets"][PARTIAL_MODULE]["audit_sha256"],
        "original_run":r["original"]["run_id"], "transport_run":r["transport"]["run_id"],
        "original_successful_actions":3, "original_complete_contracts":4,
        "original_complete_actions":16, "original_whole_gate_status":"FAILED_INCOMPLETE",
        "full_type_contract_complete":False, "successful_actions_repeated":0,
        "Lean_invocations":0, "ledger_writes":0, "traces_created":False,
        "new_mathematical_acceptance_claimed":False}

def validate_partial_staged(root, out, policy, original_leaves):
    native = validate_partial_saved(root, out, policy, original_leaves)
    need(read_json(out / "partial_resume/receipt.json") == partial_stage_record(policy, native),
         "exact current partial staging receipt")
    return native

def reuse_partial_local(out, node, policy, native):
    original = out / "partial_resume/original"
    names = ["target-0.json", "AuditTarget0.lean"] + list(PHASE_LOGS.values())
    for filename in names:
        source, target = original / NODE / filename, node / filename
        need(source.is_file() and not source.is_symlink() and
             sha(source) == policy["resume_nine_run_partial"]["files"][NODE + filename]["sha256"],
             "exact original phase file before reuse")
        with source.open("rb") as stream, target.open("xb") as dest:
            shutil.copyfileobj(stream, dest, length=1048576)
        need(sha(target) == sha(source), "byte-identical original phase file reused")
        target.chmod(0o444)
    return {"status":"running", "actions":[copy.deepcopy(native[k]) for k in PHASE_LOGS],
        "targets":{PARTIAL_MODULE:copy.deepcopy(native)}, "completed_targets":[PARTIAL_MODULE],
        "partial_phase_origin":{
            "source_commit":policy["resume_nine_run_partial"]["original"]["source_commit"],
            "run_id":policy["resume_nine_run_partial"]["original"]["run_id"],
            "job_id":policy["resume_nine_run_partial"]["original"]["job_id"],
            "target_receipt_sha256":policy["resume_nine_run_partial"]["files"][NODE + "target-0.json"]["sha256"],
            "successful_original_actions_reused":3, "successful_actions_repeated":0,
            "original_full_type_audit_passed":False}}

def fixed_inputs(root, out):
    paths = [p for name in ("complete_resume", "partial_resume")
             for p in (out / name).rglob("*") if p.is_file()]
    return {root / BASE_POLICY:BASE_POLICY_SHA, **{p:sha(p) for p in paths}}

def restore_complete_four(root, out, policy, original_policy, old):
    reader = load_pinned(root,old.READER,old.READER_SHA,"unchanged_complete_contract_reader")
    base = out / "complete_resume"
    need(not base.exists(), "fresh original completed-contract staging")
    base.mkdir()
    r = original_policy["resume_four"]
    api = "https://api.github.com/repos/" + policy["repository"]
    for kind in ("original","transport"):
        cfg, got = r[kind], {}
        for label, path in (("artifact","/actions/artifacts/" + str(cfg["artifact_id"])),
                            ("run","/actions/runs/" + str(cfg["run_id"])),
                            ("job","/actions/jobs/" + str(cfg["job_id"]))):
            raw = reader.get(api + path)
            (base / ("api-" + kind + "-" + label + ".json")).write_bytes(raw)
            got[label] = json.loads(raw)
        old.check_api(got["artifact"],got["run"],got["job"],cfg)
    cfg = r["transport"]
    need(cfg["artifact_bytes"] <= 2 * 1048576, "small authenticated transport only")
    raw = reader.get(api + "/actions/artifacts/" + str(cfg["artifact_id"]) + "/zip")
    need(len(raw) == cfg["artifact_bytes"] and hashlib.sha256(raw).hexdigest() ==
         cfg["artifact_sha256"], "complete authenticated transport bytes")
    archive = base / "original-outputs.zip"
    archive.write_bytes(raw)
    del raw
    original = base / "original"
    original.mkdir()
    text, binary = old.fixed_members()
    expected = text | binary | set(old.META)
    need(set(r["files"]) == text | binary, "fixed original-file scope")
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        need(len(names) == len(set(names)) and len(names) <= 100 and
             {x.filename for x in z.infolist() if not x.is_dir()} == expected,
             "exact original transport members")
        for name in sorted(expected):
            need(not Path(name).is_absolute() and ".." not in Path(name).parts,
                 "fixed relative original member")
            info = z.getinfo(name)
            need(info.file_size <= (16 * 1048576 if name in binary else 1048576),
                 "bounded original input")
            dest = original / name
            dest.parent.mkdir(parents=True,exist_ok=True)
            with z.open(name) as source, dest.open("xb") as target:
                total = 0
                for block in iter(lambda: source.read(1048576), b""):
                    total += len(block)
                    need(total <= info.file_size, "bounded original stream")
                    target.write(block)
            need(total == info.file_size, "complete original stream")
    leaves = old.validate_saved(root,out,original_policy,object_required=False)
    for name in old.MODULES:
        pin, binding = r["targets"][name], policy["targets"][name]
        obj = out / "payload" / binding["object"]
        need(not obj.exists() and not obj.is_symlink(), "never replace any original object")
        obj.parent.mkdir(parents=True,exist_ok=True)
        with (original / pin["object_member"]).open("rb") as source, obj.open("xb") as target:
            shutil.copyfileobj(source,target,length=1048576)
        need(sha(obj) == pin["object_sha256"], "exact completed object copied")
        obj.chmod(0o444)
    record = old.stage_record(original_policy,leaves)
    (base / "receipt.json").write_text(json.dumps(record,indent=2,sort_keys=True) + "\n")
    old.validate_staged(root,out,original_policy)
    print(json.dumps(record,sort_keys=True),flush=True)
    return leaves

def restore_partial(root, out, policy, original_leaves, old):
    reader = load_pinned(root, old.READER, old.READER_SHA, "unchanged_partial_reader")
    base = out / "partial_resume"
    need(not base.exists(), "fresh partial-phase staging")
    base.mkdir()
    r = policy["resume_nine_run_partial"]
    api = "https://api.github.com/repos/" + policy["repository"]
    for kind in ("original", "transport"):
        cfg, got = r[kind], {}
        for label, path in (("artifact", "/actions/artifacts/" + str(cfg["artifact_id"])),
                            ("run", "/actions/runs/" + str(cfg["run_id"])),
                            ("job", "/actions/jobs/" + str(cfg["job_id"]))):
            raw = reader.get(api + path)
            (base / ("api-" + kind + "-" + label + ".json")).write_bytes(raw)
            got[label] = json.loads(raw)
        old.check_api(got["artifact"], got["run"], got["job"], cfg)
    cfg = r["transport"]
    need(cfg["artifact_bytes"] <= 2 * 1048576, "bounded compact partial transport")
    raw = reader.get(api + "/actions/artifacts/" + str(cfg["artifact_id"]) + "/zip")
    need(len(raw) == cfg["artifact_bytes"] and
         hashlib.sha256(raw).hexdigest() == cfg["artifact_sha256"],
         "complete original partial transport bytes")
    archive = base / "original-outputs.zip"
    archive.write_bytes(raw)
    del raw
    original = base / "original"
    original.mkdir()
    text, binary = fixed_members()
    expected = text | binary | set(META)
    need(set(r["files"]) == text | binary, "fixed partial staging scope")
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        need(len(names) == len(set(names)) and len(names) <= 100 and
             {x.filename for x in z.infolist() if not x.is_dir()} == expected,
             "exact partial transport members")
        for name in sorted(expected):
            need(not Path(name).is_absolute() and ".." not in Path(name).parts,
                 "fixed relative partial member")
            info = z.getinfo(name)
            need(info.file_size <= (16 * 1048576 if name in binary else 1048576),
                 "bounded original partial input")
            dest = original / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            with z.open(name) as source, dest.open("xb") as target:
                total = 0
                for block in iter(lambda: source.read(1048576), b""):
                    total += len(block)
                    need(total <= info.file_size, "bounded original partial stream")
                    target.write(block)
            need(total == info.file_size, "complete original partial stream")
    native = validate_partial_saved(root, out, policy, original_leaves, object_required=False)
    binding, pin = policy["targets"][PARTIAL_MODULE], r["target"]
    obj = out / "payload" / binding["object"]
    need(not obj.exists() and not obj.is_symlink(), "never overwrite any compiled object")
    obj.parent.mkdir(parents=True, exist_ok=True)
    with (original / pin["object_member"]).open("rb") as source, obj.open("xb") as target:
        shutil.copyfileobj(source, target, length=1048576)
    need(sha(obj) == pin["object_sha256"], "same original partial object copied")
    obj.chmod(0o444)
    record = partial_stage_record(policy, native)
    (base / "receipt.json").write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
    validate_partial_staged(root, out, policy, original_leaves)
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
         not out.is_relative_to(root), "isolated original-phase root")
    need(sha(policy_path) == os.environ["PINS_SHA256"] == sha(out / "policy.json"),
         "frozen current policy")
    intake = read_json(out / "intake.json")
    need(intake["status"] == "EXACT_ORIGINAL_INPUTS_PREPARED_NO_LEAN" and
         intake["source_commit"] == os.environ["GITHUB_SHA"] and
         intake["policy_sha256"] == os.environ["PINS_SHA256"],
         "current original dependency intake completed")
    need(sha(Path(__file__)) ==
         policy["program_sha256"][CONTROL + "/resume_nine_run_partial.py"],
         "pinned original partial-phase staging program")
    original_policy = predecessor_policy(root, policy)
    old = old_helper(root, policy)
    leaves = restore_complete_four(root, out, policy, original_policy, old)
    restore_partial(root, out, policy, leaves, old)

if __name__ == "__main__":
    main()

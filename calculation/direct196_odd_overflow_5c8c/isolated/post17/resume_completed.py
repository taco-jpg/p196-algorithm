#!/usr/bin/env python3
"""Reuse the first complete post17 contract and preserve its original four actions."""
import argparse, hashlib, importlib.util, json, os, shutil, subprocess, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
MODULES = (
    "P196.Direct196Overflow.AZeroLowGThirdNine",
)
CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/post17"
READER = "calculation/x07_adaptive_collision/restore_accepted_objects.py"
READER_SHA = "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"
META = ("artifact.original.json", "run.original.json", "job.original.json", "receipt.json")
PHASE_LOGS = {
    "build": "strict-build-0.log",
    "replay": "official-same-object-replay-0.log",
    "endpoint_audit": "audit-imported-endpoints-0.log",
}
SOURCE_REPAIRS = (
    {
        "module": "P196.Direct196Overflow.AZeroLowGThirdNineRoot",
        "old_sha256": "b9c0defb031acfec1cb7b4ed8d8a6245fdd1cae900a6b1b86d8c4f5d872d002b",
        "new_sha256": "fcae0fe6ac6535d71373c367875fe7aa6612ba677fc88373771c14963f3c78a5",
        "audit_sha256": "c4981416839bf9f349b9de2ccd2005b4775df4276d21dbbc64364e3db0c2e8cc",
    },
    {
        "module": "P196.Direct196Overflow.AZeroLowGUpperSeven",
        "old_sha256": "b467eac99ba17943205512e9dbb1445b17337634dffd698d044c7fa3c39690ba",
        "new_sha256": "033aade6137266f0c5aef9704cd68fb73ba285e80e16545987f8f3782699d491",
        "audit_sha256": "3c466f413ec17ee7598907e5ac3227ca879a13a7c16da2fb0ec72ac4eebcea56",
    },
    {
        "module": "P196.Direct196Overflow.AZeroLowHUpperNine",
        "old_sha256": "c03f86b64cec4d150a983a0a6870cbdcd5291824fc45779da90b6ac6c2488353",
        "new_sha256": "e98c0a4b1fcfdb3a98f7bb5fb2b225f4e9959dadb0af9f78b3663197ad53a277",
        "audit_sha256": "2ba3cfd4b2c99772edaf512e5cf93550cab93fa975c66fd54916cca2d972be29",
    },
    {
        "module": "P196.Direct196Overflow.AZeroLowHDoubleNine",
        "old_sha256": "d4319354d1c431a83c2010b69b5292cf9fda87fdcbacf56914c536d50dada496",
        "new_sha256": "537d6f3c78ebcfc2779ac11a84ad0dd07073c06dce119594297dc141402e1f04",
        "audit_sha256": "7da8dfbd126d07ac819d7bcd9b0f8e2cec57edf5fc8789bc47a9a584b9849640",
    },
)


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

def check_api(a, r, j, expected):
    need(a["id"] == expected["artifact_id"] and a["name"] == expected["artifact_name"] and
         a["size_in_bytes"] == expected["artifact_bytes"] and
         a["digest"] == "sha256:" + expected["artifact_sha256"] and not a["expired"] and
         a["workflow_run"]["id"] == expected["run_id"] and
         a["workflow_run"]["head_sha"] == expected["source_commit"], "exact artifact origin")
    need(r["id"] == expected["run_id"] and r["head_sha"] == expected["source_commit"] and
         r["run_attempt"] == 1 and r["status"] == "completed" and
         r["conclusion"] == expected["conclusion"], "exact original run")
    need(j["id"] == expected["job_id"] and j["run_id"] == expected["run_id"] and
         j["status"] == "completed" and j["conclusion"] == expected["conclusion"], "exact original job")

def validate_contracts(records, old_policy, runtime, policy):
    r = policy["resume_completed"]
    order = list(MODULES)
    need(r["modules"] == order and policy["target_order"][:1] == order,
         "exact one completed first target")
    need(r["source_repairs"] == list(SOURCE_REPAIRS), "only four declared remaining-source repairs")
    full = records["execution.json"]
    need(full["source_commit"] == r["original"]["source_commit"] and
         str(full["run_id"]) == str(r["original"]["run_id"]) and full["run_attempt"] == 1 and
         full["policy_sha256"] == r["original_policy_sha256"] and
         full["status"] == "FAILED_INCOMPLETE" and
         full["active_target"] == policy["target_order"][1],
         "retain original later-target failure and identity")
    need(full["target_order"] == policy["target_order"] and
         full["completed_targets"] == order and full["completed_full_type_audits"] == order and
         set(full["targets"]) == set(order) and
         full["fresh_native_modules"] == order and full["reused_native_modules"] == [],
         "only one original completed contract")
    need(full["accepted_inputs"] == 314 and
         full["accepted_provenance_counts"] == {
             "original_history_native_ledger":218,
             "original_Gate12_official_report":69,
             "original_Follower11_isolated_contract":2,
             "original_Local18_isolated_contract":8,
             "original_CentreLoop_isolated_contract":1,
             "original_Suffix19_isolated_contract":6,
             "original_NineRuns17_isolated_contract":10} and
         full["utility_sha256"] == policy["utility_sha256"] and
         full["canonical_full_gate_pass"] is False and
         full["native_ledger_entries_created"] is False and
         full["accepted_dependency_compilation"] is False and
         full["accepted_dependency_replay"] is False, "same original isolated contract")
    need(full["new_mathematical_targets"] == policy["new_mathematical_modules"] and
         full["context_revalidation_targets"] == policy["context_revalidation_modules"] and
         full["cumulative_source_successors"] == policy["cumulative_successor_modules"] and
         full["p196_status"] == "UNDECIDED",
         "same mathematical and context accounting")
    need(runtime["status"] == "passed" and
         runtime["compiler_sha256"] == policy["runtime"]["compiler_sha256"] and
         runtime["checker_sha256"] == policy["runtime"]["checker_sha256"],
         "same original compiler and official checker")
    for key in ("utility_sha256", "original", "global_original", "prior_acceptance",
                "runtime", "limits", "required_original_modules", "required_history_modules",
                "required_follower_modules", "isolated_packages", "scope", "target_order",
                "new_mathematical_modules", "context_revalidation_modules", "audit_contract",
                "required_local_modules", "local_carry_package", "local_carry_helper_path",
                "required_centre_modules", "centre_loop_package", "centre_loop_helper_path",
                "required_suffix_modules", "suffix_package", "suffix_helper_path",
                "required_nine_modules", "nine_runs_package", "nine_runs_helper_path",
                "cumulative_successor_modules", "context_bindings_file", "context_bindings_sha256"):
        need(old_policy[key] == policy[key], "same original proof environment: " + key)
    old_targets = {name:dict(binding) for name,binding in old_policy["targets"].items()}
    for repair in SOURCE_REPAIRS:
        repaired = repair["module"]
        need(repaired not in order and
             old_targets[repaired]["source_sha256"] == repair["old_sha256"] and
             policy["targets"][repaired]["source_sha256"] == repair["new_sha256"],
             "declared exact unaccepted-source change")
        need(old_targets[repaired]["audit_sha256"] ==
             policy["targets"][repaired]["audit_sha256"] == repair["audit_sha256"],
             "unchanged full-type source for the equality-bound repair")
        old_targets[repaired]["source_sha256"] = repair["new_sha256"]
    need(old_targets == policy["targets"],
         "all thirty-six source/type contracts unchanged except the equality-bound expressions")
    leaves = {}
    for index, name in enumerate(order):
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
        leaves[name] = leaf
    return leaves

def fixed_members():
    text = {
        "targets/01_AZeroLowGThirdNineRoot/strict-build-0.log",
        "execution.json",
        "accepted_inputs.json",
        "policy.json",
        "intake.json",
        "accepted_input_origin_receipt.json",
        "runtime.json",
        "original_pins.json",
        "parsed_imports.json",
        "targets/01_AZeroLowGThirdNineRoot/execution.json",
        "audits/AZeroLowGThirdNineRoot.lean",
        "payload/sources/P196/Direct196Overflow/AZeroLowGThirdNineRoot.lean",
    }
    binary = set()
    for index, name in enumerate(MODULES):
        short = name.rsplit(".",1)[1]
        prefix = "targets/" + str(index).zfill(2) + "_" + short + "/"
        for filename in ("target-0.json","execution.json","strict-build-0.log",
                         "official-same-object-replay-0.log","audit-imported-endpoints-0.log",
                         "AuditTarget0.lean","explicit-full-type-and-axiom-audit.log"):
            text.add(prefix + filename)
        text.add("audits/" + short + ".lean")
        text.add("payload/sources/" + name.replace(".","/") + ".lean")
        binary.add("payload/lib/" + name.replace(".","/") + ".olean")
    return text, binary

def validate_saved(root, out, policy, object_required=True):
    r = policy["resume_completed"]
    base, original = out / "complete_resume", out / "complete_resume/original"
    archive = base / "original-outputs.zip"
    need(sha(archive) == r["transport"]["artifact_sha256"] and
         archive.stat().st_size == r["transport"]["artifact_bytes"],
         "exact original transport ZIP")
    text, binary = fixed_members()
    need(len(text) == 21 and len(binary) == 1 and
         set(r["files"]) == text | binary, "exact twenty-two original inputs")
    expected = text | binary | set(META)
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        need(len(names) == len(set(names)) and len(names) <= 100 and
             {x.filename for x in z.infolist() if not x.is_dir()} == expected,
             "complete unique original output set")
        for name in expected:
            path = original / name
            need(path.is_file() and not path.is_symlink(), "original member present")
            info = z.getinfo(name)
            limit = 16 * 1048576 if name in binary else 1048576
            need(info.file_size <= limit, "bounded original member")
            with z.open(name) as stream:
                h = hashlib.sha256()
                for block in iter(lambda: stream.read(1048576), b""):
                    h.update(block)
            need(info.file_size == path.stat().st_size and h.hexdigest() == sha(path),
                 "unchanged original member: " + name)
            if name in r["files"]:
                pin = r["files"][name]
                need(path.stat().st_size == pin["bytes"] and sha(path) == pin["sha256"],
                     "fixed original bytes: " + name)
    exported, origin = read_json(original / "receipt.json"), r["original"]
    need(exported["status"] == "EXACT_FAILED_RUN_OUTPUTS_EXTRACTED" and
         exported["source_commit"] == origin["source_commit"] and
         exported["run_id"] == origin["run_id"] and exported["job_id"] == origin["job_id"] and
         exported["artifact_id"] == origin["artifact_id"] and
         exported["artifact_sha256"] == origin["artifact_sha256"] and
         exported["artifact_bytes"] == origin["artifact_bytes"] and
         exported["Lean_invocations"] == 0 and exported["ledger_writes"] == 0 and
         exported["ref_updates"] == 0 and exported["new_acceptance_claimed"] is False,
         "exact read-only original-output transport")
    observed = {x["member"].removeprefix("post17-36-isolated/"):
        {"bytes":x["bytes"],"sha256":x["sha256"]} for x in exported["members"]}
    need(len(exported["members"]) == 22 and observed == r["files"],
         "all original exported identities")
    check_api(read_json(original / "artifact.original.json"),
        read_json(original / "run.original.json"),read_json(original / "job.original.json"),origin)
    for kind in ("original","transport"):
        check_api(read_json(base / ("api-" + kind + "-artifact.json")),
            read_json(base / ("api-" + kind + "-run.json")),
            read_json(base / ("api-" + kind + "-job.json")),r[kind])
    need((original / "accepted_inputs.json").read_bytes() ==
         (out / "accepted_inputs.json").read_bytes(), "same complete314 accepted inputs")
    need(sha(original / "policy.json") == r["original_policy_sha256"],
         "exact original policy")
    records = {name:read_json(original / name) for name in text if name.endswith(".json")}
    leaves = validate_contracts(records,records["policy.json"],records["runtime.json"],policy)
    utility = load_pinned(root,policy["utility_path"],policy["utility_sha256"],
                          "unchanged_complete_contract_parser")
    for index, name in enumerate(MODULES):
        b, pin = policy["targets"][name], r["targets"][name]
        prefix = "targets/" + str(index).zfill(2) + "_" + name.rsplit(".",1)[1] + "/"
        native = records[pin["target_receipt"]]
        source, audit = out / "payload" / b["source"], out / pin["audit_source"]
        need(source.is_file() and not source.is_symlink() and
             source.read_bytes() == (original / pin["source_member"]).read_bytes() and
             sha(root / b["source_file"]) == sha(source) == pin["source_sha256"],
             "same current source")
        need(audit.is_file() and not audit.is_symlink() and
             audit.read_bytes() == (original / pin["audit_source"]).read_bytes() and
             sha(root / b["audit_file"]) == sha(audit) == pin["audit_sha256"],
             "same complete expected-type source")
        generated_audit = original / prefix / "AuditTarget0.lean"
        need(sha(generated_audit) == native["audit_source_sha256"] and
             generated_audit.read_text() == "import " + name + "\n" +
                "".join("#print axioms " + e + "\n" for e in b["endpoints"]),
             "same original imported endpoint audit")
        for key in ("build","endpoint_audit"):
            log = original / prefix / PHASE_LOGS[key]
            need(sha(log) == native[key]["log_sha256"] and
                 utility.audit_axioms(log.read_text(),b["endpoints"]) == pin["expected_axioms"],
                 "same original successful native axiom log")
        full_log = original / pin["audit_log"]
        need(utility.audit_axioms(full_log.read_text(),b["endpoints"]) == pin["expected_axioms"],
             "same original complete-type axiom log")
        need(sha(original / pin["object_member"]) == pin["object_sha256"],
             "same original compiled object")
        if object_required:
            obj = out / "payload" / b["object"]
            need(obj.is_file() and not obj.is_symlink() and sha(obj) == pin["object_sha256"],
                 "same staged original object")
    return leaves

def stage_record(policy, leaves):
    r = policy["resume_completed"]
    return {"status":"ORIGINAL_COMPLETE_TARGETS_STAGED_NO_LEAN",
        "source_commit":os.environ["GITHUB_SHA"],"policy_sha256":os.environ["PINS_SHA256"],
        "modules":list(MODULES),"bindings":{name:{
            "source_sha256":leaves[name]["source_sha256"],
            "object_sha256":leaves[name]["object_sha256"],
            "audit_sha256":leaves[name]["full_type_audit_sha256"],
            "original_receipt_sha256":leaves[name]["receipt_sha256"]} for name in MODULES},
        "original_run":r["original"]["run_id"],"transport_run":r["transport"]["run_id"],
        "original_whole_gate_status":"FAILED_INCOMPLETE",
        "current_accepted_dependency_count":314,"original_completed_actions":4,
        "native_phases_repeated":False,"full_type_audits_repeated":False,
        "Lean_invocations":0,"ledger_writes":0,"traces_created":False,
        "new_mathematical_acceptance_claimed":False}

def validate_staged(root, out, policy):
    leaves = validate_saved(root,out,policy)
    need(read_json(out / "complete_resume/receipt.json") == stage_record(policy,leaves),
         "exact current read-only complete-contract staging")
    return leaves

def fixed_inputs(out):
    return {p:sha(p) for p in (out / "complete_resume").rglob("*") if p.is_file()}

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--policy",required=True)
    parser.add_argument("--out",required=True)
    args = parser.parse_args()
    root, out = Path.cwd().resolve(), Path(args.out).resolve()
    policy_path = Path(args.policy).resolve()
    policy = read_json(policy_path)
    need(os.environ["GITHUB_REPOSITORY"] == policy["repository"] and
         os.environ["GITHUB_REF_NAME"] == policy["branch"] and
         os.environ["GITHUB_RUN_ATTEMPT"] == "1" and
         subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip() ==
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
    need(sha(Path(__file__)) == policy["program_sha256"][CONTROL + "/resume_completed.py"],
         "pinned complete-contract staging program")
    reader = load_pinned(root,READER,READER_SHA,"unchanged_complete_contract_reader")
    base = out / "complete_resume"
    need(not base.exists(), "fresh original completed-contract staging")
    base.mkdir()
    r = policy["resume_completed"]
    api = "https://api.github.com/repos/" + policy["repository"]
    for kind in ("original","transport"):
        cfg, got = r[kind], {}
        for label, path in (("artifact","/actions/artifacts/" + str(cfg["artifact_id"])),
                            ("run","/actions/runs/" + str(cfg["run_id"])),
                            ("job","/actions/jobs/" + str(cfg["job_id"]))):
            raw = reader.get(api + path)
            (base / ("api-" + kind + "-" + label + ".json")).write_bytes(raw)
            got[label] = json.loads(raw)
        check_api(got["artifact"],got["run"],got["job"],cfg)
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
    text, binary = fixed_members()
    expected = text | binary | set(META)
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
    leaves = validate_saved(root,out,policy,object_required=False)
    for name in MODULES:
        pin, binding = r["targets"][name], policy["targets"][name]
        obj = out / "payload" / binding["object"]
        need(not obj.exists() and not obj.is_symlink(), "never replace any original object")
        obj.parent.mkdir(parents=True,exist_ok=True)
        with (original / pin["object_member"]).open("rb") as source, obj.open("xb") as target:
            shutil.copyfileobj(source,target,length=1048576)
        need(sha(obj) == pin["object_sha256"], "exact completed object copied")
        obj.chmod(0o444)
    record = stage_record(policy,leaves)
    (base / "receipt.json").write_text(json.dumps(record,indent=2,sort_keys=True) + "\n")
    validate_staged(root,out,policy)
    print(json.dumps(record,sort_keys=True),flush=True)

if __name__ == "__main__":
    main()

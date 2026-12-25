#!/usr/bin/env python3
"""Reuse five original contracts across three preserved native attempts; run no Lean."""
import argparse, hashlib, importlib.util, json, os, shutil, subprocess, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
PRIOR_MODULES = (
    "P196.Direct196Overflow.AZeroSavedExitTwoColumn",
    "P196.Direct196Overflow.AZeroSavedExitActual",
)
FRESH_ORIGINAL_MODULES = (
    "P196.Direct196Overflow.AZeroLowGSmallDelay",
    "P196.Direct196Overflow.AZeroLowGSmallDelayActual",
    "P196.Direct196Overflow.AZeroBinaryTailFifteenCenter",
)
MODULES = PRIOR_MODULES + FRESH_ORIGINAL_MODULES
CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/centre_loop"
READER = "calculation/x07_adaptive_collision/restore_accepted_objects.py"
READER_SHA = "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"
META = ("artifact.original.json", "run.original.json", "job.original.json", "receipt.json")
PHASE_LOGS = {
    "build": "strict-build-0.log",
    "replay": "official-same-object-replay-0.log",
    "endpoint_audit": "audit-imported-endpoints-0.log",
}
SOURCE_REPAIRS = [
    {
        "module": "P196.Direct196Overflow.AZeroBinaryTailFifteenActualCenter",
        "old_sha256": "1ce447b110224113a9ef09773271f7c5c0b3304701b18dc35e8cf56ceeaef51d",
        "new_sha256": "53b8073f2151a9f137b7a2986dba7bb0ff45e7bd097f92f6c974bae78cef003c"
    },
    {
        "module": "P196.Direct196Overflow.AZeroBinaryTailSevenActualCenter",
        "old_sha256": "779ffd5121a03dd699b047c3d5d3a4e2a8a57c2c3c3e1957535ea4844a6f1a0c",
        "new_sha256": "073fd0d09cfa6920bc920f50f16aff4e9572b872e14a1ad8286658e714789054"
    },
    {
        "module": "P196.Direct196Overflow.AZeroComplementaryActualCenter",
        "old_sha256": "7abd8f7e77ccc44931bd3a63c463db2d8f09f1bd942632400e8a914172301624",
        "new_sha256": "7a5dcbf3987264e29e5cac8ad96a01038638ccaa23c43bb8c42f77ecbb51696c"
    },
    {
        "module": "P196.Direct196Overflow.AZeroOuterElevenActualCenter",
        "old_sha256": "9f478d567d17781efb38143a1960b004ea089591b8ba0997e73aba1d434f447d",
        "new_sha256": "2084d7cb11db5a8b8af6644bd587f3d0d2e6fdb6a30925a3dde8443d4b81c3eb"
    }
]
PREVIOUS = CONTROL + "/resume_final.py"
PREVIOUS_SHA = "0567246e183ad080b1e38122dff2925266408933e9c510d1b2ddd0514b59881f"
PACKAGES = "calculation/direct196_odd_overflow_5c8c/isolated/ten_layer/accepted_packages.py"
PACKAGES_SHA = "600af0399636791a3e92071b005ae7445a9becd0106ae7e1becd76dc660f1bf6"
TRANSPORT_BYTES = 2045666
TRANSPORT_SHA = "2c0acb89a1fde3a9b9e5dd61ec32113dc32ce67dfc456deff8733038323ec311"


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

def check_transport_spec(spec):
    need(spec["artifact_bytes"] == TRANSPORT_BYTES and
         spec["artifact_sha256"] == TRANSPORT_SHA,
         "fixed reviewed transport size and digest")

def load_previous(root, policy):
    need(policy["program_sha256"][PREVIOUS] == PREVIOUS_SHA, "unchanged two-contract validator")
    return load_pinned(root, PREVIOUS, PREVIOUS_SHA, "original_two_contract_validator")

def validate_contracts(records, old_policy, runtime, policy, prior_records, previous,
                       earliest_records, earliest):
    r = policy["resume_five"]
    order = list(MODULES)
    need(r["modules"] == order and policy["target_order"][:5] == order,
         "exact five completed first targets")
    need(r["source_repairs"] == SOURCE_REPAIRS, "only four declared namespace repairs")
    full = records["execution.json"]
    need(full["source_commit"] == r["original"]["source_commit"] and
         str(full["run_id"]) == str(r["original"]["run_id"]) and full["run_attempt"] == 1 and
         full["policy_sha256"] == r["original_policy_sha256"] and
         full["status"] == "FAILED_INCOMPLETE" and
         full["active_target"] == policy["target_order"][5],
         "retain original later-target failure and identity")
    need(full["target_order"] == policy["target_order"] and
         full["completed_targets"] == order and full["completed_full_type_audits"] == order and
         set(full["targets"]) == set(order) and
         full["reused_native_modules"] == list(PRIOR_MODULES) and
         full["fresh_native_modules"] == list(FRESH_ORIGINAL_MODULES) and
         full["targets"] == r["expected_original_targets"],
         "two reused and three fresh original complete contracts")
    need(full["accepted_inputs"] == 8 and
         full["accepted_provenance_counts"] == {
             "original_history_native_ledger":4,
             "original_Follower11_isolated_contract":1,
             "original_Local18_isolated_contract":3} and
         full["utility_sha256"] == policy["utility_sha256"] and
         full["canonical_full_gate_pass"] is False and
         full["native_ledger_entries_created"] is False and
         full["accepted_dependency_compilation"] is False and
         full["accepted_dependency_replay"] is False, "same original isolated contract")
    need(full["new_mathematical_targets"] == policy["new_mathematical_modules"] and
         full["context_revalidation_targets"] == policy["context_revalidation_modules"],
         "same mathematical and context accounting")
    need(runtime["status"] == "passed" and
         runtime["compiler_sha256"] == policy["runtime"]["compiler_sha256"] and
         runtime["checker_sha256"] == policy["runtime"]["checker_sha256"],
         "same original compiler and official checker")
    for key in ("utility_sha256", "original", "global_original", "prior_acceptance",
                "runtime", "limits", "required_original_modules", "required_history_modules",
                "required_follower_modules", "required_local_modules", "local_carry_package",
                "local_carry_helper_path", "isolated_packages", "scope", "target_order",
                "new_mathematical_modules", "context_revalidation_modules", "audit_contract",
                "resume_completed", "resume_final"):
        need(old_policy[key] == policy[key], "same original proof environment: " + key)
    old_targets = {name:dict(binding) for name,binding in old_policy["targets"].items()}
    for repair in SOURCE_REPAIRS:
        repaired = repair["module"]
        need(repaired not in MODULES and
             old_targets[repaired]["source_sha256"] == repair["old_sha256"] and
             policy["targets"][repaired]["source_sha256"] == repair["new_sha256"],
             "declared exact unaccepted-source qualification")
        old_targets[repaired]["source_sha256"] = repair["new_sha256"]
    need(old_targets == policy["targets"],
         "all thirteen source/type contracts unchanged except four qualifications")
    for path, wanted in old_policy["program_sha256"].items():
        if path != CONTROL + "/run.py":
            need(policy["program_sha256"][path] == wanted, "unchanged prior control input")
    prior = previous.validate_contracts(prior_records, prior_records["policy.json"],
        prior_records["runtime.json"], old_policy, earliest_records, earliest)
    need(list(prior) == list(PRIOR_MODULES), "exact earlier two original contracts")
    leaves = {}
    for name in PRIOR_MODULES:
        pin = dict(r["targets"][name])
        prior_pin = dict(old_policy["resume_final"]["targets"][name])
        prior_pin.pop("origin")
        need(pin.pop("origin") == "prior_two" and pin == prior_pin,
             "same earlier source object and type pins")
        leaf = prior[name]
        expected = dict(leaf, native_verification="original_four_actions_reused",
            original_run=leaf.get("original_run",old_policy["resume_final"]["original"]["run_id"]),
            receipt="complete_resume/original/" + leaf["receipt"])
        need(full["targets"][name] == expected, "earlier original actions were reused exactly")
        leaves[name] = expected
    for index, name in enumerate(FRESH_ORIGINAL_MODULES, start=2):
        b, pin = policy["targets"][name], r["targets"][name]
        need(pin["origin"] == "current_three", "exact newer native origin")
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
            "new_mathematical_credit":name in policy["new_mathematical_modules"],
            "source_sha256":pin["source_sha256"],"object_sha256":pin["object_sha256"],
            "endpoints":b["endpoints"],"axioms":pin["expected_axioms"],
            "full_type_audit_sha256":pin["audit_sha256"],"receipt":pin["local_receipt"],
            "receipt_sha256":r["files"][pin["local_receipt"]]["sha256"]},
            "exact completed leaf receipt and accounting")
        leaves[name] = leaf
    validate_original_stages(records, prior_records, policy, leaves)
    return leaves

def validate_original_stages(records, prior_records, policy, leaves):
    current = policy["resume_five"]
    previous = policy["resume_final"]
    earliest = policy["resume_completed"]
    def expected(source, policy_sha, names, origin, native_runs):
        bindings = {}
        for name in names:
            leaf = leaves[name]
            binding = {
                "source_sha256":leaf["source_sha256"],
                "object_sha256":leaf["object_sha256"],
                "audit_sha256":leaf["full_type_audit_sha256"],
                "original_receipt_sha256":leaf["receipt_sha256"]}
            if native_runs:
                binding["original_native_run"] = leaf["original_run"]
            bindings[name] = binding
        return {"status":"ORIGINAL_COMPLETE_TARGETS_STAGED_NO_LEAN",
            "source_commit":source,"policy_sha256":policy_sha,
            "modules":list(names),"bindings":bindings,
            "original_run":origin["original"]["run_id"],
            "transport_run":origin["transport"]["run_id"],
            "original_whole_gate_status":"FAILED_INCOMPLETE",
            "current_accepted_dependency_count":8,
            "original_completed_actions":4 * len(names),
            "native_phases_repeated":False,"full_type_audits_repeated":False,
            "Lean_invocations":0,"ledger_writes":0,"traces_created":False,
            "new_mathematical_acceptance_claimed":False}
    prior_stage = expected(current["original"]["source_commit"],
        current["original_policy_sha256"],PRIOR_MODULES,previous,True)
    prior_stage.update(earlier_original_actions=4,newer_original_actions=4)
    need(records["complete_resume/receipt.json"] == prior_stage,
         "exact original two-contract staging without repeated actions")
    earliest_stage = expected(previous["original"]["source_commit"],
        previous["original_policy_sha256"],PRIOR_MODULES[:1],earliest,False)
    need(prior_records["complete_resume/receipt.json"] == earliest_stage,
         "exact original first-contract staging without repeated actions")

def fixed_members():
    text = {
        "targets/05_AZeroBinaryTailFifteenActualCenter/strict-build-0.log",
        "execution.json",
        "accepted_inputs.json",
        "policy.json",
        "intake.json",
        "accepted_input_origin_receipt.json",
        "runtime.json",
        "original_pins.json",
        "parsed_imports.json",
        "complete_resume/receipt.json",
    }
    binary = {"complete_resume/original-outputs.zip"}
    for index, name in enumerate(FRESH_ORIGINAL_MODULES, start=2):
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

def load_packages(root, policy):
    need(policy["program_sha256"][PACKAGES] == PACKAGES_SHA,
         "unchanged original-package parser")
    return load_pinned(root, PACKAGES, PACKAGES_SHA, "unchanged_native_package_parser")

def export_config(spec):
    return {"original":spec["original"], "files":spec["files"],
        "prefix":"centreloop-isolated/", "export_status":"EXACT_PARTIAL_RUN_OUTPUTS_EXTRACTED"}

def check_saved_api(base, label, spec):
    check_api(read_json(base / ("api-" + label + "-artifact.json")),
        read_json(base / ("api-" + label + "-run.json")),
        read_json(base / ("api-" + label + "-job.json")), spec)

def validate_saved(root, out, policy, object_required=True):
    r = policy["resume_five"]
    base, original = out / "complete_resume", out / "complete_resume/original"
    archive = base / "original-outputs.zip"
    check_transport_spec(r["transport"])
    need(archive.is_file() and not archive.is_symlink() and
         archive.stat().st_size == TRANSPORT_BYTES and sha(archive) == TRANSPORT_SHA,
         "exact authenticated five-contract transport")
    text, binary = fixed_members()
    need(len(text) == 37 and len(binary) == 4 and set(r["files"]) == text | binary,
         "fixed three newer contracts and nested earlier-two archive")
    packages = load_packages(root, policy)
    records = packages.unpack_fixed(archive, original, r["files"], False)
    packages.validate_export(original, export_config(r), check_api)
    old_policy = records["policy.json"]
    need(sha(original / "policy.json") == r["original_policy_sha256"] and
         sha(original / "execution.json") == r["original_execution_sha256"],
         "exact immediate original policy and failure record")
    previous = load_previous(root, policy)
    prior_spec = old_policy["resume_final"]
    need(prior_spec == policy["resume_final"], "unchanged earlier-two descriptor")
    prior_archive = original / "complete_resume/original-outputs.zip"
    prior_dir = original / "complete_resume/original"
    need(prior_archive.is_file() and not prior_archive.is_symlink() and
         prior_archive.stat().st_size == prior_spec["transport"]["artifact_bytes"] and
         sha(prior_archive) == prior_spec["transport"]["artifact_sha256"],
         "same nested earlier-two ZIP")
    prior_text, prior_binary = previous.fixed_members()
    need(len(prior_text) == 19 and len(prior_binary) == 2 and
         set(prior_spec["files"]) == prior_text | prior_binary,
         "fixed earlier-two archive inputs")
    prior_records = packages.unpack_fixed(prior_archive, prior_dir, prior_spec["files"], False)
    need(sha(prior_dir / "policy.json") == prior_spec["original_policy_sha256"] and
         sha(prior_dir / "execution.json") == prior_spec["original_execution_sha256"],
         "exact earlier-two policy and failed whole execution")
    packages.validate_export(prior_dir, export_config(prior_spec), check_api)
    earliest = previous.load_previous(root, old_policy)
    earliest_spec = prior_records["policy.json"]["resume_completed"]
    need(earliest_spec == old_policy["resume_completed"] == policy["resume_completed"],
         "unchanged earliest original descriptor")
    earliest_archive = prior_dir / "complete_resume/original-outputs.zip"
    earliest_dir = prior_dir / "complete_resume/original"
    need(earliest_archive.is_file() and not earliest_archive.is_symlink() and
         earliest_archive.stat().st_size == earliest_spec["transport"]["artifact_bytes"] and
         sha(earliest_archive) == earliest_spec["transport"]["artifact_sha256"],
         "same nested earliest original ZIP")
    earliest_text, earliest_binary = earliest.fixed_members()
    need(len(earliest_text) == 18 and len(earliest_binary) == 1 and
         set(earliest_spec["files"]) == earliest_text | earliest_binary,
         "fixed earliest original inputs")
    earliest_records = packages.unpack_fixed(earliest_archive, earliest_dir,
                                             earliest_spec["files"], False)
    need(sha(earliest_dir / "policy.json") == earliest_spec["original_policy_sha256"],
         "exact earliest original policy")
    packages.validate_export(earliest_dir, export_config(earliest_spec), check_api)
    for label, spec in (("original",r["original"]), ("transport",r["transport"]),
                        ("prior-original",prior_spec["original"]),
                        ("prior-transport",prior_spec["transport"]),
                        ("earliest-original",earliest_spec["original"]),
                        ("earliest-transport",earliest_spec["transport"])):
        check_saved_api(base, label, spec)
    need((original / "accepted_inputs.json").read_bytes() ==
         (prior_dir / "accepted_inputs.json").read_bytes() ==
         (earliest_dir / "accepted_inputs.json").read_bytes() ==
         (out / "accepted_inputs.json").read_bytes(), "same eight original dependency inputs")
    leaves = validate_contracts(records, old_policy, records["runtime.json"], policy,
                                 prior_records, previous, earliest_records, earliest)
    utility = load_pinned(root, policy["utility_path"], policy["utility_sha256"],
                          "unchanged_3207_original_contract_audit")
    for name in MODULES:
        binding, pin = policy["targets"][name], r["targets"][name]
        if name in previous.PRIOR_MODULES:
            view, original_records = earliest_dir, earliest_records
        elif name in PRIOR_MODULES:
            view, original_records = prior_dir, prior_records
        else:
            view, original_records = original, records
        original_policy = original_records["policy.json"]
        native = original_records[pin["target_receipt"]]
        local = original_records[pin["local_receipt"]]
        axioms = packages.native_actions(name, native, local, original_policy,
                                          original_records["runtime.json"], view, utility)
        need(axioms == pin["expected_axioms"] == leaves[name]["axioms"] and
             sha(view / pin["local_receipt"]) == leaves[name]["receipt_sha256"],
             "exact original local four-action receipt and axiom map")
        source, audit = out / "payload" / binding["source"], out / pin["audit_source"]
        need(source.is_file() and not source.is_symlink() and
             source.read_bytes() == (view / pin["source_member"]).read_bytes() and
             sha(source) == sha(root / binding["source_file"]) == pin["source_sha256"],
             "same current source as original native proof")
        need(audit.is_file() and not audit.is_symlink() and
             audit.read_bytes() == (view / pin["audit_source"]).read_bytes() and
             sha(audit) == sha(root / binding["audit_file"]) == pin["audit_sha256"],
             "same complete expected-type audit")
        need(sha(view / pin["object_member"]) == pin["object_sha256"] ==
             leaves[name]["object_sha256"], "exact original compiled object")
        if object_required:
            obj = out / "payload" / binding["object"]
            need(obj.is_file() and not obj.is_symlink() and sha(obj) == pin["object_sha256"],
                 "same staged original object")
    return leaves

def stage_record(policy, leaves):
    r = policy["resume_five"]
    return {"status":"ORIGINAL_COMPLETE_TARGETS_STAGED_NO_LEAN",
        "source_commit":os.environ["GITHUB_SHA"],"policy_sha256":os.environ["PINS_SHA256"],
        "modules":list(MODULES),"bindings":{name:{
            "source_sha256":leaves[name]["source_sha256"],
            "object_sha256":leaves[name]["object_sha256"],
            "audit_sha256":leaves[name]["full_type_audit_sha256"],
            "original_receipt_sha256":leaves[name]["receipt_sha256"],
            "original_native_run":leaves[name].get("original_run",r["original"]["run_id"])}
            for name in MODULES},
        "original_run":r["original"]["run_id"],"transport_run":r["transport"]["run_id"],
        "original_whole_gate_status":"FAILED_INCOMPLETE",
        "current_accepted_dependency_count":8,"original_completed_actions":20,
        "earlier_original_actions":8,"newer_original_actions":12,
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
    need(sha(Path(__file__)) == policy["program_sha256"][CONTROL + "/resume_five.py"],
         "pinned complete-contract staging program")
    reader = load_pinned(root,READER,READER_SHA,"unchanged_complete_contract_reader")
    base = out / "complete_resume"
    need(not base.exists(), "fresh original completed-contract staging")
    base.mkdir()
    r = policy["resume_five"]
    api = "https://api.github.com/repos/" + policy["repository"]
    origins = {"original":r["original"], "transport":r["transport"],
        "prior-original":policy["resume_final"]["original"],
        "prior-transport":policy["resume_final"]["transport"],
        "earliest-original":policy["resume_completed"]["original"],
        "earliest-transport":policy["resume_completed"]["transport"]}
    for kind, cfg in origins.items():
        got = {}
        for label, path in (("artifact","/actions/artifacts/" + str(cfg["artifact_id"])),
                            ("run","/actions/runs/" + str(cfg["run_id"])),
                            ("job","/actions/jobs/" + str(cfg["job_id"]))):
            raw = reader.get(api + path)
            (base / ("api-" + kind + "-" + label + ".json")).write_bytes(raw)
            got[label] = json.loads(raw)
        check_api(got["artifact"],got["run"],got["job"],cfg)
    cfg = r["transport"]
    check_transport_spec(cfg)
    raw = reader.get(api + "/actions/artifacts/" + str(cfg["artifact_id"]) + "/zip")
    need(len(raw) == cfg["artifact_bytes"] and hashlib.sha256(raw).hexdigest() ==
         cfg["artifact_sha256"], "complete authenticated transport bytes")
    archive = base / "original-outputs.zip"
    archive.write_bytes(raw)
    del raw
    original = base / "original"
    original.mkdir()
    text, binary = fixed_members()
    need(set(r["files"]) == text | binary, "fixed original-file scope")
    packages = load_packages(root, policy)
    records = packages.unpack_fixed(archive, original, r["files"], True)
    need(sha(original / "policy.json") == r["original_policy_sha256"] and
         sha(original / "execution.json") == r["original_execution_sha256"],
         "exact immediate original metadata before nested import")
    prior_spec = policy["resume_final"]
    need(records["policy.json"]["resume_final"] == prior_spec,
         "same immutable earlier-two descriptor")
    prior_archive = original / "complete_resume/original-outputs.zip"
    need(prior_archive.stat().st_size == prior_spec["transport"]["artifact_bytes"] and
         sha(prior_archive) == prior_spec["transport"]["artifact_sha256"],
         "exact earlier-two archive before import")
    prior_dir = original / "complete_resume/original"
    prior_dir.mkdir()
    prior_records = packages.unpack_fixed(prior_archive, prior_dir, prior_spec["files"], True)
    need(sha(prior_dir / "policy.json") == prior_spec["original_policy_sha256"] and
         sha(prior_dir / "execution.json") == prior_spec["original_execution_sha256"],
         "exact earlier-two metadata before earliest import")
    earliest_spec = policy["resume_completed"]
    need(prior_records["policy.json"]["resume_completed"] == earliest_spec ==
         records["policy.json"]["resume_completed"], "same immutable earliest descriptor")
    earliest_archive = prior_dir / "complete_resume/original-outputs.zip"
    need(earliest_archive.stat().st_size == earliest_spec["transport"]["artifact_bytes"] and
         sha(earliest_archive) == earliest_spec["transport"]["artifact_sha256"],
         "exact earliest archive before import")
    earliest_dir = prior_dir / "complete_resume/original"
    earliest_dir.mkdir()
    packages.unpack_fixed(earliest_archive, earliest_dir, earliest_spec["files"], True)
    leaves = validate_saved(root,out,policy,object_required=False)
    for name in MODULES:
        pin, binding = r["targets"][name], policy["targets"][name]
        obj = out / "payload" / binding["object"]
        need(not obj.exists() and not obj.is_symlink(), "never replace any original object")
        obj.parent.mkdir(parents=True,exist_ok=True)
        if name == PRIOR_MODULES[0]:
            view = earliest_dir
        elif name in PRIOR_MODULES:
            view = prior_dir
        else:
            view = original
        with (view / pin["object_member"]).open("rb") as source, obj.open("xb") as target:
            shutil.copyfileobj(source,target,length=1048576)
        need(sha(obj) == pin["object_sha256"], "exact completed object copied")
        obj.chmod(0o444)
    record = stage_record(policy,leaves)
    (base / "receipt.json").write_text(json.dumps(record,indent=2,sort_keys=True) + "\n")
    validate_staged(root,out,policy)
    print(json.dumps(record,sort_keys=True),flush=True)

if __name__ == "__main__":
    main()

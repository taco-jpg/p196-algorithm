#!/usr/bin/env python3
"""Reuse thirty-three original contracts across twelve preserved native attempts; run no Lean."""
import argparse, hashlib, importlib.util, json, os, shutil, subprocess, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
PRIOR_MODULES = (
    "P196.Direct196Overflow.AZeroLowGThirdNine",
    "P196.Direct196Overflow.AZeroLowGThirdNineRoot",
    "P196.Direct196Overflow.AZeroLowGThirdNineRootActual",
    "P196.Direct196Overflow.AZeroLowGUpperSeven",
    "P196.Direct196Overflow.AZeroLowGUpperSevenActual",
    "P196.Direct196Overflow.AZeroLowGUpperSix",
    "P196.Direct196Overflow.AZeroLowGUpperSixActual",
    "P196.Direct196Overflow.AZeroLowGUpperSixNext",
    "P196.Direct196Overflow.AZeroLowGUpperSixNextActual",
    "P196.Direct196Overflow.AZeroLowMiddleDelay",
    "P196.Direct196Overflow.AZeroLowGUpperSixFirstLow",
    "P196.Direct196Overflow.AZeroLowGUpperSixFirstLowActual",
    "P196.Direct196Overflow.AZeroElevenFourTail",
    "P196.Direct196Overflow.AZeroElevenFourTailActual",
    "P196.Direct196Overflow.AZeroLowGUpperSixCorrelated",
    "P196.Direct196Overflow.AZeroLowGUpperSixCorrelatedActual",
    "P196.Direct196Overflow.AZeroBalanceZeroNext",
    "P196.Direct196Overflow.AZeroUpperResetExclusion",
    "P196.Direct196Overflow.AZeroLowHUpperNine",
    "P196.Direct196Overflow.AZeroLowHDoubleNine",
    "P196.Direct196Overflow.AZeroLowHUpperFour",
    "P196.Direct196Overflow.AZeroHighIResetNext",
    "P196.Direct196Overflow.AZeroHighIResetSevenContinuation",
    "P196.Direct196Overflow.AZeroHighIResetFourContinuation",
    "P196.Direct196Overflow.AZeroFourFollowerZero",
    "P196.Direct196Overflow.AZeroZeroDelayFourteen",
    "P196.Direct196Overflow.AZeroFourteenNineNext",
    "P196.Direct196Overflow.AZeroLowHUpperNineActual",
    "P196.Direct196Overflow.AZeroLowHDoubleNineActual",
    "P196.Direct196Overflow.AZeroLowHUpperFourActual",
)
FRESH_ORIGINAL_MODULES = (
    "P196.Direct196Overflow.AZeroSevenRetainedContinuation",
    "P196.Direct196Overflow.AZeroSevenRetainedZeroContinuation",
    "P196.Direct196Overflow.AZeroSevenRetainedTwoTrap",
)
MODULES = PRIOR_MODULES + FRESH_ORIGINAL_MODULES
CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/post17"
READER = "calculation/x07_adaptive_collision/restore_accepted_objects.py"
READER_SHA = "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"
META = ("artifact.original.json", "run.original.json", "job.original.json", "receipt.json")
PHASE_LOGS = {
    "build": "strict-build-0.log",
    "replay": "official-same-object-replay-0.log",
    "endpoint_audit": "audit-imported-endpoints-0.log",
}
SOURCE_REPAIR = {
    "module": "P196.Direct196Overflow.AZeroSevenRetainedLocalLoop",
    "old_sha256": "5e7dae09e997457069fa9ea53b8d17337f3cac2c35ea648d505528e1d2fda089",
    "new_sha256": "09c058f5bb861d8a22e93dfe9711a87aa5c5986bce1c5697c53d687a8e8314be"
}
SOURCE_NORMALIZATIONS = []
PREVIOUS = CONTROL + "/resume_thirty.py"
PREVIOUS_SHA = "af7fb345f533e5a2493312ab94669bbcd8016b7f646cfb7ca0fc616c7f0b43ea"
PACKAGES = "calculation/direct196_odd_overflow_5c8c/isolated/ten_layer/accepted_packages.py"
PACKAGES_SHA = "600af0399636791a3e92071b005ae7445a9becd0106ae7e1becd76dc660f1bf6"
TRANSPORT_BYTES = 18797714
TRANSPORT_SHA = "5ba9ff56320e0b13dbc0b2eb0763333e511d7fb17df660d467217e07486e3693"


NESTED_MEMBER = "complete_resume/original-outputs.zip"
NESTED_BYTES = 16782031
NESTED_SHA = "975856002456a94d634c962361172be229ede65495b67682744ba50d5b91932c"

def unpack_exact_outer_container(archive, dest, files, create, packages):
    need, checked_name = packages.need, packages.checked_name
    digest, jread = packages.digest, packages.jread
    META, CHUNK = packages.META, packages.CHUNK
    need(files.get(NESTED_MEMBER) == {"bytes": NESTED_BYTES, "sha256": NESTED_SHA},
         "one exact historical container pin")
    expected = set(files) | set(META)
    with zipfile.ZipFile(archive) as z:
        infos = z.infolist()
        names = [i.filename for i in infos]
        need(len(names) <= 250 and len(names) == len(set(names)) and
             {i.filename for i in infos if not i.is_dir()} == expected and
             sum(i.file_size for i in infos) <= 128*CHUNK, "complete bounded unique package")
        for name in sorted(expected):
            checked_name(name)
            info = z.getinfo(name)
            limit = 16*CHUNK if name.endswith((".olean", ".zip")) else CHUNK
            if name == NESTED_MEMBER:
                need(info.file_size == NESTED_BYTES, "exact historical container size")
                limit = NESTED_BYTES
            need(info.file_size <= limit and not info.is_dir(), "bounded original member")
            path = dest / name
            if create:
                path.parent.mkdir(parents=True, exist_ok=True)
                with z.open(name) as source, path.open("xb") as output:
                    total, h = 0, hashlib.sha256()
                    for block in iter(lambda: source.read(CHUNK), b""):
                        total += len(block)
                        need(total <= info.file_size, "declared original member size")
                        h.update(block)
                        output.write(block)
                need(total == info.file_size, "complete original member")
                path.chmod(0o444)
            else:
                need(path.is_file() and not path.is_symlink(), "saved original member")
                h = hashlib.sha256()
                with z.open(name) as source:
                    for block in iter(lambda: source.read(CHUNK), b""):
                        h.update(block)
                need(path.stat().st_size == info.file_size and digest(path) == h.hexdigest(),
                     "saved original bytes unchanged")
            if name in files:
                need(path.stat().st_size == files[name]["bytes"] and
                     digest(path) == files[name]["sha256"], "exact original file pin: "+name)
            if name == NESTED_MEMBER:
                need(path.stat().st_size == NESTED_BYTES and digest(path) == NESTED_SHA,
                     "exact immutable historical container bytes")
    return {name:jread(dest/name) for name in files if name.endswith(".json")}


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
    need(policy["program_sha256"][PREVIOUS] == PREVIOUS_SHA, "unchanged thirty-contract validator")
    return load_pinned(root, PREVIOUS, PREVIOUS_SHA, "original_thirty_contract_validator")

def validate_contracts(records, old_policy, runtime, policy, close_records, close,
                       near_records, near,
                       newest_records, newest,
                       latest_records, latest,
                       immediate_records, immediate,
                       preceding_records, preceding, prior_records, previous,
                       recent_records, recent, earlier_records, earlier, older_records, older,
                       earliest_records, earliest):
    r = policy["resume_thirty_three"]
    order = list(MODULES)
    need(r["modules"] == order and policy["target_order"][:33] == order,
         "exact thirty-three completed first targets")
    need(r["source_repair"] == SOURCE_REPAIR, "only declared failed-source repair")
    need(r["source_normalizations"] == SOURCE_NORMALIZATIONS,
         "only declared additional pending source overlays")
    full = records["execution.json"]
    need(full["source_commit"] == r["original"]["source_commit"] and
         str(full["run_id"]) == str(r["original"]["run_id"]) and full["run_attempt"] == 1 and
         full["policy_sha256"] == r["original_policy_sha256"] and
         full["status"] == "FAILED_INCOMPLETE" and
         full["active_target"] == policy["target_order"][33],
         "retain original later-target failure and identity")
    need(full["target_order"] == policy["target_order"] and
         full["completed_targets"] == order and full["completed_full_type_audits"] == order and
         set(full["targets"]) == set(order) and
         full["reused_native_modules"] == list(PRIOR_MODULES) and
         full["fresh_native_modules"] == list(FRESH_ORIGINAL_MODULES) and
         full["targets"] == r["expected_original_targets"],
         "thirty reused and three fresh original complete contracts")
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
                "required_follower_modules", "required_local_modules", "local_carry_package",
                "local_carry_helper_path", "isolated_packages", "scope", "target_order",
                "required_centre_modules", "centre_loop_helper_path", "centre_loop_package",
                "new_mathematical_modules", "context_revalidation_modules", "audit_contract",
                "required_suffix_modules", "suffix_package", "suffix_helper_path",
                "resume_completed", "resume_five", "resume_fourteen", "resume_eighteen", "resume_twenty", "resume_twenty_one", "resume_twenty_three", "resume_twenty_four", "resume_twenty_five", "resume_twenty_six", "resume_thirty", "required_nine_modules", "nine_runs_package",
                "nine_runs_helper_path", "cumulative_successor_modules",
                "context_bindings_file", "context_bindings_sha256"):
        need(old_policy[key] == policy[key], "same original proof environment: " + key)
    old_targets = {name:dict(binding) for name,binding in old_policy["targets"].items()}
    repairs = [SOURCE_REPAIR] + SOURCE_NORMALIZATIONS
    need(len({entry["module"] for entry in repairs}) == len(repairs) and
         all(entry["module"] in policy["target_order"][33:] for entry in repairs),
         "distinct unaccepted sources only")
    for entry in repairs:
        repaired = entry["module"]
        need(old_targets[repaired]["source_sha256"] == entry["old_sha256"] and
             policy["targets"][repaired]["source_sha256"] == entry["new_sha256"],
             "declared exact unaccepted-source change")
        old_targets[repaired]["source_sha256"] = entry["new_sha256"]
    need(old_targets == policy["targets"],
         "all thirty-six source/type contracts unchanged except declared proof-only overlays")
    for path, wanted in old_policy["program_sha256"].items():
        if path != CONTROL + "/run.py":
            need(policy["program_sha256"][path] == wanted, "unchanged prior control input")
    prior = close.validate_contracts(close_records, close_records["policy.json"],
        close_records["runtime.json"], old_policy, near_records, near,
        newest_records, newest,
        latest_records, latest,
        immediate_records, immediate,
        preceding_records, preceding, prior_records, previous, recent_records, recent,
        earlier_records, earlier, older_records, older, earliest_records, earliest)
    need(list(prior) == list(PRIOR_MODULES), "exact earlier original contract")
    leaves = {}
    for name in PRIOR_MODULES:
        pin = r["targets"][name]
        need(pin == old_policy["resume_thirty"]["targets"][name],
             "same earlier source object type and original-origin pins")
        leaf = prior[name]
        expected = dict(leaf, native_verification="original_four_actions_reused",
            original_run=leaf.get("original_run", old_policy["resume_thirty"]["original"]["run_id"]),
            receipt="complete_resume/original/" + leaf["receipt"])
        need(full["targets"][name] == expected, "earlier original actions were reused exactly")
        leaves[name] = expected
    for index, name in enumerate(FRESH_ORIGINAL_MODULES, start=30):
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
        "targets/33_AZeroSevenRetainedLocalLoop/strict-build-0.log",
        "execution.json",
        "accepted_inputs.json",
        "policy.json",
        "intake.json",
        "accepted_input_origin_receipt.json",
        "runtime.json",
        "original_pins.json",
        "parsed_imports.json",
        "complete_resume/receipt.json",
        "targets/33_AZeroSevenRetainedLocalLoop/execution.json",
        "audits/AZeroSevenRetainedLocalLoop.lean",
        "payload/sources/P196/Direct196Overflow/AZeroSevenRetainedLocalLoop.lean",
    }
    binary = {"complete_resume/original-outputs.zip"}
    for index, name in enumerate(FRESH_ORIGINAL_MODULES, start=30):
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
        "prefix":"post17-36-isolated/", "export_status":"EXACT_FAILED_RUN_OUTPUTS_EXTRACTED"}

def check_saved_api(base, label, spec):
    check_api(read_json(base / ("api-" + label + "-artifact.json")),
        read_json(base / ("api-" + label + "-run.json")),
        read_json(base / ("api-" + label + "-job.json")), spec)

def validate_saved(root, out, policy, object_required=True):
    r = policy["resume_thirty_three"]
    base, original = out / "complete_resume", out / "complete_resume/original"
    archive = base / "original-outputs.zip"
    check_transport_spec(r["transport"])
    need(archive.is_file() and not archive.is_symlink() and
         archive.stat().st_size == TRANSPORT_BYTES and sha(archive) == TRANSPORT_SHA,
         "exact authenticated thirty-three-contract transport")
    text, binary = fixed_members()
    need(len(text) == 40 and len(binary) == 4 and set(r["files"]) == text | binary,
         "fixed three-contract and preceding-thirty archive inputs")
    packages = load_packages(root, policy)
    records = unpack_exact_outer_container(archive, original, r["files"], False, packages)
    packages.validate_export(original, export_config(r), check_api)
    old_policy = records["policy.json"]
    need(sha(original / "policy.json") == r["original_policy_sha256"] and
         sha(original / "execution.json") == r["original_execution_sha256"],
         "exact immediate original policy and failure record")
    close = load_previous(root, policy)
    near = close.load_previous(root, policy)
    newest = near.load_previous(root, policy)
    latest = newest.load_previous(root, policy)
    immediate = latest.load_previous(root, policy)
    preceding = immediate.load_previous(root, policy)
    previous = preceding.load_previous(root, policy)
    recent = previous.load_previous(root, policy)
    earlier = recent.load_previous(root, policy)
    older = earlier.load_previous(root, policy)
    earliest = older.load_previous(root, policy)
    close_spec = old_policy["resume_thirty"]
    need(close_spec == policy["resume_thirty"], "unchanged close-thirty descriptor")
    close_archive = original / "complete_resume/original-outputs.zip"
    close_dir = original / "complete_resume/original"
    need(close_archive.is_file() and not close_archive.is_symlink() and
         close_archive.stat().st_size == close_spec["transport"]["artifact_bytes"] and
         sha(close_archive) == close_spec["transport"]["artifact_sha256"],
         "same nested close-thirty ZIP")
    close_text, close_binary = close.fixed_members()
    need(len(close_text) == 49 and len(close_binary) == 5 and
         set(close_spec["files"]) == close_text | close_binary,
         "fixed close-thirty inputs")
    close_records = packages.unpack_fixed(close_archive, close_dir,
                                             close_spec["files"], False)
    need(sha(close_dir / "policy.json") == close_spec["original_policy_sha256"] and
         sha(close_dir / "execution.json") == close_spec["original_execution_sha256"],
         "exact close-thirty original metadata")
    packages.validate_export(close_dir, export_config(close_spec), check_api)
    near_spec = close_records["policy.json"]["resume_twenty_six"]
    need(near_spec == old_policy["resume_twenty_six"] == policy["resume_twenty_six"], "unchanged near-twenty-six descriptor")
    near_archive = close_dir / "complete_resume/original-outputs.zip"
    near_dir = close_dir / "complete_resume/original"
    need(near_archive.is_file() and not near_archive.is_symlink() and
         near_archive.stat().st_size == near_spec["transport"]["artifact_bytes"] and
         sha(near_archive) == near_spec["transport"]["artifact_sha256"],
         "same nested near-twenty-six ZIP")
    near_text, near_binary = near.fixed_members()
    need(len(near_text) == 22 and len(near_binary) == 2 and
         set(near_spec["files"]) == near_text | near_binary,
         "fixed near-twenty-six inputs")
    near_records = packages.unpack_fixed(near_archive, near_dir,
                                             near_spec["files"], False)
    need(sha(near_dir / "policy.json") == near_spec["original_policy_sha256"] and
         sha(near_dir / "execution.json") == near_spec["original_execution_sha256"],
         "exact near-twenty-six original metadata")
    packages.validate_export(near_dir, export_config(near_spec), check_api)
    newest_spec = near_records["policy.json"]["resume_twenty_five"]
    need(newest_spec == old_policy["resume_twenty_five"] == policy["resume_twenty_five"], "unchanged newest-twenty-five descriptor")
    newest_archive = near_dir / "complete_resume/original-outputs.zip"
    newest_dir = near_dir / "complete_resume/original"
    need(newest_archive.is_file() and not newest_archive.is_symlink() and
         newest_archive.stat().st_size == newest_spec["transport"]["artifact_bytes"] and
         sha(newest_archive) == newest_spec["transport"]["artifact_sha256"],
         "same nested newest-twenty-five ZIP")
    newest_text, newest_binary = newest.fixed_members()
    need(len(newest_text) == 22 and len(newest_binary) == 2 and
         set(newest_spec["files"]) == newest_text | newest_binary,
         "fixed newest-twenty-five inputs")
    newest_records = packages.unpack_fixed(newest_archive, newest_dir,
                                             newest_spec["files"], False)
    need(sha(newest_dir / "policy.json") == newest_spec["original_policy_sha256"] and
         sha(newest_dir / "execution.json") == newest_spec["original_execution_sha256"],
         "exact newest-twenty-five original metadata")
    packages.validate_export(newest_dir, export_config(newest_spec), check_api)
    latest_spec = newest_records["policy.json"]["resume_twenty_four"]
    need(latest_spec == old_policy["resume_twenty_four"] == policy["resume_twenty_four"], "unchanged latest-twenty-four descriptor")
    latest_archive = newest_dir / "complete_resume/original-outputs.zip"
    latest_dir = newest_dir / "complete_resume/original"
    need(latest_archive.is_file() and not latest_archive.is_symlink() and
         latest_archive.stat().st_size == latest_spec["transport"]["artifact_bytes"] and
         sha(latest_archive) == latest_spec["transport"]["artifact_sha256"],
         "same nested latest-twenty-four ZIP")
    latest_text, latest_binary = latest.fixed_members()
    need(len(latest_text) == 22 and len(latest_binary) == 2 and
         set(latest_spec["files"]) == latest_text | latest_binary,
         "fixed latest-twenty-four inputs")
    latest_records = packages.unpack_fixed(latest_archive, latest_dir,
                                             latest_spec["files"], False)
    need(sha(latest_dir / "policy.json") == latest_spec["original_policy_sha256"] and
         sha(latest_dir / "execution.json") == latest_spec["original_execution_sha256"],
         "exact latest-twenty-four original metadata")
    packages.validate_export(latest_dir, export_config(latest_spec), check_api)
    immediate_spec = latest_records["policy.json"]["resume_twenty_three"]
    need(immediate_spec == old_policy["resume_twenty_three"] == policy["resume_twenty_three"],
         "unchanged immediate-twenty-three descriptor")
    immediate_archive = latest_dir / "complete_resume/original-outputs.zip"
    immediate_dir = latest_dir / "complete_resume/original"
    need(immediate_archive.is_file() and not immediate_archive.is_symlink() and
         immediate_archive.stat().st_size == immediate_spec["transport"]["artifact_bytes"] and
         sha(immediate_archive) == immediate_spec["transport"]["artifact_sha256"],
         "same nested immediate-twenty-three ZIP")
    immediate_text, immediate_binary = immediate.fixed_members()
    need(len(immediate_text) == 31 and len(immediate_binary) == 3 and
         set(immediate_spec["files"]) == immediate_text | immediate_binary,
         "fixed immediate-twenty-three inputs")
    immediate_records = packages.unpack_fixed(immediate_archive, immediate_dir,
                                             immediate_spec["files"], False)
    need(sha(immediate_dir / "policy.json") == immediate_spec["original_policy_sha256"] and
         sha(immediate_dir / "execution.json") == immediate_spec["original_execution_sha256"],
         "exact immediate-twenty-three original metadata")
    packages.validate_export(immediate_dir, export_config(immediate_spec), check_api)
    preceding_spec = immediate_records["policy.json"]["resume_twenty_one"]
    need(preceding_spec == old_policy["resume_twenty_one"] == policy["resume_twenty_one"],
         "unchanged preceding-twenty-one descriptor")
    preceding_archive = immediate_dir / "complete_resume/original-outputs.zip"
    preceding_dir = immediate_dir / "complete_resume/original"
    need(preceding_archive.is_file() and not preceding_archive.is_symlink() and
         preceding_archive.stat().st_size == preceding_spec["transport"]["artifact_bytes"] and
         sha(preceding_archive) == preceding_spec["transport"]["artifact_sha256"],
         "same nested preceding-twenty-one ZIP")
    preceding_text, preceding_binary = preceding.fixed_members()
    need(len(preceding_text) == 22 and len(preceding_binary) == 2 and
         set(preceding_spec["files"]) == preceding_text | preceding_binary,
         "fixed preceding-twenty-one inputs")
    preceding_records = packages.unpack_fixed(preceding_archive, preceding_dir,
                                             preceding_spec["files"], False)
    need(sha(preceding_dir / "policy.json") == preceding_spec["original_policy_sha256"] and
         sha(preceding_dir / "execution.json") == preceding_spec["original_execution_sha256"],
         "exact preceding-twenty-one original metadata")
    packages.validate_export(preceding_dir, export_config(preceding_spec), check_api)
    prior_spec = preceding_records["policy.json"]["resume_twenty"]
    need(prior_spec == old_policy["resume_twenty"] == policy["resume_twenty"],
         "unchanged original-twenty descriptor")
    prior_archive = preceding_dir / "complete_resume/original-outputs.zip"
    prior_dir = preceding_dir / "complete_resume/original"
    need(prior_archive.is_file() and not prior_archive.is_symlink() and
         prior_archive.stat().st_size == prior_spec["transport"]["artifact_bytes"] and
         sha(prior_archive) == prior_spec["transport"]["artifact_sha256"],
         "same nested original-twenty ZIP")
    prior_text, prior_binary = previous.fixed_members()
    need(len(prior_text) == 31 and len(prior_binary) == 3 and
         set(prior_spec["files"]) == prior_text | prior_binary,
         "fixed original-twenty inputs")
    prior_records = packages.unpack_fixed(prior_archive, prior_dir, prior_spec["files"], False)
    need(sha(prior_dir / "policy.json") == prior_spec["original_policy_sha256"] and
         sha(prior_dir / "execution.json") == prior_spec["original_execution_sha256"],
         "exact prior-twenty original metadata")
    packages.validate_export(prior_dir, export_config(prior_spec), check_api)
    recent_spec = prior_records["policy.json"]["resume_eighteen"]
    need(recent_spec == old_policy["resume_eighteen"] == policy["resume_eighteen"],
         "unchanged recent-eighteen descriptor")
    recent_archive = prior_dir / "complete_resume/original-outputs.zip"
    recent_dir = prior_dir / "complete_resume/original"
    need(recent_archive.is_file() and not recent_archive.is_symlink() and
         recent_archive.stat().st_size == recent_spec["transport"]["artifact_bytes"] and
         sha(recent_archive) == recent_spec["transport"]["artifact_sha256"],
         "same nested recent-eighteen ZIP")
    recent_text, recent_binary = recent.fixed_members()
    need(len(recent_text) == 49 and len(recent_binary) == 5 and
         set(recent_spec["files"]) == recent_text | recent_binary,
         "fixed recent-eighteen inputs")
    recent_records = packages.unpack_fixed(recent_archive, recent_dir,
                                             recent_spec["files"], False)
    need(sha(recent_dir / "policy.json") == recent_spec["original_policy_sha256"] and
         sha(recent_dir / "execution.json") == recent_spec["original_execution_sha256"],
         "exact recent-eighteen original metadata")
    packages.validate_export(recent_dir, export_config(recent_spec), check_api)
    earlier_spec = recent_records["policy.json"]["resume_fourteen"]
    need(earlier_spec == prior_records["policy.json"]["resume_fourteen"] ==
         old_policy["resume_fourteen"] == policy["resume_fourteen"],
         "unchanged original-fourteen descriptor")
    earlier_archive = recent_dir / "complete_resume/original-outputs.zip"
    earlier_dir = recent_dir / "complete_resume/original"
    need(earlier_archive.is_file() and not earlier_archive.is_symlink() and
         earlier_archive.stat().st_size == earlier_spec["transport"]["artifact_bytes"] and
         sha(earlier_archive) == earlier_spec["transport"]["artifact_sha256"],
         "same nested original-fourteen ZIP")
    earlier_text, earlier_binary = earlier.fixed_members()
    need(len(earlier_text) == 94 and len(earlier_binary) == 10 and
         set(earlier_spec["files"]) == earlier_text | earlier_binary,
         "fixed original-fourteen inputs")
    earlier_records = packages.unpack_fixed(earlier_archive, earlier_dir,
                                             earlier_spec["files"], False)
    need(sha(earlier_dir / "policy.json") == earlier_spec["original_policy_sha256"] and
         sha(earlier_dir / "execution.json") == earlier_spec["original_execution_sha256"],
         "exact earlier-fourteen original metadata")
    packages.validate_export(earlier_dir, export_config(earlier_spec), check_api)
    older_spec = earlier_records["policy.json"]["resume_five"]
    need(older_spec == recent_records["policy.json"]["resume_five"] ==
         prior_records["policy.json"]["resume_five"] ==
         old_policy["resume_five"] == policy["resume_five"],
         "unchanged older-five descriptor")
    older_archive = earlier_dir / "complete_resume/original-outputs.zip"
    older_dir = earlier_dir / "complete_resume/original"
    need(older_archive.is_file() and not older_archive.is_symlink() and
         older_archive.stat().st_size == older_spec["transport"]["artifact_bytes"] and
         sha(older_archive) == older_spec["transport"]["artifact_sha256"],
         "same nested older-five ZIP")
    older_text, older_binary = older.fixed_members()
    need(len(older_text) == 49 and len(older_binary) == 5 and
         set(older_spec["files"]) == older_text | older_binary,
         "fixed older-five inputs")
    older_records = packages.unpack_fixed(older_archive, older_dir,
                                             older_spec["files"], False)
    need(sha(older_dir / "policy.json") == older_spec["original_policy_sha256"],
         "exact older original policy")
    packages.validate_export(older_dir, export_config(older_spec), check_api)
    earliest_spec = older_records["policy.json"]["resume_completed"]
    need(earliest_spec == earlier_records["policy.json"]["resume_completed"] ==
         recent_records["policy.json"]["resume_completed"] ==
         prior_records["policy.json"]["resume_completed"] ==
         old_policy["resume_completed"] == policy["resume_completed"],
         "unchanged earliest-one descriptor")
    earliest_archive = older_dir / "complete_resume/original-outputs.zip"
    earliest_dir = older_dir / "complete_resume/original"
    need(earliest_archive.is_file() and not earliest_archive.is_symlink() and
         earliest_archive.stat().st_size == earliest_spec["transport"]["artifact_bytes"] and
         sha(earliest_archive) == earliest_spec["transport"]["artifact_sha256"],
         "same nested earliest-one ZIP")
    earliest_text, earliest_binary = earliest.fixed_members()
    need(len(earliest_text) == 21 and len(earliest_binary) == 1 and
         set(earliest_spec["files"]) == earliest_text | earliest_binary,
         "fixed earliest-one inputs")
    earliest_records = packages.unpack_fixed(earliest_archive, earliest_dir,
                                             earliest_spec["files"], False)
    need(sha(earliest_dir / "policy.json") == earliest_spec["original_policy_sha256"],
         "exact earliest original policy")
    packages.validate_export(earliest_dir, export_config(earliest_spec), check_api)
    for label, spec in (("original",r["original"]), ("transport",r["transport"]),
                        ("close-original",close_spec["original"]),
                        ("close-transport",close_spec["transport"]),
                        ("near-original",near_spec["original"]),
                        ("near-transport",near_spec["transport"]),
                        ("newest-original",newest_spec["original"]),
                        ("newest-transport",newest_spec["transport"]),
                        ("latest-original",latest_spec["original"]),
                        ("latest-transport",latest_spec["transport"]),
                        ("immediate-original",immediate_spec["original"]),
                        ("immediate-transport",immediate_spec["transport"]),
                        ("preceding-original",preceding_spec["original"]),
                        ("preceding-transport",preceding_spec["transport"]),
                        ("prior-original",prior_spec["original"]),
                        ("prior-transport",prior_spec["transport"]),
                        ("recent-original",recent_spec["original"]),
                        ("recent-transport",recent_spec["transport"]),
                        ("earlier-original",earlier_spec["original"]),
                        ("earlier-transport",earlier_spec["transport"]),
                        ("older-original",older_spec["original"]),
                        ("older-transport",older_spec["transport"]),
                        ("earliest-original",earliest_spec["original"]),
                        ("earliest-transport",earliest_spec["transport"])):
        check_saved_api(base, label, spec)
    need((original / "accepted_inputs.json").read_bytes() ==
         (close_dir / "accepted_inputs.json").read_bytes() ==
         (near_dir / "accepted_inputs.json").read_bytes() ==
         (newest_dir / "accepted_inputs.json").read_bytes() ==
         (latest_dir / "accepted_inputs.json").read_bytes() ==
         (immediate_dir / "accepted_inputs.json").read_bytes() ==
         (preceding_dir / "accepted_inputs.json").read_bytes() ==
         (prior_dir / "accepted_inputs.json").read_bytes() ==
         (recent_dir / "accepted_inputs.json").read_bytes() ==
         (earlier_dir / "accepted_inputs.json").read_bytes() ==
         (older_dir / "accepted_inputs.json").read_bytes() ==
         (earliest_dir / "accepted_inputs.json").read_bytes() ==
         (out / "accepted_inputs.json").read_bytes(), "same 314 original dependency inputs")
    leaves = validate_contracts(records, old_policy, records["runtime.json"], policy,
        close_records, close, near_records, near, newest_records, newest,
        latest_records, latest,
        immediate_records, immediate,
        preceding_records, preceding,
        prior_records, previous, recent_records, recent, earlier_records, earlier,
        older_records, older,
        earliest_records, earliest)
    expected_close_stage = close.stage_record(old_policy, leaves)
    expected_close_stage["source_commit"] = r["original"]["source_commit"]
    expected_close_stage["policy_sha256"] = r["original_policy_sha256"]
    need(records["complete_resume/receipt.json"] == expected_close_stage,
         "exact close-thirty staging receipt with unchanged original origins")
    expected_near_stage = near.stage_record(close_records["policy.json"], leaves)
    expected_near_stage["source_commit"] = close_spec["original"]["source_commit"]
    expected_near_stage["policy_sha256"] = close_spec["original_policy_sha256"]
    need(close_records["complete_resume/receipt.json"] == expected_near_stage,
         "exact near-twenty-six staging receipt with unchanged original origins")
    expected_newest_stage = newest.stage_record(near_records["policy.json"], leaves)
    expected_newest_stage["source_commit"] = near_spec["original"]["source_commit"]
    expected_newest_stage["policy_sha256"] = near_spec["original_policy_sha256"]
    need(near_records["complete_resume/receipt.json"] == expected_newest_stage,
         "exact newest-twenty-five staging receipt with unchanged original origins")
    expected_latest_stage = latest.stage_record(newest_records["policy.json"], leaves)
    expected_latest_stage["source_commit"] = newest_spec["original"]["source_commit"]
    expected_latest_stage["policy_sha256"] = newest_spec["original_policy_sha256"]
    need(newest_records["complete_resume/receipt.json"] == expected_latest_stage,
         "exact latest-twenty-four staging receipt with unchanged original origins")
    expected_immediate_stage = immediate.stage_record(latest_records["policy.json"], leaves)
    expected_immediate_stage["source_commit"] = latest_spec["original"]["source_commit"]
    expected_immediate_stage["policy_sha256"] = latest_spec["original_policy_sha256"]
    need(latest_records["complete_resume/receipt.json"] == expected_immediate_stage,
         "exact immediate-twenty-three staging receipt with unchanged original origins")
    expected_preceding_stage = preceding.stage_record(immediate_records["policy.json"], leaves)
    expected_preceding_stage["source_commit"] = immediate_spec["original"]["source_commit"]
    expected_preceding_stage["policy_sha256"] = immediate_spec["original_policy_sha256"]
    need(immediate_records["complete_resume/receipt.json"] == expected_preceding_stage,
         "exact preceding-twenty-one staging receipt with unchanged original origins")
    expected_stage = previous.stage_record(preceding_records["policy.json"], leaves)
    expected_stage["source_commit"] = preceding_spec["original"]["source_commit"]
    expected_stage["policy_sha256"] = preceding_spec["original_policy_sha256"]
    need(preceding_records["complete_resume/receipt.json"] == expected_stage,
         "exact original-twenty staging receipt with unchanged original origins")
    expected_recent_stage = recent.stage_record(prior_records["policy.json"], leaves)
    expected_recent_stage["source_commit"] = prior_spec["original"]["source_commit"]
    expected_recent_stage["policy_sha256"] = prior_spec["original_policy_sha256"]
    need(prior_records["complete_resume/receipt.json"] == expected_recent_stage,
         "exact recent-eighteen staging receipt")
    expected_earlier_stage = earlier.stage_record(recent_records["policy.json"], leaves)
    expected_earlier_stage["source_commit"] = recent_spec["original"]["source_commit"]
    expected_earlier_stage["policy_sha256"] = recent_spec["original_policy_sha256"]
    need(recent_records["complete_resume/receipt.json"] == expected_earlier_stage,
         "exact original-fourteen staging receipt")
    older_leaves = older.validate_contracts(older_records,
        older_records["policy.json"], older_records["runtime.json"],
        earlier_records["policy.json"], earliest_records, earliest)
    expected_older_stage = older.stage_record(earlier_records["policy.json"], older_leaves)
    expected_older_stage["source_commit"] = earlier_spec["original"]["source_commit"]
    expected_older_stage["policy_sha256"] = earlier_spec["original_policy_sha256"]
    need(earlier_records["complete_resume/receipt.json"] == expected_older_stage,
         "exact original-five staging receipt")
    earliest_leaves = earliest.validate_contracts(earliest_records,
        earliest_records["policy.json"], earliest_records["runtime.json"],
        older_records["policy.json"])
    expected_earliest_stage = earliest.stage_record(older_records["policy.json"], earliest_leaves)
    expected_earliest_stage["source_commit"] = older_spec["original"]["source_commit"]
    expected_earliest_stage["policy_sha256"] = older_spec["original_policy_sha256"]
    need(older_records["complete_resume/receipt.json"] == expected_earliest_stage,
         "exact original-one staging receipt")
    utility = load_pinned(root, policy["utility_path"], policy["utility_sha256"],
                          "unchanged_3207_original_contract_audit")
    for name in MODULES:
        binding, pin = policy["targets"][name], r["targets"][name]
        if name in earliest.MODULES:
            view, original_records = earliest_dir, earliest_records
        elif name in older.MODULES:
            view, original_records = older_dir, older_records
        elif name in earlier.MODULES:
            view, original_records = earlier_dir, earlier_records
        elif name in recent.MODULES:
            view, original_records = recent_dir, recent_records
        elif name in previous.MODULES:
            view, original_records = prior_dir, prior_records
        elif name in preceding.MODULES:
            view, original_records = preceding_dir, preceding_records
        elif name in immediate.MODULES:
            view, original_records = immediate_dir, immediate_records
        elif name in latest.MODULES:
            view, original_records = latest_dir, latest_records
        elif name in newest.MODULES:
            view, original_records = newest_dir, newest_records
        elif name in near.MODULES:
            view, original_records = near_dir, near_records
        elif name in PRIOR_MODULES:
            view, original_records = close_dir, close_records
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
    r = policy["resume_thirty_three"]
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
        "current_accepted_dependency_count":314,"original_completed_actions":132,
        "earlier_original_actions":120,"newer_original_actions":12,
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
    need(sha(Path(__file__)) == policy["program_sha256"][CONTROL + "/resume_thirty_three.py"],
         "pinned complete-contract staging program")
    reader = load_pinned(root,READER,READER_SHA,"unchanged_complete_contract_reader")
    base = out / "complete_resume"
    need(not base.exists(), "fresh original completed-contract staging")
    base.mkdir()
    r = policy["resume_thirty_three"]
    api = "https://api.github.com/repos/" + policy["repository"]
    origins = {"original":r["original"], "transport":r["transport"],
        "close-original":policy["resume_thirty"]["original"],
        "close-transport":policy["resume_thirty"]["transport"],
        "near-original":policy["resume_twenty_six"]["original"],
        "near-transport":policy["resume_twenty_six"]["transport"],
        "newest-original":policy["resume_twenty_five"]["original"],
        "newest-transport":policy["resume_twenty_five"]["transport"],
        "latest-original":policy["resume_twenty_four"]["original"],
        "latest-transport":policy["resume_twenty_four"]["transport"],
        "immediate-original":policy["resume_twenty_three"]["original"],
        "immediate-transport":policy["resume_twenty_three"]["transport"],
        "preceding-original":policy["resume_twenty_one"]["original"],
        "preceding-transport":policy["resume_twenty_one"]["transport"],
        "prior-original":policy["resume_twenty"]["original"],
        "prior-transport":policy["resume_twenty"]["transport"],
        "recent-original":policy["resume_eighteen"]["original"],
        "recent-transport":policy["resume_eighteen"]["transport"],
        "earlier-original":policy["resume_fourteen"]["original"],
        "earlier-transport":policy["resume_fourteen"]["transport"],
        "older-original":policy["resume_five"]["original"],
        "older-transport":policy["resume_five"]["transport"],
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
    records = unpack_exact_outer_container(archive, original, r["files"], True, packages)
    need(sha(original / "policy.json") == r["original_policy_sha256"] and
         sha(original / "execution.json") == r["original_execution_sha256"],
         "exact immediate original metadata before nested import")
    close_spec = policy["resume_thirty"]
    need(records["policy.json"]["resume_thirty"] == close_spec,
         "same immutable close-thirty descriptor")
    close_archive = original / "complete_resume/original-outputs.zip"
    need(close_archive.stat().st_size == close_spec["transport"]["artifact_bytes"] and
         sha(close_archive) == close_spec["transport"]["artifact_sha256"],
         "exact close-thirty archive before import")
    close_dir = original / "complete_resume/original"
    close_dir.mkdir()
    close_records = packages.unpack_fixed(close_archive, close_dir,
                                             close_spec["files"], True)
    near_spec = policy["resume_twenty_six"]
    need(close_records["policy.json"]["resume_twenty_six"] == near_spec,
         "same immutable near-twenty-six descriptor")
    near_archive = close_dir / "complete_resume/original-outputs.zip"
    need(near_archive.stat().st_size == near_spec["transport"]["artifact_bytes"] and
         sha(near_archive) == near_spec["transport"]["artifact_sha256"],
         "exact near-twenty-six archive before import")
    near_dir = close_dir / "complete_resume/original"
    near_dir.mkdir()
    near_records = packages.unpack_fixed(near_archive, near_dir,
                                             near_spec["files"], True)
    newest_spec = policy["resume_twenty_five"]
    need(near_records["policy.json"]["resume_twenty_five"] == newest_spec,
         "same immutable newest-twenty-five descriptor")
    newest_archive = near_dir / "complete_resume/original-outputs.zip"
    need(newest_archive.stat().st_size == newest_spec["transport"]["artifact_bytes"] and
         sha(newest_archive) == newest_spec["transport"]["artifact_sha256"],
         "exact newest-twenty-five archive before import")
    newest_dir = near_dir / "complete_resume/original"
    newest_dir.mkdir()
    newest_records = packages.unpack_fixed(newest_archive, newest_dir,
                                             newest_spec["files"], True)
    latest_spec = policy["resume_twenty_four"]
    need(newest_records["policy.json"]["resume_twenty_four"] == latest_spec,
         "same immutable latest-twenty-four descriptor")
    latest_archive = newest_dir / "complete_resume/original-outputs.zip"
    need(latest_archive.stat().st_size == latest_spec["transport"]["artifact_bytes"] and
         sha(latest_archive) == latest_spec["transport"]["artifact_sha256"],
         "exact latest-twenty-four archive before import")
    latest_dir = newest_dir / "complete_resume/original"
    latest_dir.mkdir()
    latest_records = packages.unpack_fixed(latest_archive, latest_dir,
                                             latest_spec["files"], True)
    immediate_spec = policy["resume_twenty_three"]
    need(latest_records["policy.json"]["resume_twenty_three"] == immediate_spec,
         "same immutable immediate-twenty-three descriptor")
    immediate_archive = latest_dir / "complete_resume/original-outputs.zip"
    need(immediate_archive.stat().st_size == immediate_spec["transport"]["artifact_bytes"] and
         sha(immediate_archive) == immediate_spec["transport"]["artifact_sha256"],
         "exact immediate-twenty-three archive before import")
    immediate_dir = latest_dir / "complete_resume/original"
    immediate_dir.mkdir()
    immediate_records = packages.unpack_fixed(immediate_archive, immediate_dir,
                                             immediate_spec["files"], True)
    preceding_spec = policy["resume_twenty_one"]
    need(immediate_records["policy.json"]["resume_twenty_one"] == preceding_spec,
         "same immutable preceding-twenty-one descriptor")
    preceding_archive = immediate_dir / "complete_resume/original-outputs.zip"
    need(preceding_archive.stat().st_size == preceding_spec["transport"]["artifact_bytes"] and
         sha(preceding_archive) == preceding_spec["transport"]["artifact_sha256"],
         "exact preceding-twenty-one archive before import")
    preceding_dir = immediate_dir / "complete_resume/original"
    preceding_dir.mkdir()
    preceding_records = packages.unpack_fixed(preceding_archive, preceding_dir,
                                             preceding_spec["files"], True)
    prior_spec = policy["resume_twenty"]
    need(preceding_records["policy.json"]["resume_twenty"] == prior_spec,
         "same immutable prior-twenty descriptor")
    prior_archive = preceding_dir / "complete_resume/original-outputs.zip"
    need(prior_archive.stat().st_size == prior_spec["transport"]["artifact_bytes"] and
         sha(prior_archive) == prior_spec["transport"]["artifact_sha256"],
         "exact prior-twenty archive before import")
    prior_dir = preceding_dir / "complete_resume/original"
    prior_dir.mkdir()
    prior_records = packages.unpack_fixed(prior_archive, prior_dir, prior_spec["files"], True)
    recent_spec = policy["resume_eighteen"]
    need(prior_records["policy.json"]["resume_eighteen"] == recent_spec,
         "same immutable recent-eighteen descriptor")
    recent_archive = prior_dir / "complete_resume/original-outputs.zip"
    need(recent_archive.stat().st_size == recent_spec["transport"]["artifact_bytes"] and
         sha(recent_archive) == recent_spec["transport"]["artifact_sha256"],
         "exact recent-eighteen archive before import")
    recent_dir = prior_dir / "complete_resume/original"
    recent_dir.mkdir()
    recent_records = packages.unpack_fixed(recent_archive, recent_dir,
                                             recent_spec["files"], True)
    earlier_spec = policy["resume_fourteen"]
    need(recent_records["policy.json"]["resume_fourteen"] == earlier_spec,
         "same immutable earlier-fourteen descriptor")
    earlier_archive = recent_dir / "complete_resume/original-outputs.zip"
    need(earlier_archive.stat().st_size == earlier_spec["transport"]["artifact_bytes"] and
         sha(earlier_archive) == earlier_spec["transport"]["artifact_sha256"],
         "exact earlier-fourteen archive before import")
    earlier_dir = recent_dir / "complete_resume/original"
    earlier_dir.mkdir()
    earlier_records = packages.unpack_fixed(earlier_archive, earlier_dir,
                                             earlier_spec["files"], True)
    older_spec = policy["resume_five"]
    need(earlier_records["policy.json"]["resume_five"] == older_spec,
         "same immutable older-five descriptor")
    older_archive = earlier_dir / "complete_resume/original-outputs.zip"
    need(older_archive.stat().st_size == older_spec["transport"]["artifact_bytes"] and
         sha(older_archive) == older_spec["transport"]["artifact_sha256"],
         "exact older-five archive before import")
    older_dir = earlier_dir / "complete_resume/original"
    older_dir.mkdir()
    older_records = packages.unpack_fixed(older_archive, older_dir, older_spec["files"], True)
    earliest_spec = policy["resume_completed"]
    need(older_records["policy.json"]["resume_completed"] == earliest_spec,
         "same immutable earliest-one descriptor")
    earliest_archive = older_dir / "complete_resume/original-outputs.zip"
    need(earliest_archive.stat().st_size == earliest_spec["transport"]["artifact_bytes"] and
         sha(earliest_archive) == earliest_spec["transport"]["artifact_sha256"],
         "exact earliest-one archive before import")
    earliest_dir = older_dir / "complete_resume/original"
    earliest_dir.mkdir()
    packages.unpack_fixed(earliest_archive, earliest_dir, earliest_spec["files"], True)
    close = load_previous(root, policy)
    near = close.load_previous(root, policy)
    newest = near.load_previous(root, policy)
    latest = newest.load_previous(root, policy)
    immediate = latest.load_previous(root, policy)
    preceding = immediate.load_previous(root, policy)
    previous = preceding.load_previous(root, policy)
    recent = previous.load_previous(root, policy)
    earlier = recent.load_previous(root, policy)
    older = earlier.load_previous(root, policy)
    earliest = older.load_previous(root, policy)
    leaves = validate_saved(root,out,policy,object_required=False)
    for name in MODULES:
        pin, binding = r["targets"][name], policy["targets"][name]
        obj = out / "payload" / binding["object"]
        need(not obj.exists() and not obj.is_symlink(), "never replace any original object")
        obj.parent.mkdir(parents=True,exist_ok=True)
        view = (earliest_dir if name in earliest.MODULES else
                older_dir if name in older.MODULES else
                earlier_dir if name in earlier.MODULES else
                recent_dir if name in recent.MODULES else
                prior_dir if name in previous.MODULES else
                preceding_dir if name in preceding.MODULES else
                immediate_dir if name in immediate.MODULES else
                latest_dir if name in latest.MODULES else
                newest_dir if name in newest.MODULES else
                near_dir if name in near.MODULES else
                close_dir if name in PRIOR_MODULES else original)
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

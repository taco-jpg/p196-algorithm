#!/usr/bin/env python3
"""Reuse one fully verified original leaf, then verify only the three remaining leaves."""
import argparse, hashlib, importlib.util, json, os, subprocess, sys, traceback, zipfile
from pathlib import Path
sys.dont_write_bytecode = True

def require(ok, message):
    if not ok:
        raise ValueError(message)

def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024*1024), b""):
            h.update(block)
    return h.hexdigest()

def atomic(path, value):
    temp = path.with_name(path.name + ".tmp")
    temp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    temp.replace(path)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--policy", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--compiler", required=True)
    ap.add_argument("--checker", required=True)
    args = ap.parse_args()
    root = Path.cwd().resolve()
    out = Path(args.out).resolve()
    policy_path = Path(args.policy).resolve()
    policy = json.loads(policy_path.read_bytes())
    require(out.is_relative_to(Path(os.environ["RUNNER_TEMP"]).resolve()) and
            not out.is_relative_to(root), "isolated output")
    require(os.environ["GITHUB_REF_NAME"] == policy["branch"] and
            os.environ["GITHUB_RUN_ATTEMPT"] == "1" and
            os.environ["GITHUB_REPOSITORY"] == policy["repository"], "exact workflow")
    require(digest(policy_path) == os.environ["PINS_SHA256"] ==
            digest(out / "policy.json"), "frozen policy")
    require(subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip() ==
            os.environ["GITHUB_SHA"], "exact checkout")
    require(not (out / "execution.json").exists(), "never overwrite a prior proof attempt")
    intake = json.loads((out / "intake.json").read_bytes())
    require(intake["status"] == "EXACT_ORIGINAL_INPUTS_PREPARED_NO_LEAN" and
            intake["source_commit"] == os.environ["GITHUB_SHA"] and
            intake["policy_sha256"] == os.environ["PINS_SHA256"], "successful exact intake")
    archive = out / "original/dependencies.zip"
    require(digest(archive) == policy["original"]["zip_sha256"], "original archive")
    with zipfile.ZipFile(archive) as z:
        for name in ("manifest.json","verification.json",
                     "native_replay_ledger_binding.json","kernel-replay-ok.json"):
            require((out / "original" / name).read_bytes() == z.read(name),
                    "original metadata changed: " + name)
    manifest = json.loads((out / "original/manifest.json").read_bytes())
    ledger = json.loads((out / "original/kernel-replay-ok.json").read_bytes())
    rows = {x["module"]: x for x in manifest["modules"]}
    accepted = json.loads((out / "accepted_inputs.json").read_bytes())
    require(set(accepted) == set(policy["required_original_modules"]) and len(accepted) == 287,
            "exact accepted input map")
    prepare_path = root / "calculation/direct196_odd_overflow_5c8c/isolated/bounded/prepare.py"
    require(digest(prepare_path) == policy["program_sha256"][prepare_path.relative_to(root).as_posix()],
            "pinned shared provenance checks")
    provenance_spec = importlib.util.spec_from_file_location("pinned_original_provenance", prepare_path)
    provenance = importlib.util.module_from_spec(provenance_spec)
    provenance_spec.loader.exec_module(provenance)
    prior_report = provenance.read_prior_report(out / "original", policy)
    require(len(policy["prior_acceptance"]["module_bindings"]) == 69
            and set(policy["prior_acceptance"]["module_bindings"]) == {n for n in accepted if n not in ledger},
            "same exact 69 earlier-report-only inputs")
    require(intake["accepted_provenance_counts"] == {"original_history_native_ledger": 218,
                "original_Gate12_official_report": 69}, "same original provenance counts")
    for name, b in accepted.items():
        row = rows[name]
        origin = provenance.acceptance_source(name, row, ledger, prior_report, policy)
        require(b["source_sha256"] == row["source_sha256"] and
                b["object_sha256"] == row["olean_sha256"] and
                b["original_stored_kernel_key"] == row["computed_kernel_key"]
                and b["acceptance_source"] == origin
                and b["original_proof_report_sha256"] == (policy["prior_acceptance"]["report_sha256"]
                    if origin == "original_Gate12_official_report" else policy["original"]["report_sha256"]),
                "original accepted binding: " + name)
        require(b["source"] == "sources/" + name.replace(".","/") + ".lean" and
                b["object"] == "lib/" + name.replace(".","/") + ".olean",
                "input path: " + name)
    compiler, checker = Path(args.compiler).resolve(), Path(args.checker).resolve()
    runtime = policy["runtime"]
    require(digest(compiler) == runtime["compiler_sha256"] and
            digest(checker) == runtime["checker_sha256"], "original runtime bytes")
    utility_path = root / policy["utility_path"]
    require(digest(utility_path) == policy["utility_sha256"], "unchanged existing utility")
    spec = importlib.util.spec_from_file_location("unchanged_3207_gate", utility_path)
    utility = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(utility)
    payload = out / "payload"
    targets = policy["targets"]
    order = policy["target_order"]
    require(len(order) == 4 and len(set(order)) == 4 and set(order) == set(targets)
            and sum(len(b["endpoints"]) for b in targets.values()) == 11, "exact4/11")
    resume_path = root / "calculation/direct196_odd_overflow_5c8c/isolated/bounded/resume_native.py"
    require(digest(resume_path) == policy["program_sha256"][resume_path.relative_to(root).as_posix()],
            "pinned original-native staging validator")
    resume_spec = importlib.util.spec_from_file_location("pinned_native_resume", resume_path)
    resume = importlib.util.module_from_spec(resume_spec)
    resume_spec.loader.exec_module(resume)
    native_target = resume.validate_staged(root, out, policy)
    complete_path = root / "calculation/direct196_odd_overflow_5c8c/isolated/bounded/resume_complete.py"
    require(digest(complete_path) == policy["program_sha256"][complete_path.relative_to(root).as_posix()],
            "pinned completed full-type audit validator")
    complete_spec = importlib.util.spec_from_file_location("pinned_complete_resume", complete_path)
    complete_resume = importlib.util.module_from_spec(complete_spec)
    complete_spec.loader.exec_module(complete_resume)
    complete_leaf = complete_resume.validate_staged(root, out, policy)
    resumed_name = resume.MODULE
    require(complete_resume.MODULE == resumed_name, "same one complete resumed leaf")
    require(order[0] == resumed_name, "resume only the first original native leaf")
    native_receipt = out / "native_resume/original" / policy["resume_native"]["target_receipt"]
    native_reference = {"module":resumed_name,
        "receipt":native_receipt.relative_to(out).as_posix(),
        "receipt_sha256":digest(native_receipt),
        "source_sha256":native_target["source_sha256"],
        "object_sha256":native_target["object_sha256"],
        "original_run":policy["resume_native"]["original"]["run_id"],
        "three_native_phases_repeated":False}
    complete_cfg = policy["resume_complete"]
    complete_receipt = out / "complete_resume/original" / complete_cfg["local_receipt"]
    complete_reference = {"module":resumed_name,
        "receipt":complete_receipt.relative_to(out).as_posix(),
        "receipt_sha256":digest(complete_receipt),
        "source_sha256":complete_leaf["source_sha256"],
        "object_sha256":complete_leaf["object_sha256"],
        "audit_sha256":complete_cfg["audit_sha256"],
        "original_run":complete_cfg["original"]["run_id"],
        "full_type_audit_repeated":False}
    source_snapshot = {name: (payload / b["source"], b["source_sha256"])
                       for name,b in dict(accepted, **targets).items()}
    fixed_files = {root / rel: wanted for rel,wanted in policy["program_sha256"].items()}
    fixed_files[policy_path] = os.environ["PINS_SHA256"]
    for target in targets.values():
        fixed_files[root / target["source_file"]] = target["source_sha256"]
        fixed_files[root / target["audit_file"]] = target["audit_sha256"]
    fixed_files.update({root / rel: wanted for rel,wanted in policy["original"]["protected_sha256"].items()})
    fixed_files.update(resume.fixed_inputs(out))
    fixed_files.update(complete_resume.fixed_inputs(out))
    fixed_files.update({root / v["path"]:v["sha256"]
                        for v in policy["resume_native"]["audit_reference_files"].values()})
    for name in ("accepted_inputs.json","intake.json","policy.json","original_pins.json",
                 "original/manifest.json","original/verification.json",
                 "original/native_replay_ledger_binding.json","original/kernel-replay-ok.json",
                 "prior_acceptance_receipt.json","original/Gate12/verification.zip",
                 "original/Gate12/verification.json","original/Gate12/artifact.json",
                 "original/Gate12/run.json","original/Gate12/job.json"):
        p = out / name
        fixed_files[p] = digest(p)
    env = dict(os.environ)
    for key in list(env):
        if key.startswith(("GIT_","ACTIONS_")) or key in ("GITHUB_TOKEN","GH_TOKEN",
                "PYTHONPATH","PYTHONHOME","LEAN_PATH","LEAN_SYSROOT"):
            env.pop(key, None)
    env.update(LEAN_NUM_THREADS="1",LEAN_PATH=str(payload/"lib"),
               LEAN_SYSROOT=str(compiler.parent.parent),PYTHONNOUSERSITE="1",
               PYTHONDONTWRITEBYTECODE="1",ELAN_TOOLCHAIN=runtime["toolchain"])
    env["PATH"] = str(compiler.parent) + ":" + env.get("PATH","")
    completed, ready = {}, dict(accepted)
    record = {"schema":"p196.bounded-gap.isolated-complete-resume-execution.v1","status":"running",
        "source_commit":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],
        "run_attempt":1,"policy_sha256":os.environ["PINS_SHA256"],
        "accepted_inputs":287,"target_order":order,"completed_targets":[],
        "accepted_provenance_counts":intake["accepted_provenance_counts"],
        "targets":{},"canonical_full_gate_pass":False,"native_ledger_entries_created":False,
        "old_compilation":False,"old_replay":False,"p196_status":"UNDECIDED",
        "utility_sha256":policy["utility_sha256"],
        "resumed_native":native_reference,"completed_full_type_audits":[],
        "fresh_native_modules":[],"reused_native_modules":[],
        "resumed_full_type":complete_reference,
        "fresh_full_type_audits":[],"reused_full_type_audits":[]}
    receipt = out / "execution.json"
    atomic(receipt, record)
    def check_inputs(local):
        for path,wanted in fixed_files.items():
            require(path.is_file() and not path.is_symlink() and digest(path) == wanted,
                    "fixed input changed: " + str(path))
        for name,(path,wanted) in source_snapshot.items():
            require(path.is_file() and not path.is_symlink() and digest(path) == wanted,
                    "source changed: " + name)
        expected = {b["object"]:b["object_sha256"] for b in accepted.values()}
        expected[targets[resumed_name]["object"]] = native_target["object_sha256"]
        for name,wanted in dict(completed, **local).items():
            expected[targets[name]["object"]] = wanted
        actual = {}
        for path in (payload/"lib").rglob("*"):
            require(not path.is_symlink(), "symlink in object root")
            if path.is_file():
                require(path.suffix == ".olean", "unexpected object-root file")
                actual[path.relative_to(payload).as_posix()] = digest(path)
        require(actual == expected, "complete source-matched object root")
        require(digest(compiler) == runtime["compiler_sha256"] and
                digest(checker) == runtime["checker_sha256"], "runtime changed")
    def execute(name, argv, action_out, action_env, cwd, wall=1200):
        action = utility.run(name, argv, action_out, action_env, cwd, wall=min(wall,1200))
        if action["status"] != "passed" or action["exit_code"] != 0:
            log = Path(action["log"])
            require(log.is_file() and not log.is_symlink() and
                    log.resolve().is_relative_to(action_out.resolve()), "confined failed log")
            with log.open("rb") as stream:
                prefix = stream.read(128 * 1024 + 1)
            shown = prefix[:128 * 1024]
            print("BEGIN_EXISTING_FAILED_ACTION_LOG " + json.dumps({
                "action": name, "log_sha256": action["log_sha256"],
                "display_limit_bytes": 128 * 1024, "shown_bytes": len(shown),
                "truncated": len(prefix) > len(shown)}), flush=True)
            print(shown.decode("utf-8", errors="replace"),
                  end="" if shown.endswith(b"\n") else "\n", flush=True)
            print("END_EXISTING_FAILED_ACTION_LOG " + name, flush=True)
        return action
    try:
        for index,name in enumerate(order):
            b = targets[name]
            record["active_target"] = name
            atomic(receipt,record)
            require(all(d in ready for d in b["imports"] if d.startswith("P196.")),
                    "unverified predecessor: " + name)
            node = out / "targets" / (str(index).zfill(2) + "_" + name.rsplit(".",1)[1])
            node.mkdir(parents=True, exist_ok=False)
            local = {"status":"running","actions":[],"targets":{},"completed_targets":[]}
            local_receipt = node / "execution.json"
            generated = {}
            if name == resumed_name:
                require(index == 0, "one exact complete-leaf resume position")
                check_inputs({})
                generated[name] = native_target["object_sha256"]
                local["reused_native"] = native_reference
                local["reused_full_type"] = complete_reference
                require(complete_resume.validate_staged(root, out, policy) == complete_leaf,
                        "same exact completed original leaf")
                axioms = complete_leaf["axioms"]
                local["status"] = "ORIGINAL_COMPLETE_LEAF_REUSED"
                atomic(local_receipt,local)
            else:
                config = {"modules":ready,"targets":{name:b},"target_order":[name]}
                utility.run_targets(config,node,payload,compiler,checker,env,local_receipt,
                    local,generated,lambda:check_inputs(generated),execute=execute)
                require(local["completed_targets"] == [name] and
                        local["targets"][name]["status"] == "passed", "existing three-action gate")
                expected_axioms = local["targets"][name]["axioms"]
                audit = out / "audits" / (name.rsplit(".",1)[1] + ".lean")
                require(digest(audit) == b["audit_sha256"], "frozen full expected-type audit")
                action = execute("explicit-full-type-and-axiom-audit",
                    [str(compiler),"-j1","-DwarningAsError=true",str(audit)],node,env,payload/"sources")
                local["full_type_audit"] = action
                atomic(local_receipt,local)
                require(action["status"] == "passed" and action["exit_code"] == 0,
                        "full expected-type audit failed")
                axioms = utility.audit_axioms(Path(action["log"]).read_text(),b["endpoints"])
                require(axioms == expected_axioms and
                        digest(audit) == b["audit_sha256"], "full audit identity")
            check_inputs(generated)
            completed.update(generated)
            ready[name] = dict(b,object_sha256=generated[name])
            local["status"] = "ISOLATED_ACCEPTANCE"
            local["completed_targets"] = [name]
            atomic(local_receipt,local)
            record["completed_targets"].append(name)
            record["completed_full_type_audits"].append(name)
            record["reused_full_type_audits" if name == resumed_name else "fresh_full_type_audits"].append(name)
            record["reused_native_modules" if name == resumed_name else "fresh_native_modules"].append(name)
            record["targets"][name] = {"status":"ISOLATED_ACCEPTANCE",
                "source_sha256":b["source_sha256"],"object_sha256":generated[name],
                "endpoints":b["endpoints"],"axioms":axioms,
                "full_type_audit_sha256":b["audit_sha256"],
                "native_verification":"original_three_phases_reused" if name == resumed_name else "fresh_three_phases",
                "full_type_verification":"original_completed_audit_reused" if name == resumed_name else "fresh_full_type_audit",
                "receipt":local_receipt.relative_to(out).as_posix(),
                "receipt_sha256":digest(local_receipt)}
            atomic(receipt,record)
        check_inputs({})
        require(digest(archive) == policy["original"]["zip_sha256"], "original archive changed")
        resume.validate_staged(root, out, policy)
        complete_resume.validate_staged(root, out, policy)
        require(record["completed_targets"] == order and
                record["completed_full_type_audits"] == order and
                record["reused_native_modules"] == [resumed_name] and
                record["fresh_native_modules"] == order[1:] and
                record["reused_full_type_audits"] == [resumed_name] and
                record["fresh_full_type_audits"] == order[1:], "exact resumed4/11 accounting")
        record["status"] = "ISOLATED_ACCEPTANCE"
        record["fresh_modules"] = 3
        record["resumed_modules"] = 1
        record["full_type_audit_count"] = 4
        record["fresh_full_type_audit_count"] = 3
        record["reused_full_type_audit_count"] = 1
        record["endpoint_count"] = 11
    except BaseException as error:
        record.update(status="FAILED_INCOMPLETE",error=repr(error),traceback=traceback.format_exc())
        raise
    finally:
        atomic(receipt,record)
    print(json.dumps(record,sort_keys=True),flush=True)

if __name__ == "__main__":
    main()

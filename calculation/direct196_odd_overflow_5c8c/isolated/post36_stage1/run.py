#!/usr/bin/env python3
"""Reuse twenty_two complete original contracts and verify only 16 remaining source modules."""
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
    prepare_path = root / "calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/prepare_resume22.py"
    require(digest(prepare_path) == policy["program_sha256"][prepare_path.relative_to(root).as_posix()],
            "pinned original-input provenance validator")
    provenance_spec = importlib.util.spec_from_file_location("pinned_post36_provenance", prepare_path)
    provenance = importlib.util.module_from_spec(provenance_spec)
    provenance_spec.loader.exec_module(provenance)
    accepted, provenance_counts = provenance.validate_prepared_inputs(root, out, policy)
    resume_path = root / "calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/resume_twenty_two.py"
    require(digest(resume_path) == policy["program_sha256"][resume_path.relative_to(root).as_posix()],
            "pinned twenty_two-contract original validator")
    resume_spec = importlib.util.spec_from_file_location("pinned_post36_original_twenty_two", resume_path)
    resume = importlib.util.module_from_spec(resume_spec)
    resume_spec.loader.exec_module(resume)
    reused = list(resume.MODULES)
    reused_leaves = resume.validate_staged(root, out, policy)
    require(reused == policy["target_order"][:22] and list(reused_leaves) == reused,
            "exact first twenty_two complete original contracts")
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
    require(len(order) == 38 and len(set(order)) == 38 and set(order) == set(targets)
            and sum(len(b["endpoints"]) for b in targets.values()) == 92 and
            sum(len(b["new_endpoints"]) for b in targets.values()) == 92 and
            all(b["retained_endpoints"] == [] for b in targets.values()) and
            all(targets[n]["endpoints"] for n in order), "exact38/92 fresh-only scope")
    source_snapshot = {name: (payload / b["source"], b["source_sha256"])
                       for name,b in dict(accepted, **targets).items()}
    fixed_files = {root / rel: wanted for rel,wanted in policy["program_sha256"].items()}
    fixed_files[policy_path] = os.environ["PINS_SHA256"]
    for target in targets.values():
        fixed_files[root / target["source_file"]] = target["source_sha256"]
        fixed_files[root / target["audit_file"]] = target["audit_sha256"]
    fixed_files.update({root / rel: wanted for rel,wanted in policy["protected_sha256"].items()})
    fixed_files.update(provenance.fixed_inputs(out))
    fixed_files.update(resume.fixed_inputs(root, out))
    env = dict(os.environ)
    for key in list(env):
        if key.startswith(("GIT_","ACTIONS_")) or key in ("GITHUB_TOKEN","GH_TOKEN",
                "PYTHONPATH","PYTHONHOME","LEAN_PATH","LEAN_SYSROOT"):
            env.pop(key, None)
    env.update(LEAN_NUM_THREADS="1",LEAN_PATH=str(payload/"lib"),
               LEAN_SYSROOT=str(compiler.parent.parent),PYTHONNOUSERSITE="1",
               PYTHONDONTWRITEBYTECODE="1",ELAN_TOOLCHAIN=runtime["toolchain"])
    env["PATH"] = str(compiler.parent) + ":" + env.get("PATH","")
    completed = {name: reused_leaves[name]["object_sha256"] for name in reused}
    ready = dict(accepted)
    for name in reused:
        ready[name] = dict(targets[name], object_sha256=completed[name])
    record = {"schema":"p196.post36.stage1-isolated-execution.v1","status":"running",
        "source_commit":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],
        "run_attempt":1,"policy_sha256":os.environ["PINS_SHA256"],
        "accepted_inputs":323,"target_order":order,"completed_targets":list(reused),
        "completed_full_type_audits":list(reused),"reused_native_modules":list(reused),"fresh_native_modules":[],
        "new_mathematical_targets":policy["new_mathematical_modules"],
        "cumulative_source_successors":policy["cumulative_successor_modules"],
        "context_revalidation_targets":policy["context_revalidation_modules"],
        "accepted_provenance_counts":provenance_counts,
        "targets":{},"canonical_full_gate_pass":False,"native_ledger_entries_created":False,
        "accepted_dependency_compilation":False,"accepted_dependency_replay":False,"p196_status":"UNDECIDED",
        "utility_sha256":policy["utility_sha256"]}
    record["original_completed_actions_reused"] = 88
    record["original_actions_repeated"] = 0
    record["reused_contract_origins"] = {}
    for name in reused:
        leaf = reused_leaves[name]
        record["targets"][name] = dict(leaf)
        origin = (policy["resume_four"]["original"] if name in reused[:4] else
                  policy["resume_five"]["original"] if name == resume.MIXED_MODULE else
                  policy["resume_six"]["original"] if name == reused[5] else
                  policy["resume_seven"]["original"] if name == reused[6] else
                  policy["resume_eight"]["original"] if name == reused[7] else
                  policy["resume_nine"]["original"] if name == reused[8] else
                  policy["resume_eleven"]["original"] if name in reused[9:11] else
                  policy["resume_twelve"]["original"] if name == reused[11] else
                  policy["resume_thirteen"]["original"] if name == reused[12] else
                  policy["resume_fifteen"]["original"] if name in reused[13:15] else
                  policy["resume_sixteen"]["original"] if name == reused[15] else
                  policy["resume_seventeen"]["original"] if name == reused[16] else
                  policy["resume_eighteen"]["original"] if name == reused[17] else
                  policy["resume_nineteen"]["original"] if name == reused[18] else
                  policy["resume_twenty_one"]["original"] if name in reused[19:21] else
                  policy["resume_twenty_two"]["original"])
        record["reused_contract_origins"][name] = {
            "source_commit":origin["source_commit"], "run_id":origin["run_id"],
            "receipt":leaf["receipt"],"receipt_sha256":leaf["receipt_sha256"]}
    record["reused_mixed_phase_origins"] = {
        resume.MIXED_MODULE: dict(reused_leaves[resume.MIXED_MODULE]["reused_partial_phase_origin"],
            full_type_audit_source_commit=policy["resume_five"]["original"]["source_commit"],
            full_type_audit_run_id=policy["resume_five"]["original"]["run_id"])}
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
            if name in reused:
                continue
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
            config = {"modules":ready,"targets":{name:b},"target_order":[name]}
            utility.run_targets(config,node,payload,compiler,checker,env,local_receipt,
                local,generated,lambda:check_inputs(generated),execute=execute)
            require(local["completed_targets"] == [name] and
                    local["targets"][name]["status"] == "passed", "existing three-action gate")
            audit = out / "audits" / (name.rsplit(".",1)[1] + ".lean")
            require(digest(audit) == b["audit_sha256"], "frozen full expected-type audit")
            action = execute("explicit-full-type-and-axiom-audit",
                [str(compiler),"-j1","-DwarningAsError=true",str(audit)],node,env,payload/"sources")
            local["full_type_audit"] = action
            atomic(local_receipt,local)
            require(action["status"] == "passed" and action["exit_code"] == 0,
                    "full expected-type audit failed")
            axioms = utility.audit_axioms(Path(action["log"]).read_text(),b["endpoints"])
            require(axioms == local["targets"][name]["axioms"] and
                    digest(audit) == b["audit_sha256"], "full audit identity")
            check_inputs(generated)
            completed.update(generated)
            ready[name] = dict(b,object_sha256=generated[name])
            local["status"] = "ISOLATED_ACCEPTANCE"
            atomic(local_receipt,local)
            record["completed_targets"].append(name)
            record["fresh_native_modules"].append(name)
            record["completed_full_type_audits"].append(name)
            record["targets"][name] = {"status":"ISOLATED_ACCEPTANCE",
                "verification_role":b["verification_role"],
                "new_mathematical_credit":bool(b["new_endpoints"]),
                "new_module_name":name in policy["new_mathematical_modules"],
                "new_endpoints":b["new_endpoints"],"retained_endpoints":b["retained_endpoints"],
                "source_sha256":b["source_sha256"],"object_sha256":generated[name],
                "endpoints":b["endpoints"],"axioms":axioms,
                "full_type_audit_sha256":b["audit_sha256"],
                "receipt":local_receipt.relative_to(out).as_posix(),
                "receipt_sha256":digest(local_receipt)}
            atomic(receipt,record)
        check_inputs({})
        require(digest(out/"original_post17/original/dependencies.zip") ==
                policy["legacy_history_zip_sha256"], "original History archive changed")
        require(record["completed_targets"] == order and
                record["completed_full_type_audits"] == order and
                record["reused_native_modules"] == reused and
                record["fresh_native_modules"] == order[22:], "all thirty-eight original or fresh complete source contracts")
        record["status"] = "ISOLATED_ACCEPTANCE"
        record["fresh_native_targets"] = 16
        record["fresh_action_count"] = 64
        record["reused_native_targets"] = 22
        record["fresh_full_type_audit_count"] = 16
        record["reused_full_type_audit_count"] = 22
        record["new_mathematical_module_count"] = 38
        record["cumulative_source_successor_count"] = 0
        record["retained_previous_endpoint_count"] = 0
        record["context_revalidation_module_count"] = 0
        record["new_mathematical_endpoint_count"] = 92
        record["context_revalidation_endpoint_count"] = 0
        record["full_type_audit_count"] = 38
        record["nonempty_full_type_audit_count"] = 38
        record["zero_endpoint_support_import_audit_count"] = 0
        record["endpoint_count"] = 92
    except BaseException as error:
        record.update(status="FAILED_INCOMPLETE",error=repr(error),traceback=traceback.format_exc())
        raise
    finally:
        atomic(receipt,record)
    print(json.dumps(record,sort_keys=True),flush=True)

if __name__ == "__main__":
    main()

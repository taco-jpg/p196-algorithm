#!/usr/bin/env python3
"""Reuse334 inputs and four original G contracts; verify only Short and Thirteen."""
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
    prepare_path = root / "calculation/direct196_odd_overflow_5c8c/isolated/b_finite6_stage1/prepare.py"
    require(digest(prepare_path) == policy["program_sha256"][prepare_path.relative_to(root).as_posix()],
            "pinned original-input provenance validator")
    provenance_spec = importlib.util.spec_from_file_location("pinned_post36_provenance", prepare_path)
    provenance = importlib.util.module_from_spec(provenance_spec)
    provenance_spec.loader.exec_module(provenance)
    accepted, provenance_counts = provenance.validate_prepared_inputs(root, out, policy)
    common = provenance.control(root, policy)
    common.verify(root, out, policy_path, policy)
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
    common.scope(policy)
    restorer = common.load(root,common.CONTROL+"/restore_three.py",
        policy["program_sha256"][common.CONTROL+"/restore_three.py"],"b_finite6_original_three_runner")
    descriptor = restorer.load_descriptor(root,common,policy)
    finite8,finite_locations,three,three_locations,original323,original334 = restorer.validate_restored(
        root,out,common,policy,descriptor,utility)
    require(accepted == original334, "all334 inputs retain complete original authority")
    resumer = common.load(root,common.CONTROL+"/resume_four.py",
        policy["program_sha256"][common.CONTROL+"/resume_four.py"],"b_finite6_original_four_runner")
    original_four = resumer.load_descriptor(root,common,policy)
    completed,original_leaves = resumer.install_original_targets(root,out,common,policy,original_four,utility)
    original_modules = list(resumer.COMPLETED)
    original_four_origins = original_four["original_contract_origins"]
    original_origins = {name:binding["original_origin"] for name,binding in finite8.items()}
    original_target_origins = descriptor["original_contract_origins"]
    source_snapshot = {name: (payload / b["source"], b["source_sha256"])
                       for name,b in dict(accepted, **targets).items()}
    fixed_files = {root / rel: wanted for rel,wanted in policy["program_sha256"].items()}
    fixed_files[policy_path] = os.environ["PINS_SHA256"]
    for target in targets.values():
        fixed_files[root / target["source_file"]] = target["source_sha256"]
        fixed_files[root / target["audit_file"]] = target["audit_sha256"]
    fixed_files.update({root / rel: wanted for rel,wanted in policy["protected_sha256"].items()})
    fixed_files.update(provenance.fixed_inputs(out))
    fixed_files.update(restorer.fixed_inputs(out))
    fixed_files.update(resumer.fixed_inputs(out))
    for name in original_modules:
        _,members = resumer.local_members(name)
        for member in members:
            fixed_files[out/member] = original_four["text_pins"][member]["sha256"]
    fixed_files.update({root / rel: wanted for rel,wanted in policy["preserved_file_sha256"].items()})
    env = dict(os.environ)
    for key in list(env):
        if key.startswith(("GIT_","ACTIONS_")) or key in ("GITHUB_TOKEN","GH_TOKEN",
                "PYTHONPATH","PYTHONHOME","LEAN_PATH","LEAN_SYSROOT"):
            env.pop(key, None)
    env.update(LEAN_NUM_THREADS="1",LEAN_PATH=str(payload/"lib"),
               LEAN_SYSROOT=str(compiler.parent.parent),PYTHONNOUSERSITE="1",
               PYTHONDONTWRITEBYTECODE="1",ELAN_TOOLCHAIN=runtime["toolchain"])
    env["PATH"] = str(compiler.parent) + ":" + env.get("PATH","")
    ready = dict(accepted)
    for name in original_modules:
        ready[name] = dict(targets[name],object_sha256=completed[name])
    require(len(ready) == 338 and set(completed) == set(original_modules),
            "exact four originals ready before any fresh proof action")
    record = {"schema":"p196.b-finite6-isolated-execution.v1","status":"running",
        "source_commit":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],
        "run_attempt":1,"policy_sha256":os.environ["PINS_SHA256"],
        "accepted_inputs":334,"target_order":order,"completed_targets":list(original_modules),
        "completed_full_type_audits":list(original_modules),
        "reused_native_modules":list(original_modules),"fresh_native_modules":[],
        "reused_input_native_modules":list(finite8)+list(three),
        "preserved_finite8":policy["retained_finite8"],"preserved_b_finite3":policy["retained_b_finite3"],
        "new_mathematical_targets":policy["new_mathematical_modules"],
        "new_definition_targets":policy["new_definition_support_modules"],
        "preserved_stage1":policy["retained_stage1"],"stage1_target_objects_restored":0,
        "cumulative_source_successors":policy["cumulative_successor_modules"],
        "context_revalidation_targets":policy["context_revalidation_modules"],
        "accepted_provenance_counts":provenance_counts,"targets":dict(original_leaves),
        "canonical_full_gate_pass":False,"native_ledger_entries_created":False,
        "accepted_dependency_compilation":False,"accepted_dependency_replay":False,"p196_status":"UNDECIDED",
        "utility_sha256":policy["utility_sha256"],
        "original_completed_actions_reused":60,"original_finite8_actions_reused":32,
        "original_G_actions_reused":16,"original_G_actions_repeated":0,
        "original_b_finite3_actions_reused":12,"original_b_finite3_actions_repeated":0,
        "original_actions_repeated":0,
        "reused_contract_origins":dict(original_origins,**original_target_origins,**original_four_origins),
        "original_three_restoration_sha256":digest(out/"original_three/restoration.json"),
        "original_four_restoration_sha256":digest(out/resumer.CACHE/"restoration.json"),
        "reused_mixed_phase_origins":{}}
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
        check_inputs({})
        for index,name in enumerate(order):
            if name in original_modules:
                require(index < 4 and completed[name] == original_four["object_pins"][name]["sha256"],
                        "skip exact original target without replay or renumbering")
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
                "new_module_name":name in policy["target_order"],
                "definition_support_credit":bool(b["definition_endpoints"]),
                "definition_endpoints":b["definition_endpoints"],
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
                record["reused_native_modules"] == original_modules and
                record["fresh_native_modules"] == order[4:] and
                record["reused_input_native_modules"] == list(finite8)+list(three),
                "four original and two fresh G contracts with eleven reused input contracts")
        record["status"] = "ISOLATED_ACCEPTANCE"
        record["fresh_native_targets"] = 2
        record["fresh_action_count"] = 8
        record["reused_action_count"] = 16
        record["reused_input_action_count"] = 44
        record["reused_native_targets"] = 4
        record["fresh_full_type_audit_count"] = 2
        record["reused_full_type_audit_count"] = 4
        record["fresh_mathematical_module_count"] = 2
        record["fresh_mathematical_endpoint_count"] = 6
        record["reused_mathematical_module_count"] = 4
        record["reused_mathematical_endpoint_count"] = 10
        record["reused_definition_signature_check_count"] = 0
        record["original_finite8_input_contracts"] = 8
        record["original_finite8_mathematical_assertions"] = 19
        record["original_finite8_definition_signatures"] = 2
        record["original_finite8_definition_theorem_credit"] = 0
        record["original_b_finite3_input_contracts"] = 3
        record["original_b_finite3_mathematical_assertions"] = 15
        record["new_mathematical_module_count"] = 6
        record["new_definition_support_module_count"] = 0
        record["definition_signature_check_count"] = 0
        record["cumulative_source_successor_count"] = 0
        record["retained_previous_endpoint_count"] = 0
        record["context_revalidation_module_count"] = 0
        record["new_mathematical_endpoint_count"] = 16
        record["context_revalidation_endpoint_count"] = 0
        record["full_type_audit_count"] = 6
        record["nonempty_full_type_audit_count"] = 6
        record["zero_endpoint_support_import_audit_count"] = 0
        record["definition_support_audit_count"] = 0
        record["endpoint_count"] = 16
    except BaseException as error:
        record.update(status="FAILED_INCOMPLETE",error=repr(error),traceback=traceback.format_exc())
        raise
    finally:
        atomic(receipt,record)
    print(json.dumps(record,sort_keys=True),flush=True)

if __name__ == "__main__":
    main()

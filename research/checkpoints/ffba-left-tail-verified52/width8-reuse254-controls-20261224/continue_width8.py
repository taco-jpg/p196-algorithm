#!/usr/bin/env python3
"""Replay only the preserved failed17 object, then check the two unrun compositions."""
import argparse, importlib.util, json, shutil, sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
INTAKE_SHA="4abe1f658775f934c3b755a33be34973a402b8a07a68abe92261571e57f8b2f3"

def load_intake():
    import hashlib
    p=HERE/"intake_reuse254.py"
    if hashlib.sha256(p.read_bytes()).hexdigest()!=INTAKE_SHA:
        raise ValueError("Frozen254 intake controller differs")
    spec=importlib.util.spec_from_file_location("p196_width8_exact254_intake",p)
    m=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m

intake=load_intake()
helpers,original=intake.helpers,intake.original
sha,require,atomic_json=intake.sha,intake.require,intake.atomic_json
parse_axioms,ALLOWED_AXIOMS=intake.parse_axioms,intake.ALLOWED_AXIOMS

def gate(args):
    work,plan,builder=intake.read_plan(args)
    directory=work/"new_target_gate"
    directory.mkdir(exist_ok=False)
    objects={r["module"]:r["object_sha256"] for r in plan["accepted"]}
    def check():
        intake.check_sources(builder.ROOT,plan)
        intake.check_objects(builder.ROOT,objects)
    def space(minimum):
        require(shutil.disk_usage(builder.ROOT).free>=minimum,"Insufficient free disk before a new proof process")
    receipt={"schema":"p196-exact254-replay17-new2-gate/v1","status":"INCOMPLETE",
        "controller_sha256":sha(__file__),"intake_controller_sha256":INTAKE_SHA,
        "plan_sha256":args.plan_sha256,"intake_receipt_sha256":plan["intake_receipt_sha256"],
        "started_utc":intake.timestamp(),"accepted_dependencies_reused":254,
        "accepted_dependency_compilations":0,"accepted_dependency_replays":0,
        "new_compilations_requested":2,"existing_failed_object_replays_requested":1,
        "new_object_replays_requested":2,"new_endpoint_audits_requested":6,
        "block17_recompile":False,"block17_prior_replay_exit_code":-9,
        "block17_reused_compile_receipt_sha256":plan["failed17"]["builder_receipt_sha256"],
        "old_block15_unknown_outcome_preserved_separately":True,
        "storage_start_guard_bytes":512*1024*1024,"storage_each_target_guard_bytes":64*1024*1024,
        "additional_queries":0,"targets":[],"p196_decided":False}
    atomic_json(directory/"receipt.json",receipt)
    try:
        check(); space(512*1024*1024)
        for row in plan["new_targets"]:
            name=row["module"]
            source=builder.ROOT/row["target_source_path"]
            target=source.with_suffix(".olean")
            require(not target.exists(),"New target object already exists; no silent restart")
            record={"module":name,"source_sha256":row["source_sha256"],"endpoints":row["endpoints"],
                    "action":row["action"],"status":"INCOMPLETE"}
            receipt["targets"].append(record)
            missing=[d for d in row["imports"] if d.startswith("P196.") and d not in objects]
            if missing:
                record.update(status="BLOCKED_MISSING_ACCEPTED_IMPORTS",missing_imports=missing)
                atomic_json(directory/"receipt.json",receipt)
                print(json.dumps(record),flush=True)
                continue
            atomic_json(directory/"receipt.json",receipt)
            try:
                check(); space(64*1024*1024)
                require(sha(source)==row["source_sha256"],"Target source changed")
                if name==intake.REPLAY_MODULE:
                    require(row["action"]=="REPLAY_EXISTING_OBJECT_ONCE","Invalid replay-only action")
                    expected=plan["failed17"]["quarantined_object"]["sha256"]
                    intake.put(target,intake.pinned(Path(plan["pending_object"]),expected))
                    record.update(reused_original_compile_receipt_sha256=plan["failed17"]["builder_receipt_sha256"],
                                  reused_compiled_object_sha256=expected,prior_replay_outcome="FAILED_MINUS9_NOT_ACCEPTED")
                    atomic_json(directory/"receipt.json",receipt)
                    replay=original.run_process(builder,[str(builder.CHECKER),name],directory/"block17_new_official_replay.log")
                    record["official_kernel_replay"]=replay
                    atomic_json(directory/"receipt.json",receipt)
                    require(replay["exit_code"]==0 and replay["error_class"] is None,"Existing17 official replay failed")
                    require(sha(target)==expected and sha(source)==row["source_sha256"],"Replayed17 bytes changed")
                    object_sha=expected
                else:
                    require(name in intake.NEW_MODULES and row["action"]=="NEW_COMPILE_AND_REPLAY",
                            "Only the two unrun compositions may compile")
                    builder.build(name)
                    built=helpers.retain_builder_record(builder,row,record)
                    require(built is not None and built["module"]==name and built["passed"] is True
                            and built["source_unchanged"] is True and built["source_sha256"]==row["source_sha256"]
                            and built["olean_sha256"]==sha(target)
                            and [s["name"] for s in built["steps"]]==["compile","official_kernel_replay"]
                            and all(s["exit_code"]==0 for s in built["steps"])
                            and set(built["axioms"])==set(row["endpoints"])
                            and all(set(v)<=ALLOWED_AXIOMS for v in built["axioms"].values()),
                            "New composition strict build/replay/audit failed")
                    object_sha=built["olean_sha256"]
                check(); space(64*1024*1024)
                audit=directory/(name.rsplit(".",1)[-1]+"_audit.lean")
                intake.put(audit,("import "+name+"\n"+"".join("#print axioms "+e+"\n" for e in row["endpoints"])).encode())
                step=original.run_process(builder,[str(builder.LEAN),"-j1",str(audit)],audit.with_suffix(".log"))
                axioms=parse_axioms(audit.with_suffix(".log").read_text(encoding="utf-8"))
                record.update(object_sha256=object_sha,imported_endpoint_audit=step,imported_endpoint_axioms=axioms)
                atomic_json(directory/"receipt.json",receipt)
                require(step["exit_code"]==0 and step["error_class"] is None
                        and set(axioms)==set(row["endpoints"])
                        and all(set(v)<=ALLOWED_AXIOMS for v in axioms.values()),"Imported endpoint audit failed")
                require(sha(target)==object_sha and sha(source)==row["source_sha256"],"New object changed during audit")
                check(); target.chmod(0o444); objects[name]=object_sha
                record["status"]="PASSED"
            except (Exception,SystemExit) as exc:
                record.update(status="FAILED_NOT_ACCEPTED",error_class=type(exc).__name__,error=str(exc)[:1000])
                if name!=intake.REPLAY_MODULE:
                    helpers.retain_builder_record(builder,row,record)
                helpers.quarantine_target(target,directory,name,record)
                require(name not in objects,"Failed object entered accepted dependency set")
                check()
            atomic_json(directory/"receipt.json",receipt)
            print(json.dumps(record),flush=True)
        check()
        passed=[r for r in receipt["targets"] if r["status"]=="PASSED"]
        failed=[r["module"] for r in receipt["targets"] if r["status"]=="FAILED_NOT_ACCEPTED"]
        blocked=[r["module"] for r in receipt["targets"] if r["status"]=="BLOCKED_MISSING_ACCEPTED_IMPORTS"]
        audits=sum(len(r["imported_endpoint_axioms"]) for r in passed)
        complete=len(receipt["targets"])==len(passed)==3 and audits==6
        receipt.update(status="PASSED" if complete else "FAILED_INDIVIDUAL_RESULTS_PRESERVED",
            new_modules_passed=len(passed),endpoint_audits=audits,failed_modules=failed,
            blocked_modules=blocked,accepted_original254_unchanged=True,finished_utc=intake.timestamp())
        atomic_json(directory/"receipt.json",receipt)
        print(json.dumps(receipt),flush=True)
    except BaseException as exc:
        receipt.update(status="ABORTED_NOT_WHOLE_GATE_ACCEPTED",error_class=type(exc).__name__,error=str(exc)[:1000])
        atomic_json(directory/"receipt.json",receipt)
        raise
    if receipt["status"]!="PASSED":
        raise SystemExit(1)

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--work",required=True)
    p.add_argument("--plan-sha256",required=True)
    gate(p.parse_args())

if __name__=="__main__":
    main()

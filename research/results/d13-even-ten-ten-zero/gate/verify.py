from pathlib import Path
import json, hashlib, os, runpy, shutil, traceback, datetime
ROOT=Path("/tmp/p196_d13_x07_even_ten_ten_zero01")
BASE=Path("/tmp/p196_d13_boundary_recovery_1345")
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert sha(ROOT/"accepted_helpers.py")=="df6a6e8ac2d00db3ab09ed7980a7f204de31c61c3f34eaea0666b2fdfd047f75"
assert sha(ROOT/"config.json")=="7fcb0e6ce44be9379ca4a7105aa196b28ec8803800b518c7a8f3368f2344f749"
c=json.loads((ROOT/"config.json").read_text())
restore=json.loads((BASE/"RESTORE.json").read_text())
assert restore["status"]=="EXACT_ACCEPTED130_CONTEXT_RESTORATION_PASS"
api=runpy.run_path(str(ROOT/"accepted_helpers.py"))
compiler=Path("/workspace/scratch/3bf3583add39/p196_runtime/installed/lean-4.19.0-linux/bin/lean")
checker=Path("/workspace/scratch/3bf3583add39/p196_runtime/installed/bin/lean4checker")
assert sha(compiler)==api["COMPILER_SHA"]
assert sha(checker)==api["CHECKER_SHA"]
out=ROOT/"attempt01"
out.mkdir(exist_ok=False)
payload=out/"payload"
payload.mkdir()
record={"schema":"p196.native-new-leaf-exact-context.v1","status":"preflight","source_module":c["target_order"][0],"started_utc":api["utc"](),"compiler_sha256":sha(compiler),"checker_sha256":sha(checker),"checker_commit":api["CHECKER_COMMIT"],"config_sha256":sha(ROOT/"config.json"),"helper_sha256":sha(ROOT/"accepted_helpers.py"),"restore_sha256":sha(BASE/"RESTORE.json"),"targets":{},"actions":[],"completed_targets":[],"old_module_compilations":0,"old_module_replays":0,"p196":"UNDECIDED"}
receipt=out/"strict-object-verification.json"
atomic=api["atomic"]
generated={}
try:
    for member,b in restore["files"].items():
        src=BASE/"payload"/member
        assert src.is_file() and not src.is_symlink()
        assert sha(src)==b["sha256"] and src.stat().st_size==b["bytes"]
        dest=payload/member
        dest.parent.mkdir(parents=True,exist_ok=True)
        os.link(src,dest)
    record["accepted_leaf_recovery"]=[]
    leaves=[
      ('P196.UniformSixRelaxationProbe.SharedPredecessorWindow',Path('/tmp/p196_d13_shared_predecessor01/attempt01'),Path('/tmp/p196_d13_shared_predecessor01/config.json'),'cf6aff30b8256eeff5e045bc8456b23744202f37a39560a956fdec2913db33bc','492d7b1f759a7b2e7de6403176c1bec9f1ce8e9a7a1982beb283e148fef32573')]
    for name,origin,oldpins,mhash,thash in leaves:
        master_path=origin/"strict-object-verification.json"
        target_path=origin/"target-0.json"
        assert sha(master_path)==mhash and sha(target_path)==thash
        old=json.loads(oldpins.read_text())
        assert len(old["modules"])==130
        for n,b in old["modules"].items(): assert c["modules"][n]==b
        raw=json.loads(master_path.read_text()); target=json.loads(target_path.read_text())
        assert sha(oldpins)==raw["config_sha256"]
        assert old["modules"]==raw["context"]["modules"]
        assert target["endpoints"]==old["targets"][name]["endpoints"]
        assert raw["status"]=="passed" and target==raw["targets"][name]
        assert target["status"]=="passed" and target["stage"]=="complete"
        assert target["source_unchanged"] and target["object_unchanged"] and target["strict_object_and_replayed_object_identical"]
        assert raw["compiler_sha256"]==api["COMPILER_SHA"] and raw["checker_sha256"]==api["CHECKER_SHA"]
        assert raw["checker_commit"]==api["CHECKER_COMMIT"]
        binding=c["modules"][name]
        assert target["source_sha256"]==binding["source_sha256"] and target["object_sha256"]==binding["object_sha256"]
        ed=out/"accepted_evidence"/name
        ed.mkdir(parents=True)
        evidence={}
        for fn in ["strict-object-verification.json","target-0.json"]:
            shutil.copyfile(origin/fn,ed/fn); evidence[fn]=sha(ed/fn)
        for phase in ["build","replay","endpoint_audit"]:
            action=target[phase]
            assert action["status"]=="passed" and action["exit_code"]==0 and not action["wall_timeout"]
            log=origin/(action["name"]+".log")
            assert sha(log)==action["log_sha256"]
            shutil.copyfile(log,ed/log.name); evidence[log.name]=sha(log)
            if phase!="replay": assert api["audit_axioms"](log.read_text(),target["endpoints"])==target["axioms"]
        for kind in ["source","object"]:
            member=binding[kind]; original=origin/"payload"/member
            assert sha(original)==binding[kind+"_sha256"]
            assert original.stat().st_size==c["files"][member]["bytes"]
            dest=payload/member; dest.parent.mkdir(parents=True,exist_ok=True)
            assert not dest.exists()
            shutil.copyfile(original,dest); dest.chmod(0o444)
        record["accepted_leaf_recovery"].append({"module":name,"master_sha256":mhash,"target_sha256":thash,"source_sha256":binding["source_sha256"],"object_sha256":binding["object_sha256"],"old_replay_identity_retained":True,"new_compile_or_replay":False,"raw_evidence":evidence})
    m=c["target_order"][0]
    binding=c["targets"][m]
    source=payload/binding["source"]
    assert not source.exists()
    source.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(ROOT/"EvenTenTenZeroTurn.lean",source)
    source.chmod(0o444)
    assert sha(source)==binding["source_sha256"]
    api["validate_plan"](c,lambda rel:(payload/rel).read_bytes())
    check=lambda:api["verify_input_files"](c,payload,generated)
    check()
    record["context"]={"modules":c["modules"],"reachable_project_dependencies":c["target_reachable_project_dependencies"],"input_files":c["files"],"source_object_pairs":131,"project_reachable":118,"source_of_existing_bytes":"Exact restored438-file accepted context; hardlinked read-only"}
    record["status"]="running"
    atomic(receipt,record)
    env={"PATH":str(compiler.parent)+os.pathsep+os.defpath,"LEAN_SYSROOT":str(compiler.parent.parent),"LEAN_PATH":str(payload/"lib"),"LEAN_NUM_THREADS":"1","LANG":"C.UTF-8","LC_ALL":"C.UTF-8"}
    api["run_targets"](c,out,payload,compiler,checker,env,receipt,record,generated,check)
    check()
    record.update(status="passed",strict_objects_and_replayed_objects_identical=True,completed_utc=api["utc"]())
    record["object_byte_counts"]={name:(payload/c["targets"][name]["object"]).stat().st_size for name in generated}
except BaseException as e:
    record.update(status="failed",error=repr(e),traceback=traceback.format_exc(),completed_utc=api["utc"]())
    raise
finally:
    atomic(receipt,record)
    print(json.dumps({"status":record["status"],"completed_targets":record["completed_targets"],"error":record.get("error"),"receipt":str(receipt),"receipt_sha256":sha(receipt),"objects":generated},indent=2),flush=True)

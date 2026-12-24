from pathlib import Path
import json, hashlib, os, runpy, shutil, traceback, datetime
ROOT=Path("/tmp/p196_d13_shared_predecessor_six01")
BASE=Path("/tmp/p196_d13_boundary_recovery_1345")
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert sha(ROOT/"accepted_helpers.py")=="1ebc4d5aae123fd936e747042c2bde50eeb3088075ddc5bf8657b5653b87175e"
assert sha(ROOT/"config.json")=="26a8c897013bb9575f63e5235072995aba2d83b3b56be50c64649e80d38a707e"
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
    assert sha(ROOT/"accepted_context.py")=="c74314579bd9905b84eb718bf4bb0a733bdcec55332de26ebddcd1d0197ccd41"
    ctx=runpy.run_path(str(ROOT/"accepted_context.py"))
    record["accepted_leaf_recovery"]=ctx["old_leaf_evidence"](c,api,out,payload)
    m=c["target_order"][0]
    binding=c["targets"][m]
    source=payload/binding["source"]
    assert not source.exists()
    source.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(ROOT/"SharedPredecessorSix.lean",source)
    source.chmod(0o444)
    assert sha(source)==binding["source_sha256"]
    api["validate_plan"](c,lambda rel:(payload/rel).read_bytes())
    check=lambda:api["verify_input_files"](c,payload,generated)
    check()
    record["context"]={"modules":c["modules"],"reachable_project_dependencies":c["target_reachable_project_dependencies"],"input_files":c["files"],"source_object_pairs":132,"project_reachable":119,"source_of_existing_bytes":"Exact restored438-file accepted context; hardlinked read-only"}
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

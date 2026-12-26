import hashlib,json,os,resource,subprocess,time
from pathlib import Path
root=Path("/workspace/scratch/494839441414")
work=root/"runtime_phase36_carry_branches"
name="Terminal20TwelvePhase36CarryBranches"
source=work/"src/P196/W20ScalarT240"/(name+".lean")
binary=Path("/workspace/scratch/efe76f9f3d86/manager181/local_runtime_recovery_0412/owned_instance_v2/runtime/toolchain/bin/lean")
imports=root/"cp99_root/lib/lean"
out=work/"lib/lean/P196/W20ScalarT240"/(name+".olean")
attempt="attempt02"
records=work/attempt
records.mkdir(parents=True,exist_ok=True)
original=source.read_bytes()
assert hashlib.sha256(original).hexdigest()=="cbea6db5b42bb624eed3b0d55dc7269dcdeae442dc3126155c95bccf45e74689"
assert binary.is_file()
assert (imports/"P196/W20ScalarT240/Terminal20TwelvePhase36Sixth.olean").is_file()
assert (imports/"P196/W20ScalarT240/Terminal31N12SixthRelation.olean").is_file()
assert not out.exists()
(records/"SOURCE.lean.txt").write_bytes(original)
with (records/"STARTED.json").open("x") as f:
 json.dump({"target":name,"source_sha256":hashlib.sha256(original).hexdigest(),"only_new_target":True},f,indent=2)
out.parent.mkdir(parents=True,exist_ok=True)
env=dict(os.environ)
env["LEAN_PATH"]=str(imports)
command=[str(binary),"--profile","-j","1","-o",str(out),"P196/W20ScalarT240/"+name+".lean"]
def bound():
 resource.setrlimit(resource.RLIMIT_AS,(6*1024**3,6*1024**3))
started=time.monotonic()
log=records/"STDOUT_STDERR.log"
with log.open("xb") as stream:
 try:
  result=subprocess.run(command,cwd=work/"src",env=env,stdout=stream,stderr=subprocess.STDOUT,timeout=1200,preexec_fn=bound)
  status=result.returncode
 except subprocess.TimeoutExpired:
  status="TIMEOUT_1200"
elapsed=time.monotonic()-started
def pin(data):
 return {"git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest(),"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest()}
record={"schema":"p196-new-source-qualified-diagnostic-v1","target":"P196.W20ScalarT240."+name,"attempt":attempt,"status":status,"elapsed_seconds":elapsed,"peak_rss_kib":resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,"source":pin(original),"source_unchanged_during_run":source.read_bytes()==original,"harness":pin(Path(__file__).read_bytes()),"command":command,"working_directory":str(work/"src"),"read_only_import_library":str(imports),"log":pin(log.read_bytes()),"original_object":pin(out.read_bytes()) if status==0 and out.is_file() else None,"bounds":{"wall_seconds":1200,"address_space_bytes":6*1024**3,"threads":1},"runtime_provenance":"Previously discovered executable reporting Lean4.19; distribution unauthenticated.","canonical_acceptance":False,"accepted_source_compiles":0,"accepted_object_replays":0,"old_keys_recomputed":0,"original_archive_acquisitions":0,"reachability_census_runs":0}
(records/"EXECUTION.json").write_text(json.dumps(record,indent=2)+"\n")
print(json.dumps(record))
print(log.read_text())

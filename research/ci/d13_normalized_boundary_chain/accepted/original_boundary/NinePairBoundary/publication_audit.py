from pathlib import Path
import json, hashlib, re, gzip, io, base64, shutil
ROOT=Path("/tmp/p196_d13_nine_pair_boundary02")
OUT=ROOT/"attempt01"
OLD=Path("/tmp/p196_d13_nine_pair_boundary01/attempt01")
PUB=Path("/tmp/p196_d13_x07_boundary_publication01")
MODULE="P196.UniformSixRelaxationProbe.NinePairBoundary"
SOURCE="66699d8f7f8416740e7ed546b7f883f60595bbd74475cf1b171852469034d0df"
OBJECT="f8a07e71f570ccec8df46acb6eb815538126bf69f98add1577ed198b20b84d12"
MASTER="6b8ef799dc239f170b37ed891363ae1c2106f606c8cf3f2437204dfc7d43bacf"
sha=lambda b:hashlib.sha256(b).hexdigest()
def read(p,expected=None,size=None):
 b=Path(p).read_bytes()
 if expected is not None: assert sha(b)==expected,(str(p),"hash")
 if size is not None: assert len(b)==size,(str(p),"size")
 return b
def js(p,expected=None): return json.loads(read(p,expected))
m=js(OUT/"strict-object-verification.json",MASTER)
t=js(OUT/"target-0.json")
cfg=js(ROOT/"config.json",m["config_sha256"])
assert m["status"]=="passed" and m["completed_targets"]==[MODULE]
assert m["old_module_compilations"]==m["old_module_replays"]==0
assert t==m["targets"][MODULE] and t["status"]=="passed" and t["stage"]=="complete"
assert t["source_sha256"]==SOURCE and t["object_sha256"]==OBJECT
for k in ["source_unchanged","object_unchanged","strict_object_and_replayed_object_identical","object_unchanged_after_replay"]: assert t[k] is True
src=read(t["source"],SOURCE,5433)
obj=read(t["object"],OBJECT)
assert not re.search(rb"\b(sorry|admit|axiom|native_decide)\b",src)
assert m["context"]["modules"]==cfg["modules"]
assert m["context"]["input_files"]==cfg["files"]
assert len(cfg["modules"])==132 and len(cfg["files"])==443
compiler=Path(t["build"]["command"][0]);checker=Path(t["replay"]["command"][0])
read(compiler,m["compiler_sha256"]);read(checker,m["checker_sha256"])
assert m["compiler_sha256"]==cfg["expected_compiler_sha256"]
assert m["checker_sha256"]==cfg["expected_checker_sha256"]
assert m["checker_commit"]==cfg["checker_source_commit"]
payload=OUT/"payload"
for rel,b in cfg["files"].items():
 assert not Path(rel).is_absolute() and ".." not in Path(rel).parts
 read(payload/rel,b["sha256"],b.get("bytes"))
assert len(m["actions"])==3
expected_axes={e:["propext","Quot.sound"] for e in t["endpoints"]}
assert t["axioms"]==t["build_axioms"]==expected_axes
for i,(phase,name) in enumerate([("build","strict-build-0"),("replay","official-same-object-replay-0"),("endpoint_audit","audit-imported-endpoints-0")]):
 a=t[phase]
 assert a==m["actions"][i]==js(OUT/(name+".json"))
 assert a["name"]==name and a["status"]=="passed" and a["exit_code"]==0 and not a["wall_timeout"]
 assert a["LEAN_PATH"]==str(payload/"lib") and a["LEAN_NUM_THREADS"]=="1"
 assert len(a["cpu_affinity"])==1 and a["cpu_limit_seconds"]==1200 and a["wall_limit_seconds"]==1210
 assert a["address_space_limit_bytes"]==8*1024**3
 log=read(OUT/(name+".log"),a["log_sha256"])
 assert Path(a["log"])==OUT/(name+".log")
 if phase!="replay":
  found={}
  for line in log.decode().splitlines():
   mm=re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]*)\]",line)
   assert mm,line
   found[mm[1]]=[v.strip() for v in mm[2].split(",") if v.strip()]
  assert found==expected_axes
assert t["build"]["command"]==[str(compiler),"-j1","-DwarningAsError=true","-o",t["object"],t["source"]]
assert t["replay"]["command"]==[str(checker),MODULE]
assert t["endpoint_audit"]["command"]==[str(compiler),"-j1","-DwarningAsError=true",str(OUT/"AuditTarget0.lean")]
audit=read(OUT/"AuditTarget0.lean",t["audit_source_sha256"]).decode()
assert [z.strip() for z in audit.splitlines() if z.strip()]==["import "+MODULE]+["#print axioms "+e for e in t["endpoints"]]
for name,b in cfg["modules"].items():
 read(payload/b["source"],b["source_sha256"])
 read(payload/b["object"],b["object_sha256"])
 imports=re.findall(r"^import\s+(P196\.[A-Za-z0-9_.]+)",(payload/b["source"]).read_text(),re.M)
 assert imports==[z for z in b["imports"] if z.startswith("P196.")],name
seen=set()
def visit(name):
 if name in seen:return
 assert name in cfg["modules"],name
 seen.add(name)
 for dep in cfg["modules"][name]["imports"]:
  if dep.startswith("P196."):visit(dep)
for name in re.findall(r"^import\s+(P196\.[A-Za-z0-9_.]+)",src.decode(),re.M):visit(name)
assert len(seen)==119 and sorted(seen)==sorted(m["context"]["reachable_project_dependencies"])
read(ROOT/"accepted_helpers.py",m["helper_sha256"])
restore=Path("/tmp/p196_d13_boundary_recovery_1345/RESTORE.json")
read(restore,m["restore_sha256"])
leaf_rows=[]
for row in m["accepted_leaf_recovery"]:
 name=row["module"];d=OUT/"accepted_evidence"/name
 lm=js(d/"strict-object-verification.json",row["master_sha256"])
 lt=js(d/"target-0.json",row["target_sha256"])
 assert lm["status"]==lt["status"]=="passed" and lt==lm["targets"][name]
 assert lt["source_sha256"]==cfg["modules"][name]["source_sha256"]==row["source_sha256"]
 assert lt["object_sha256"]==cfg["modules"][name]["object_sha256"]==row["object_sha256"]
 assert row["old_replay_identity_retained"] and not row["new_compile_or_replay"]
 for fn,digest in row["raw_evidence"].items():read(d/fn,digest)
 for phase in ["build","replay","endpoint_audit"]:
  a=lt[phase]
  assert a["exit_code"]==0 and a["status"]=="passed" and not a["wall_timeout"]
  read(d/(a["name"]+".log"),a["log_sha256"])
 leaf_rows.append({"module":name,"source_sha256":row["source_sha256"],"object_sha256":row["object_sha256"],"master_sha256":row["master_sha256"],"target_sha256":row["target_sha256"]})
fm=js(OLD/"strict-object-verification.json","14f807ecc7337bfb6257a9ff3b04341c272799f199799dad48b12c53cc32494e")
ft=js(OLD/"target-0.json")
assert fm["status"]==ft["status"]=="failed" and ft==fm["targets"][MODULE]
assert ft["build"]["exit_code"]==1 and ft["stage"]=="strict_compile"
assert fm["completed_targets"]==[] and len(fm["actions"])==1
read(ft["source"],"cd54d43328564f8b874f1117b1168624b07c9681810bfdce5cbce1f51f846eb7",5411)
flog=read(OLD/"strict-build-0.log","082c6c400fa483310426f48c52687911d081dad0757b1715deac4995abe768af")
assert b"sorryAx" in flog and not Path(ft["object"]).exists()
PUB.mkdir(exist_ok=False)
bundle=PUB/"bundle";bundle.mkdir()
files={}
REPORT="reports/research/NinePairBoundary/native_20261224_135901"
def save(rel,b,original=None):
 p=bundle/rel;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
 assert read(p)==b
 files[rel]={"sha256":sha(b),"bytes":len(b),"original_path":str(original) if original else None}
def copy(rel,p):save(rel,read(p),p)
copy("research/checkpoints/d13-nine-pair-boundary/P196/UniformSixRelaxationProbe/NinePairBoundary.lean",t["source"])
copy(REPORT+"/history/NinePairBoundary.original_cd54.lean",ft["source"])
for fn in ["strict-object-verification.json","strict-build-0.json","target-0.json","strict-build-0.log","official-same-object-replay-0.json","official-same-object-replay-0.log","audit-imported-endpoints-0.json","audit-imported-endpoints-0.log","AuditTarget0.lean"]:
 copy(REPORT+"/accepted/"+fn,OUT/fn)
for fn in ["strict-object-verification.json","strict-build-0.json","target-0.json","strict-build-0.log"]:
 copy(REPORT+"/failed_attempt01/"+fn,OLD/fn)
for fn in ["config.json","accepted_helpers.py","verify.py"]:
 copy(REPORT+"/native/"+fn,ROOT/fn)
 copy(REPORT+"/failed_attempt01/native/"+fn,OLD.parent/fn)
copy(REPORT+"/native/RESTORE.json",restore)
for row in m["accepted_leaf_recovery"]:
 d=OUT/"accepted_evidence"/row["module"]
 for fn in row["raw_evidence"]:copy(REPORT+"/accepted_leaves/"+row["module"]+"/"+fn,d/fn)
buf=io.BytesIO()
with gzip.GzipFile(filename="",mode="wb",fileobj=buf,compresslevel=9,mtime=0) as f:f.write(obj)
gz=buf.getvalue();encoded=base64.b64encode(gz)+b"\n"
assert gzip.decompress(base64.b64decode(encoded))==obj
assert gz[4:8]==b"\0\0\0\0"
objrel=REPORT+"/objects/"+MODULE+".olean.gz.b64"
save(objrel,encoded,t["object"])
read(t["source"],SOURCE);read(t["object"],OBJECT)
record={"schema":1,"status":"INDEPENDENT_NATIVE_STRICT_REPLAY_IMPORTED_AUDIT_INTAKE_PASS",
 "module":MODULE,"source_sha256":SOURCE,"source_bytes":len(src),"object_sha256":OBJECT,"object_bytes":len(obj),
 "master_sha256":MASTER,"target_sha256":sha(read(OUT/"target-0.json")),
 "compiled_object_replayed_identically":True,"actions":[t[k] for k in ["build","replay","endpoint_audit"]],
 "endpoint_axioms":t["axioms"],"actual_source_object_pairs_rehashed":132,"actual_input_files_rehashed":443,
 "actual_project_import_closure":119,"runtime_binaries_rehashed":True,"accepted_leaves_checked":leaf_rows,
 "old_dependency_compilations":0,"old_dependency_replays":0,
 "object_encoding":{"format":"gzip-level9-mtime0-empty-filename/base64-newline","path":objrel,"sha256":sha(encoded),"bytes":len(encoded),"gzip_sha256":sha(gz),"gzip_bytes":len(gz),"actual_native_roundtrip_pass":True},
 "prior_attempt":{"status":"REJECTED_STRICT_COMPILE_FAILURE","source_sha256":ft["source_sha256"],"build_exit":1,"seconds":ft["build"]["seconds"],"master_sha256":sha(read(OLD/"strict-object-verification.json")),"log_sha256":sha(flog),"object_exists":False,"official_replay":False,"imported_audit":False,"sorryAx_diagnostic_rejected":True},
 "new_compiler_checker_or_search_by_auditor":False,"gate_source_files_mutated":False,
 "publication_parent":"9f3057e67f5c57bee3fb591f518f4ea9919f631b",
 "publication_branch":"research/d13-nine-pair-boundary","p196":"UNDECIDED"}
save(REPORT+"/INTAKE.json",(json.dumps(record,indent=2,sort_keys=True)+"\n").encode())
copy(REPORT+"/publication_audit.py",__file__)
index={"schema":1,"status":"LOCAL_CURATED_BUNDLE_READY_NO_GIT_REF_CHANGED","files":files,"file_count":len(files),"report_root":REPORT}
(PUB/"FILE_INDEX.json").write_text(json.dumps(index,indent=2,sort_keys=True)+"\n")
print(json.dumps({"status":record["status"],"object_bytes":len(obj),"encoded_bytes":len(encoded),"files":len(files),"index":str(PUB/"FILE_INDEX.json"),"intake_sha256":files[REPORT+"/INTAKE.json"]["sha256"]}))

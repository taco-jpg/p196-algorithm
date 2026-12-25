import argparse,hashlib,json,pathlib,zipfile,stat,time,resource,signal
ap=argparse.ArgumentParser();ap.add_argument("--zip",required=True);ap.add_argument("--root",required=True);ap.add_argument("--binding",required=True);a=ap.parse_args()
resource.setrlimit(resource.RLIMIT_AS,(2147483648,2147483648))
def alarm(s,f): raise TimeoutError("Outer intake exceeded120 seconds")
signal.signal(signal.SIGALRM,alarm);signal.alarm(120);start=time.monotonic()
C=json.loads(pathlib.Path(a.binding).read_bytes());root=pathlib.Path(a.root);root.mkdir(parents=True,exist_ok=True)
assert not (root/"OUTER_INDEX.json").exists() and not (root/"outer").exists()
def pin(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def enc(o):return (json.dumps(o,indent=2,sort_keys=True)+"\n").encode()
zpath=pathlib.Path(a.zip);h=hashlib.sha256();size=0
with zpath.open("rb") as f:
 for b in iter(lambda:f.read(1<<20),b""):h.update(b);size+=len(b)
assert size==C["bytes"] and h.hexdigest()==C["sha256"]
index={};folded=set();total=0
with zipfile.ZipFile(zpath) as z:
 assert len(z.infolist())<=4096
 for e in z.infolist():
  if e.is_dir():continue
  p=pathlib.PurePosixPath(e.filename)
  assert not p.is_absolute() and ".." not in p.parts and "\\" not in e.filename and str(p)==e.filename
  assert e.filename.casefold() not in folded;folded.add(e.filename.casefold())
  assert stat.S_IFMT(e.external_attr>>16) in (0,stat.S_IFREG) and not e.flag_bits&1 and e.file_size<=134217728
  total+=e.file_size;assert total<=1073741824
  with z.open(e) as f:b=f.read()
  assert len(b)==e.file_size
  dst=root/"outer"/pathlib.Path(*p.parts);dst=dst.with_name(dst.name+".bin");dst.parent.mkdir(parents=True,exist_ok=True)
  with dst.open("xb") as f:f.write(b)
  index[e.filename]=dict(pin(b),local_path=str(dst))
(root/"OUTER_INDEX.json").write_bytes(enc(index))
def read(name):
 keys=[n for n in index if pathlib.PurePosixPath(n).name==name];assert len(keys)==1,(name,keys)
 n=keys[0];return json.loads(pathlib.Path(index[n]["local_path"]).read_bytes()),dict(index[n],original_path=n)
pre,pp=read("w20-prebuild-verification.json");res,rp=read("w20-resource-monitor.json")
assert pre["source_commit"]==res["source_commit"]==C["source_commit"] and pre["inputs_sha256"]==C["inputs_sha256"]
assert pre["driver_sha256"]==res["scope_driver_sha256"]==C["driver_sha256"] and res["scope_adapter_sha256"]==C["adapter_sha256"]
assert res["driver_receipt_sha256"]==pp["sha256"] and pre["status"]=="DRIVER_FAILED"
assert pre["canonical_started"] is False and res["canonical_was_started"] is False and pre["prebuild_ledger_modified"] is False
assert pre["ledger_before_sha256"]==C["expected_ledger_sha256"] and res["invocation_limit_seconds"]==res["module_limit_seconds"]==1200 and res["memory_limit_bytes"]==6442450944
assert [r["module"] for r in pre["rows"] if r["status"]=="built-unreplayed"]==C["expected_rows_built"] and len(res["invocations"])==C["expected_invocations"]
active=pre["active_target"];module=active["module"];source=C["source_files"]["lean/"+module.replace(".","/")+".lean"]
summary={"schema":"p196-original-evidence-outer-authentication-v1","status":"ORIGINAL_EVIDENCE_OUTER_AUTHENTICATED","source_commit":C["source_commit"],"original_run_id":C["original_run_id"],"original_job_id":C["original_job_id"],"artifact_id":C["artifact_id"],"artifact_bytes":size,"artifact_sha256":h.hexdigest(),"connector_file_id":C["connector_file_id"],"original_artifact_acquisitions":1,"outer_passes":1,"outer_members":len(index),"prebuild_receipt":pp,"resource_receipt":rp,"prebuild_status":pre["status"],"errors":pre["errors"],"actual_interrupted_module":module,"actual_interrupted_source_pin":source,"actual_module_totals_seconds":res["module_totals_seconds"],"actual_resource_violations":res["violations"],"native_invocations":res["invocations"],"completed_rows":pre["rows"],"active_target":active,"canonical_started":False,"ledger_modified":False,"partial_zip_acquired":False,"inner_passes":0,"new_keys_computed":0,"new_objects_authenticated":False,"acceptance_inferred":False,"elapsed_seconds":time.monotonic()-start,"limits":{"wall_seconds":120,"virtual_memory_bytes":2147483648}}
raw=enc(summary);(root/"EVIDENCE_AUTHENTICATION.json").write_bytes(raw);signal.alarm(0)
print(json.dumps({"summary":pin(raw),"summary_path":str(root/"EVIDENCE_AUTHENTICATION.json"),"actual_interrupted_module":module,"source":source,"module_costs":res["module_totals_seconds"],"violations":res["violations"],"completed":[{k:r.get(k) for k in ["module","status","returncode"]} for r in pre["rows"]],"raw_receipts":{"prebuild":pp,"resource":rp},"outer_members":len(index),"elapsed_seconds":time.monotonic()-start},sort_keys=True))


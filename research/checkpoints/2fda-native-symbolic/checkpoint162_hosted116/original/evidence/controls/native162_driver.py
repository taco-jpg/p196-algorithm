#!/usr/bin/env python3
"""Restore pinned accepted providers and run only the requested native targets."""
from pathlib import Path
import base64,gzip,hashlib,io,json,os,re,resource,signal,subprocess,sys,time,traceback,urllib.request,zlib
BASE=Path(os.environ["RUNNER_TEMP"])/"p196-2fda-native162"
CONFIG=Path(__file__).with_name("native162-inputs.json")
REPO="taco-jpg/p196-algorithm"
CACHE=BASE/"wire";PARENTS=BASE/"parents";LIB=PARENTS/"lib";SOURCES=PARENTS/"sources";OUT=BASE/"evidence"
ALLOWED={"propext","Classical.choice","Quot.sound"}
LIMIT={"address_space_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1210,"threads":1}
def pin(data):
 return {"blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest(),"sha256":hashlib.sha256(data).hexdigest(),"bytes":len(data)}
def exact(data,p):
 assert pin(data)=={k:p[k] for k in ("blob","sha256","bytes")},("identity",p,pin(data))
 return data
def save(path,value):
 path.parent.mkdir(parents=True,exist_ok=True)
 tmp=path.with_name(path.name+".tmp")
 tmp.write_text(json.dumps(value,indent=2)+"\n")
 tmp.replace(path)
def get_blob(p):
 assert re.fullmatch("[0-9a-f]{40}",p["blob"])
 path=CACHE/p["blob"]
 if path.exists():return exact(path.read_bytes(),p)
 local=subprocess.run(["git","cat-file","blob",p["blob"]],capture_output=True)
 if local.returncode==0:data=local.stdout
 else:
  request=urllib.request.Request("https://api.github.com/repos/"+REPO+"/git/blobs/"+p["blob"],
    headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28"})
  with urllib.request.urlopen(request,timeout=60) as response:row=json.load(response)
  assert row["sha"]==p["blob"] and row["encoding"]=="base64"
  data=base64.b64decode(row["content"])
 exact(data,p);path.write_bytes(data);return data
def encoded(data):
 return base64.b64decode("".join(data.split()),validate=True)
def inflate(data,codec,n):
 if codec=="gzip":
  with gzip.GzipFile(fileobj=io.BytesIO(data)) as stream:
   raw=stream.read(n+1);assert len(raw)==n and stream.read(1)==b""
  return raw
 assert codec=="zlib"
 d=zlib.decompressobj();raw=d.decompress(data,n+1)
 assert len(raw)==n and d.eof and not d.unused_data and not d.unconsumed_tail
 return raw
def archive_pin(row):
 return {"blob":row.get("blob",row.get("git_blob_sha1_computed")),"sha256":row["sha256"],"bytes":row["bytes"]}
def restore(locator,expected):
 kind=locator["kind"]
 if kind=="public_git_utf8_source_blob":
  assert locator["pin"]==expected
  return get_blob(expected)
 if kind=="literal_utf8":
  return exact(locator["text"].encode(),expected)
 if kind=="existing_archive_descriptor":
  text=locator["complete_descriptor_text"].encode();exact(text,locator["descriptor_pin"]);d=json.loads(text)
  ct=d["compressed_transport"];parts=[];offset=0
  for index,row in enumerate(ct["parts"]):
   b=get_blob(archive_pin(row));part=json.loads(b);chunk=encoded(part["data"])
   assert row["compressed_offset"]==offset and part["compressed_offset"]==offset
   assert len(chunk)==row["compressed_slice_bytes"]==part["compressed_slice_bytes"]
   assert hashlib.sha256(chunk).hexdigest()==row["compressed_slice_sha256"]==part["compressed_slice_sha256"]
   assert part["encoding"]=="base64-of-zlib-stream-slice" and part["slice_index"]==index
   parts.append(chunk);offset+=len(chunk)
  compressed=b"".join(parts);assert len(compressed)==ct["bytes"] and hashlib.sha256(compressed).hexdigest()==ct["sha256"]
  return exact(inflate(compressed,"zlib",expected["bytes"]),expected)
 if kind=="existing_exporter04_record_segments":
  loc=locator["complete_record_locator"];parts=[]
  for seg in loc["segments"]:
   text=get_blob(seg["part"]).decode("utf-8")
   parts.append(text[seg["part_start"]:seg["part_end_exclusive"]])
  record="".join(parts).encode();exact(record,loc["record_text"]);r=json.loads(record)
  assert r["encoding"]=="zlib+base64" and r["sha256"]==expected["sha256"] and r["bytes"]==expected["bytes"]
  return exact(inflate(encoded(r["data"]),"zlib",expected["bytes"]),expected)
 if kind=="existing_original_encoded_record":
  b=locator["complete_binding"]
  if isinstance(locator["packet"],dict):
   text=get_blob(locator["packet"]).decode("utf-8")
  else:
   resolved=locator["resolved_packet"];pieces=[];offset=0
   for part in resolved["literal_parts"]:
    assert part["start"]==offset
    data=get_blob(part["pin"]);pieces.append(data);offset+=len(data);assert part["end_exclusive"]==offset
   text=exact(b"".join(pieces),resolved["logical"]).decode("utf-8")
  if "original_character_slice" in b:
   sl=b["original_character_slice"];record=text[sl["start"]:sl["end_exclusive"]].encode()
   exact(record,b["record_text"]);r=json.loads(record)
  else:
   packet=json.loads(text);r=packet["files"][b["original_path"]]
   record=json.dumps(r,separators=(",",":"),ensure_ascii=False).encode();exact(record,b["compact_record"])
   exact(r["data"].encode("ascii"),b["encoded_data_identity"])
  assert r["encoding"]=="zlib+base64" and r["sha256"]==expected["sha256"] and r["bytes"]==expected["bytes"]
  return exact(inflate(encoded(r["data"]),"zlib",expected["bytes"]),expected)
 if kind=="existing_gzip_base64_literal_parts":
  pieces=[];offset=0
  for part in locator["literal_parts"]:
   assert part["start"]==offset
   data=get_blob(part["pin"]);pieces.append(data);offset+=len(data);assert part["end_exclusive"]==offset
  wire=b"".join(pieces);exact(wire,locator["opaque"])
  return exact(inflate(encoded(wire.decode("ascii")),"gzip",expected["bytes"]),expected)
 if kind=="existing_raw_base64_literal_parts":
  pieces=[];offset=0
  for part in locator["literal_parts"]:
   assert part["start"]==offset
   data=get_blob(part["pin"]);pieces.append(data);offset+=len(data);assert part["end_exclusive"]==offset
  wire=b"".join(pieces);exact(wire,locator["opaque"])
  assert re.fullmatch(rb"[A-Za-z0-9+/]*={0,2}",wire) is not None
  return exact(base64.b64decode(wire,validate=True),expected)
 if kind=="existing_native_zlib_json_packet":
  packet=json.loads(get_blob(locator["packet"]))
  for k,v in locator["required_packet_fields"].items():assert packet[k]==v,(k,packet[k],v)
  payload=packet[locator["payload_field"]];exact(payload.encode("ascii"),locator["encoded_identity"])
  compressed=encoded(payload);exact(compressed,locator["compressed_identity"])
  return exact(inflate(compressed,"zlib",expected["bytes"]),expected)
 raise AssertionError("Unsupported pinned locator "+kind)
def imports(text):
 return re.findall(r"^import\s+(\S+)\s*$",text,re.M)
def write_exact(path,data,p):
 exact(data,p);path.parent.mkdir(parents=True,exist_ok=True)
 with path.open("xb") as stream:stream.write(data)
 path.chmod(0o444)
def materialize(cfg):
 report=OUT/"materialization.json";assert not report.exists()
 state={"schema":"p196.native162.hosted-materialization.v1","status":"RUNNING","configuration":pin(CONFIG.read_bytes()),"rows":[],"provider_compilations":0,"provider_replays":0,"new_object_encodings":0,"source_decodes":0,"object_decodes":0,"completed_modules":[]}
 save(report,state)
 try:
  donor_rows={};donor_root=None
  if cfg.get("parent_reuse"):
   reuse=cfg["parent_reuse"];donor_root=Path(os.environ["P196_PARENT_REUSE"])
   donor_bytes=(donor_root/"evidence/materialization.json").read_bytes();exact(donor_bytes,reuse["materialization"])
   donor=json.loads(donor_bytes);assert donor["status"]==reuse["original_materialization_status"] and donor["configuration"]==reuse["configuration"]
   donor_rows={r["module"]:r for r in donor["rows"]}
   assert len(donor_rows)==reuse["accepted_parent_pairs"]
   state["parent_reuse"]=reuse;state["reused_source_files"]=0;state["reused_object_files"]=0
  seen=set()
  for row in cfg["parents"]:
   assert all(n in seen or n in ("Std","Lean") or n.startswith("Init.") for n in row["imports"]),row["module"]
   rel=row["module"].replace(".","/")
   for kind,directory,suffix in (("source",SOURCES,".lean"),("object",LIB,".olean")):
    state["current"]={"module":row["module"],"kind":kind,"expected":row[kind],"locator":row["locators"][kind]["kind"],"status":"RESTORING"};save(report,state)
    if row["module"] in donor_rows:
     donor=donor_rows[row["module"]]
     assert all(donor[k]==row[k] for k in ("source","object","imports"))
     donor_path=donor_root/"parents"/("sources" if kind=="source" else "lib")/(rel+suffix)
     raw=exact(donor_path.read_bytes(),row[kind]);state["reused_"+kind+"_files"]+=1
    else:
     raw=restore(row["locators"][kind],row[kind])
     if row["locators"][kind]["kind"] not in ("public_git_utf8_source_blob","literal_utf8"):state[kind+"_decodes"]+=1
    write_exact(directory/(rel+suffix),raw,row[kind])
    if kind=="source":assert imports(raw.decode("utf-8"))==row["imports"]
   seen.add(row["module"]);state["rows"].append({k:row[k] for k in ("module","source","object","imports")});state["completed_modules"].append(row["module"]);save(report,state)
  state["status"]="PASSED";state.pop("current",None)
 except BaseException as error:
  state["status"]="FAILED";state["error"]={"type":type(error).__name__,"message":str(error),"traceback":traceback.format_exc()};raise
 finally:
  save(report,state);print(json.dumps({"materialization":state["status"],"pairs":len(state["rows"]),"proof_invocations":0}),flush=True)
def axioms(text,names):
 result={}
 for m in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",text,re.S):
  assert m.group(1) not in result
  result[m.group(1)]=[x.strip() for x in (m.group(2) or "").split(",") if x.strip()]
 assert list(result)==names,(list(result),names)
 assert all(len(v)==len(set(v)) and set(v)<=ALLOWED for v in result.values())
 return result
def stage(run,name,command,env,cwd,cpu):
 log=run/(name+".log");start=time.monotonic()
 def limits():
  resource.setrlimit(resource.RLIMIT_AS,(LIMIT["address_space_bytes"],)*2)
  resource.setrlimit(resource.RLIMIT_CPU,(LIMIT["cpu_seconds"],)*2)
  os.sched_setaffinity(0,{cpu})
 print(json.dumps({"stage_started":name,"command":command,"cwd":str(cwd)}),flush=True)
 timeout=False
 with log.open("xb") as stream:
  child=subprocess.Popen(command,cwd=cwd,env=env,stdout=stream,stderr=subprocess.STDOUT,preexec_fn=limits,start_new_session=True)
  try:code=child.wait(timeout=LIMIT["wall_seconds"])
  except subprocess.TimeoutExpired:
   timeout=True;os.killpg(child.pid,signal.SIGKILL);code=child.wait()
 row={"name":name,"command":command,"cwd":str(cwd),"LEAN_PATH":str(LIB),"cpu_affinity":[cpu],"limits":LIMIT,"exit_code":code,"wall_timeout":timeout,"elapsed_seconds":time.monotonic()-start,"status":"passed" if code==0 and not timeout else "failed","log_pin":pin(log.read_bytes())}
 print(json.dumps({"stage_finished":row}),flush=True);save(run/(name+".json"),row);return row
def target(cfg,key):
 spec=next(r for r in cfg["targets"] if r["key"]==key)
 run=OUT/key;assert not run.exists();run.mkdir(parents=True)
 state={"schema":"p196.native162.hosted-target.v1","status":"PREFLIGHT","target":spec,"configuration":pin(CONFIG.read_bytes()),"driver":pin(Path(__file__).read_bytes()),"stages":[],"provider_compilations":0,"provider_replays":0,"proof_invocations":0,"new_object_encodings":0,"actual196_resolved":False}
 save(run/"result.json",state);snapshot={}
 try:
  mat=json.loads((OUT/"materialization.json").read_bytes());assert mat["status"]=="PASSED"
  expected={r["module"]:r for r in cfg["parents"]}
  for prior in cfg["targets"]:
   if prior["key"]==key:break
   path=OUT/prior["key"]/"result.json"
   if path.exists():
    result=json.loads(path.read_bytes())
    if result["status"]=="PASSED":expected[prior["module"]]={"module":prior["module"],"source":prior["source"],"object":result["object"],"imports":prior["imports"]}
  missing=[n for n in spec["imports"] if n not in expected and n not in ("Std","Lean") and not n.startswith("Init.")]
  if missing:state["status"]="BLOCKED_MISSING_ACCEPTED_PARENT";state["missing"]=missing;return
  needed=set()
  def visit(n):
   if n in ("Std","Lean") or n.startswith("Init."):return
   if n in needed:return
   assert n in expected,n
   for i in expected[n]["imports"]:visit(i)
   needed.add(n)
  for n in spec["imports"]:visit(n)
  for n in sorted(needed):
   row=expected[n];rel=n.replace(".","/")
   for kind,directory,suffix in (("source",SOURCES,".lean"),("object",LIB,".olean")):
    path=directory/(rel+suffix);exact(path.read_bytes(),row[kind]);snapshot[str(path)]=row[kind]
  work=BASE/"candidates"/key;source=work/(spec["module"].replace(".","/")+".lean")
  raw=get_blob(spec["source"]);write_exact(source,raw,spec["source"]);write_exact(run/"source.lean.txt",raw,spec["source"]);text=raw.decode("utf-8")
  assert imports(text)==spec["imports"]
  assert not re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe\s+(?:def|theorem))\b",text,re.M)
  assert "set_option warningAsError false" not in text
  namespaces=re.findall(r"^namespace\s+(\S+)\s*$",text,re.M);assert namespaces==[spec["namespace"]]
  names=[spec["namespace"]+"."+n for n in re.findall(r"^theorem\s+([A-Za-z0-9_]+)",text,re.M)]
  prints=re.findall(r"^#print axioms\s+(\S+)\s*$",text,re.M)
  assert names==spec["endpoints"] and [n if "." in n else spec["namespace"]+"."+n for n in prints]==names
  runtime=json.loads((OUT/"runtime.json").read_bytes());assert runtime["status"]=="PASSED"
  compiler=runtime["compiler"]["path"];checker=runtime["checker"]["path"]
  for label in ("compiler","checker"):
   row=runtime[label];data=Path(row["path"]).read_bytes();assert hashlib.sha256(data).hexdigest()==row["sha256"] and len(data)==row["bytes"]
  obj=run/(spec["module"].split(".")[-1]+".olean");dest=LIB/(spec["module"].replace(".","/")+".olean")
  assert not dest.exists()
  env=dict(os.environ,LEAN_PATH=str(LIB),LEAN_NUM_THREADS="1")
  env["PATH"]=str(Path(compiler).parent)+os.pathsep+env["PATH"]
  for k in ("GH_TOKEN","GITHUB_TOKEN","LEAN_SYSROOT"):env.pop(k,None)
  cpu=min(os.sched_getaffinity(0))
  plan={"source":spec["source"],"imports":spec["imports"],"endpoints":names,"native_parent_count":len(needed),"input_files":snapshot,"runtime":runtime,"limits":LIMIT,"allowed_axioms":sorted(ALLOWED),"actual_used_library":str(LIB),"provider_compilations":0,"provider_replays":0}
  save(run/"plan.json",plan);state["plan"]=pin((run/"plan.json").read_bytes())
  state["status"]="RUNNING";save(run/"result.json",state)
  row=stage(run,"strict-build",[compiler,"-j1","-DwarningAsError=true","-Dprofiler=true","-Dprofiler.threshold=1000","-o",str(obj),str(source)],env,work,cpu)
  state["stages"].append(row);state["proof_invocations"]+=1;save(run/"result.json",state)
  if row["status"]!="passed":state["status"]="FAILED_STRICT";return
  state["object"]=pin(obj.read_bytes());obj.chmod(0o444)
  if spec.get("expected_object") is not None:assert state["object"]==spec["expected_object"],"Recovered object differs from original"
  state["build_axioms"]=axioms((run/"strict-build.log").read_text(),names)
  dest.parent.mkdir(parents=True,exist_ok=True);os.link(obj,dest)
  row=stage(run,"official-replay",[checker,spec["module"]],env,work,cpu)
  state["stages"].append(row);state["proof_invocations"]+=1;save(run/"result.json",state)
  if row["status"]!="passed":state["status"]="FAILED_REPLAY";return
  exact(obj.read_bytes(),state["object"]);exact(dest.read_bytes(),state["object"])
  audit=run/"ImportedAudit.lean"
  if "literal_type_audit" in spec:
   assert cfg["literal_type_audit_allowlist"][spec["module"]]==spec["literal_type_audit"]
   literal=get_blob(spec["literal_type_audit"])
   audit.write_bytes(literal+b"\n"+"".join("#check @"+n+"\n" for n in names).encode("utf-8"))
   state["literal_type_audit_source"]=spec["literal_type_audit"]
  else:
   audit.write_text("import "+spec["module"]+"\n"+"".join("#check @"+n+"\n#print axioms "+n+"\n" for n in names))
  audit.chmod(0o444)
  state["imported_audit_identity"]=pin(audit.read_bytes())
  row=stage(run,"imported-audit",[compiler,"-j1","-DwarningAsError=true","-Dpp.deepTerms=true","-Dpp.maxSteps=1000000",str(audit)],env,work,cpu)
  state["stages"].append(row);state["proof_invocations"]+=1;save(run/"result.json",state)
  if row["status"]!="passed":state["status"]="FAILED_IMPORTED_AUDIT";return
  audit_log=(run/"imported-audit.log").read_text()
  assert "⋯" not in audit_log and "…" not in audit_log,"Truncated imported type"
  state["complete_type_output_no_ellipsis"]=True
  state["imported_axioms"]=axioms(audit_log,names)
  assert state["build_axioms"]==state["imported_axioms"]
  exact(obj.read_bytes(),state["object"]);exact(dest.read_bytes(),state["object"])
  source_dest=SOURCES/(spec["module"].replace(".","/")+".lean");source_dest.parent.mkdir(parents=True,exist_ok=True);os.link(source,source_dest)
  state["same_object_unchanged"]=True;state["audited_public_theorems"]=len(names);state["status"]="PASSED"
 except BaseException as error:
  state["status"]="DRIVER_EXCEPTION";state["error"]={"type":type(error).__name__,"message":str(error),"traceback":traceback.format_exc()}
 finally:
  failures=[]
  for path,p in snapshot.items():
   try:exact(Path(path).read_bytes(),p)
   except BaseException as error:failures.append({"path":path,"error":str(error)})
  state["terminal_identity_errors"]=failures;state["input_files_unchanged"]=not failures
  if failures:state["previous_status"]=state["status"];state["status"]="FAILED_TERMINAL_IDENTITY"
  save(run/"result.json",state)
  print(json.dumps({"target":key,"status":state["status"],"object":state.get("object"),"audited":state.get("audited_public_theorems"),"error":state.get("error")}),flush=True)
def summary(cfg):
 rows=[]
 for target in cfg["targets"]:
  path=OUT/target["key"]/"result.json"
  rows.append(json.loads(path.read_bytes()) if path.exists() else {"target":target,"status":"UNSTARTED"})
 result={"schema":"p196.native162.hosted-summary.v1","status":"PASSED" if all(r["status"]=="PASSED" for r in rows) else "INCOMPLETE_OR_FAILED","targets":rows,"provider_compilations":0,"provider_replays":0,"actual196_resolved":False}
 save(OUT/"summary.json",result);print(json.dumps({"status":result["status"],"targets":[{"key":r["target"]["key"],"status":r["status"]} for r in rows]}),flush=True)
 if result["status"]!="PASSED":sys.exit(1)
def main():
 assert os.environ["GITHUB_REPOSITORY"]==REPO
 for d in (BASE,CACHE,OUT):d.mkdir(parents=True,exist_ok=True)
 cfg=json.loads(CONFIG.read_bytes())
 if sys.argv[1]=="materialize":materialize(cfg)
 elif sys.argv[1]=="target":target(cfg,sys.argv[2])
 elif sys.argv[1]=="summary":summary(cfg)
 else:raise ValueError(sys.argv[1])
if __name__=="__main__":main()

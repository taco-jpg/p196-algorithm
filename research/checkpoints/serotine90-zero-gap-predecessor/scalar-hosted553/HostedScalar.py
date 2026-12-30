#!/usr/bin/env python3
"""First hosted entry of the reviewed Std-only scalar; unchanged original three-gate driver."""
import argparse,base64,gzip,hashlib,json,os,pathlib,subprocess,sys
P=pathlib.Path
def ident(b):
 return {"bytes":len(b),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"sha256":hashlib.sha256(b).hexdigest()}
def pin(p,want):
 got=ident(P(p).read_bytes())
 for k,v in want.items():
  if k in got and got[k]!=v:raise RuntimeError("Identity mismatch "+str(p)+" "+k)
 return got
def put(p,obj):
 P(p).write_text(json.dumps(obj,indent=2,sort_keys=True)+"\n")
def call(args,cwd=None):
 return subprocess.check_output(list(map(str,args)),cwd=cwd,text=True).strip()
ap=argparse.ArgumentParser();ap.add_argument("--root",required=True);ap.add_argument("--lean-root",required=True);ap.add_argument("--checker-repo",required=True);ap.add_argument("--out",required=True);a=ap.parse_args()
root=P(a.root).resolve();leanroot=P(a.lean_root).resolve();repo=P(a.checker_repo).resolve();out=P(a.out).resolve()
out.mkdir(parents=True,exist_ok=False)
evidence={"schema":"p196.scalar-hosted553-original-entry.v1","status":"PREPARATION_STARTED","native_started":False,"source_commit":os.environ["GITHUB_SHA"],"upstream_checker_commit":"e11f65c651edd58d68ba260015d2bfde5102cd7f","original_failed_source":"cc4a34a7b98d0935abedcf1b0b86a766e09a806d","selected_source":"3f449c1a9abee4c12249767f5cc904b3431a8425","source_peer":"4cf0265bc0a4bb7d477830f743f8dbc5b826b623","accepted_p196_provider_rebuilds":0,"accepted_p196_provider_replays":0}
rc=1
try:
 if os.environ.get("GITHUB_RUN_ATTEMPT")!="1":raise RuntimeError("Only first original workflow attempt permitted")
 source=root/"Selected.lean";audit=root/"Audit.lean";driver=root/"RunNewModule.py"
 si=pin(source,{"git_blob":"3f449c1a9abee4c12249767f5cc904b3431a8425","bytes":5476,"sha256":"76b423aa9d529e05d3d7d0ed9b8ef5534c3475e5aca07dc2165cd175e4705f7a"})
 ai=pin(audit,{"git_blob":"d1fdde35d5dc513c5293a176c7c129d2e8d6fa7f","bytes":1677,"sha256":"f6849ae048daeaeab6ad63f56cca7675e6e35be9b1df0359db4f230ab537f2a5"})
 pin(driver,{"git_blob":"fc6315a812dd8905164073197ae289cf51a753ba","bytes":7558,"sha256":"e40ab9bc0608df286aba4209a86baefcb723a0129882b16f9fe48fe1b9d69034"})
 if call(["git","rev-parse","HEAD"],repo)!=evidence["upstream_checker_commit"]:raise RuntimeError("Wrong checker source")
 if call(["git","status","--porcelain","--untracked-files=no"],repo):raise RuntimeError("Modified checker tracked source")
 pin(repo/"Main.lean",{"git_blob":"c7a73b69eb03b5d710975104fc8e0c98d99c7964"})
 if (repo/"lean-toolchain").read_text().strip()!="leanprover/lean4:v4.19.0":raise RuntimeError("Checker toolchain mismatch")
 lean=leanroot/"bin/lean";checker=repo/".lake/build/bin/lean4checker"
 if call([lean,"--version"])!="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)":raise RuntimeError("Wrong Lean version")
 li=pin(lean,{"bytes":8880,"git_blob":"1d71eb1937c09bbb698499dfa83dc5cdd5900c7d","sha256":"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"})
 std=pin(leanroot/"lib/lean/Std.olean",{"bytes":17800,"git_blob":"f501714cd82660426dc0e0cbc8304923ffe4835f"})
 ci=ident(checker.read_bytes())
 evidence["runtime"]={"lean":li,"Std":std,"checker":ci,"checker_build":"New executable built only from exact clean official commit; not represented as historical binary","historical_checker_matches":ci["git_blob"]=="a7fa18115acdb60eb49cd24ca18c66b7f6222b4d"}
 context=out/"CONTEXT.json"
 put(context,{"schema":"p196.std-only-closed-import-context.v1","providers":[],"LEAN_PATH":str(leanroot/"lib/lean"),"direct_imports":["Std"],"source_pin":si,"qualification":"No P196 project dependency. The full original scalar source imports only Std."})
 plan={"schema":"p196.new-module-plan.v1","module":"P196.Direct196Nongrowth.Earlier000TenEightEightAncestorScalar","source_commit":os.environ["GITHUB_SHA"],"attempt":"root838-scalar-source02-first-hosted553","lean_root":str(leanroot),"checker":str(checker),"runtime":{"lean":li,"checker":ci},"context_receipt":str(context),"context_pin":ident(context.read_bytes()),"accepted_new_modules":[],"source":{"path":str(source),"identity":si},"audit":{"path":str(audit),"identity":ai},"imports":["Std"],"endpoints":["P196.Direct196Nongrowth.Earlier000TenEightEightAncestorScalar.flat_one_ten_ancestor_sources","P196.Direct196Nongrowth.Earlier000TenEightEightAncestorScalar.flat_one_then_growing_one_lower_two"]}
 put(out/"ENTRY_PLAN.json",plan)
 evidence["native_started"]=True;put(out/"HOSTED_STATE.json",evidence)
 with (out/"driver.stdout.log").open("wb") as stdout,(out/"driver.stderr.log").open("wb") as stderr:
  run=subprocess.run([sys.executable,str(driver),"--plan",str(out/"ENTRY_PLAN.json"),"--out",str(out/"native")],stdout=stdout,stderr=stderr)
 rc=run.returncode;evidence["driver_returncode"]=rc
 qpath=out/"native/RESULT.json"
 if qpath.exists():
  q=json.loads(qpath.read_text());evidence["original_receipt"]=ident(qpath.read_bytes());evidence["native_status"]=q["status"]
  if q["status"]=="PASS" and rc==0:
   raw=P(q["object"]["path"]).read_bytes()
   if ident(raw)!=q["object"]["identity"]:raise RuntimeError("Object changed after original driver")
   wire=base64.b64encode(gzip.compress(raw,compresslevel=9,mtime=0))+b"\n"
   if gzip.decompress(base64.b64decode(wire))!=raw:raise RuntimeError("Transport roundtrip")
   (out/"accepted-object.gz.b64.txt").write_bytes(wire)
   evidence["object"]={"original":q["object"],"wire":ident(wire)}
   evidence["status"]="ORIGINAL_THREE_GATES_PASS"
  else:evidence["status"]="ORIGINAL_NATIVE_REJECTED"
 else:evidence["status"]="DRIVER_STOPPED_BEFORE_RECEIPT"
except BaseException as e:
 evidence["status"]="PREPARATION_OR_TRANSPORT_FAILED";evidence["failure"]=type(e).__name__+": "+str(e);rc=1
finally:
 put(out/"HOSTED_STATE.json",evidence)
 files={}
 for p in sorted(out.rglob("*")):
  if not p.is_file() or p.is_symlink() or "/lib/" in str(p) or p.name in ("EXPORT.json","EXPORT.b64.txt"):continue
  if p.suffix in (".json",".log",".lean",".txt"):files[str(p.relative_to(out))]=p.read_text()
 packet=json.dumps({"schema":"p196.hosted553-original-evidence-export.v1","files":files},ensure_ascii=False,sort_keys=True)+"\n"
 encoded=base64.b64encode(packet.encode()).decode()
 (out/"EXPORT.json").write_text(packet);(out/"EXPORT.b64.txt").write_text(encoded+"\n")
 print("P196553_EXPORT_META:"+json.dumps({"packet":ident(packet.encode()),"base64_bytes":len(encoded),"state":evidence["status"]}),flush=True)
 chunks=[encoded[i:i+12000] for i in range(0,len(encoded),12000)]
 for i,c in enumerate(chunks):print("P196553_CHUNK:"+str(i)+"/"+str(len(chunks))+":"+c,flush=True)
 print("P196553_STATUS:"+json.dumps(evidence),flush=True)
sys.exit(rc)

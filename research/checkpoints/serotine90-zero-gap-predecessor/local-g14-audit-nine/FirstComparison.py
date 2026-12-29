import ast, hashlib, json, pathlib, re, textwrap
P=pathlib.Path(__file__).resolve().parent
D=pathlib.Path("/workspace/scratch/0650993c5835/.p196-runtime/main14")
def j(p): return json.loads(p.read_text())
def ident(data):
 return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()}
def fi(p):
 n=p.stat().st_size; sha=hashlib.sha256(); git=hashlib.sha1(b"blob "+str(n).encode()+b"\0")
 with p.open("rb") as f:
  for b in iter(lambda:f.read(1024*1024),b""): sha.update(b); git.update(b)
 return {"bytes":n,"sha256":sha.hexdigest(),"git_blob":git.hexdigest()}
def equalpin(a,b):
 assert a["bytes"]==b["bytes"] and a["sha256"]==b["sha256"],(a,b)
 g=b.get("git_blob") or b.get("computed_git_blob")
 if g: assert a["git_blob"]==g,(a,b)
B=j(P/"BaselineManifest.json"); M=j(P/"manifest.json"); I=j(P/"FirstIntent.json"); plan=j(P/"PatchPlan.json")
bs=(P/"BaselineRunner.py").read_text(); s=(P/"LocalG14AuditNineNative.py").read_text()
R=j(D/"RESULT.json"); O=j(P/"OriginalObservations.json"); sums=j(D/"SHA256SUMS.json")
cache=j(P/"INPUT_BLOB_CACHE_INDEX.json"); repairs=j(P/"blob-cache/903b28b177f857b137b311ac5dbfab8944142fb8.utf8")
results=[]
def ck(name, f):
 try:
  detail=f()
  results.append({"check":name,"pass":True,"detail":detail})
 except Exception as e:
  results.append({"check":name,"pass":False,"error":type(e).__name__+": "+str(e)})
def patch_replay():
 x=bs
 for p in plan["patches"]:
  assert x.count(p["old"])==1,p["label"]
  x=x.replace(p["old"],p["new"],1)
 assert x==s and len(plan["patches"])==39
 return {"patches":39,"byte_exact":True}
def syntax():
 t=ast.parse(s); assert isinstance(t,ast.Module)
 assert not any(isinstance(n,(ast.Import,ast.ImportFrom)) and ("urllib" in ast.unparse(n)) for n in t.body)
 return {"Python_AST":"PASS","controller_import":False}
def funcs(text):
 ls=text.splitlines(True)
 return {n.name:"".join(ls[n.lineno-1:n.end_lineno]) for n in ast.walk(ast.parse(text)) if isinstance(n,ast.FunctionDef)}
fb=funcs(bs); fs=funcs(s)
def helpers():
 names=["identity","file_identity","require_identity","get_blob","artifact_file","unchanged","axiom_observations"]
 assert all(fb[n]==fs[n] for n in names)
 return names
def command_guard():
 p=next(x for x in plan["patches"] if x["label"]=="ordered gate guard")
 assert fb["command"].replace(p["old"].lstrip(),p["new"].lstrip(),1)==fs["command"]
 return {"only_delta":"exact ordered remaining-stage guard","limits_unchanged":True}
def normal_native():
 p=next(x for x in plan["patches"] if x["label"]=="reuse completed G14 gates")
 tail=p["new"].split("            else:\n",1)[1]
 inner=tail.rsplit("            unchanged()\n",1)[0]
 normalized="\n".join(line[4:] if line.startswith("    ") else line for line in inner.split("\n"))+"            unchanged()\n"
 expected=p["old"].replace('["lean", "-o"','[lean_executable, "-o"')
 assert normalized==expected,(normalized,expected)
 return {"normal_compile_and_official_replay":"literal except explicit pinned executable path"}
def common_native():
 old=bs[bs.index('            audit_log = command('):bs.index('            result["modules"].append(row)')]
 new=s[s.index('            audit_log = command('):s.index('            row["stage_provenance"] =')]
 assert new==old.replace('["lean", audit_path]','[lean_executable, audit_path]')
 return {"full_audit_identity_axioms_and_acceptance_fields":"unchanged"}
def provider_union():
 assert len(M["providers"])==64 and len(R["accepted_providers"])==60 and len(R["modules"])==4
 assert [x["module"] for x in M["providers"]]==[x["module"] for x in B["providers"]]+[x["module"] for x in R["modules"]]
 old={x["module"]:x for x in R["accepted_providers"]+R["modules"]}
 for p in M["providers"]:
  for kind in ["source","object","trace","audit"]:
   if kind in p: equalpin(old[p["module"]][kind],p[kind])
 return {"inherited":60,"newly_fully_accepted":4,"partial_is_provider":False}
def imports():
 orig={x["module"]:x for x in B["providers"]+B["targets"]}; avail={x["module"] for x in M["providers"]}
 for p in M["providers"]:
  assert p["imports"]==orig[p["module"]]["imports"]
  assert set(p["imports"])<=avail|{"Std"}
 for t in M["targets"]:
  assert t["imports"]==orig[t["module"]]["imports"] and set(t["imports"])<=avail
  assert t["audit_imports"]==[t["module"]] and t["axiom_endpoints"]==orig[t["module"]]["axiom_endpoints"]
  avail.add(t["module"])
 assert len(M["recursive_required_accepted_modules"])==50 and len(M["accepted_extra_custody_only"])==14
 return {"required":50,"custody":14,"same_imports":True}
raw_observed={}
def raw_providers():
 count=0
 for p in M["providers"]:
  row={}
  for kind in ["source","object","trace","audit"]:
   if kind not in p: continue
   pin=p[kind]; a=fi(D/pin["artifact_path"]); equalpin(a,pin); equalpin(a,sums[pin["artifact_path"]]); row[kind]=a; count+=1
  raw_observed[p["module"]]=row
 return {"providers":64,"members":count,"bytes":sum(v["bytes"] for r in raw_observed.values() for v in r.values()),"proof_operations":0}
def foundation():
 p=M["providers"][0]; h=hashlib.sha256(M["toolchain"].encode())
 for k in ["object","trace"]:
  with (D/p[k]["artifact_path"]).open("rb") as f:
   for data in iter(lambda:f.read(1024*1024),b""): h.update(data)
 assert h.hexdigest()==p["object_trace_key"]
 return {"object_trace_key":h.hexdigest()}
def original():
 equalpin(fi(D/"RESULT.json"),M["prior_run"]["exact_result_file"])
 equalpin(fi(P/"OriginalObservations.json"),M["prior_run"]["observations"])
 equalpin(fi(P/"OriginalJob.log"),M["prior_run"]["whole_job_log"])
 assert O["original_final_result"]==R and O["original_stage_receipts"]==j(D/"STAGES.json")
 assert len(j(D/"STAGES.json"))==18 and len(R["native_stages"])==15
 return {"original_stage_receipts":18,"original_native_stages":15}
def partial_stages():
 q=R["native_stages"]; assert all(x["returncode"]==0 and not x.get("failure") and not x.get("timeout") for x in q[:14])
 assert q[14]["returncode"]==1 and q[14]["stage"].endswith("-imported-audit")
 assert M["prior_run"]["unaccepted_partial_target"]["stages"]==q[12:]
 assert len(R["modules"])==4 and all(x[k]=="PASS" for x in R["modules"] for k in ["compile","official_replay","imported_full_audit"])
 return {"accepted_gates":12,"preserved_partial_success":2,"failed_audit":1}
def partial_object():
 p=M["prior_failure"]; equalpin(fi(D/p["partial_object"]["artifact_path"]),p["partial_object"])
 equalpin(fi(D/p["original_source"]["artifact_path"]),M["targets"][0]["source"])
 assert p["partial_object"]["git_blob"]=="690012b1502484c6ff2a20dd0342bd58c9242511"
 assert p["module"] not in {x["module"] for x in M["providers"]}
 return {"same_object":p["partial_object"],"recompiles":0,"replays":0}
def namespace():
 assert len(repairs["repairs"])==3
 for r in repairs["repairs"]:
  old=(D/("audits/"+r["module"].split(".")[-1]+"Audit.lean")).read_bytes()
  new=(P/"blob-cache"/(r["selected_audit"]["git_blob"]+".utf8")).read_bytes()
  anchor=repairs["insertion"]["anchor"].encode(); ins=repairs["insertion"]["text"].encode()
  equalpin(ident(old),r["original_audit"]);equalpin(ident(new),r["selected_audit"])
  assert old.count(anchor)==1 and new==old.replace(anchor,anchor+ins,1) and len(new)-len(old)==110
 return {"audits":3,"inserted_bytes_per_audit":110,"types_and_proofs_unchanged":True}
def unchanged_targets():
 assert len(M["targets"])==10
 for i,t in enumerate(M["targets"]):
  old=B["targets"][i+4]; assert t["module"]==old["module"]
  equalpin(t["source"],old["source"])
  if "original_audit" not in t: assert t["audit"]==old["audit"]
 return {"sources_unchanged":10,"other_audits_unchanged":7}
def exact_cache():
 required=[(M["prior_failure"]["repair_record"],"explicit-selected-repair")]+[(x["pin"],x["label"]) for x in M["setup_failure_403"]["files"]]
 for t in M["targets"]:
  leaf=t["module"].split(".")[-1];required += [(t["source"],leaf+"-source"),(t["audit"],leaf+"-audit")]
 by={}
 for p,label in required:
  row=by.setdefault(p["git_blob"],{k:p[k] for k in ["bytes","git_blob","sha256"]}|{"filename":p["git_blob"]+".utf8","labels":[]});row["labels"].append(label)
 assert cache=={"schema":"p196.pinned-utf8-blob-cache.v1","entries":sorted(by.values(),key=lambda x:x["git_blob"])}
 assert len(by)==24 and {p.name for p in (P/"blob-cache").iterdir()}=={x["filename"] for x in by.values()}
 for row in by.values(): equalpin(fi(P/"blob-cache"/row["filename"]),row)
 return {"cache_entries":24,"labels":"exact runner constructor"}
def gates():
 expected=[t["module"].split(".")[-1]+"-"+v for i,t in enumerate(M["targets"]) for v in (["imported-audit"] if i==0 else ["compile","official-replay","imported-audit"])]
 assert expected==M["remaining_native_stage_sequence"] and len(expected)==28
 assert sum(len(t["axiom_endpoints"]) for t in M["targets"])==14
 assert [t["native_mode"] for t in M["targets"]]==["AUDIT_ONLY_REUSE_PRIOR_COMPILE_REPLAY"]+["COMPILE_REPLAY_AUDIT"]*9
 return {"compile":9,"replay":9,"audit":10,"total":28,"endpoints":14}
def policies():
 assert M["limits"]==B["limits"] and M["allowed_axioms"]==B["allowed_axioms"]
 assert fs["axiom_observations"]==fb["axiom_observations"]
 return {"limits":M["limits"],"allowed_axioms":M["allowed_axioms"]}
def runtime():
 base=pathlib.Path(M["local_execution"]["lean_root"])
 equalpin(fi(base/"bin/lean"),M["runtime_pins"]["lean_executable"])
 equalpin(fi(base/"lib/lean/Std.olean"),M["runtime_pins"]["Std_object"])
 equalpin(fi(pathlib.Path(M["local_execution"]["checker_executable"])),M["checker"]["executable"])
 equalpin(fi(pathlib.Path("/workspace/scratch/0650993c5835/.p196-runtime/shared-runtime-authentication.json")),M["local_execution"]["runtime_authentication"])
 return {"Lean":"4.19.0","checker_bytes":M["checker"]["executable"]["bytes"],"invocations":0}
def archive():
 base=pathlib.Path("/workspace/scratch/0650993c5835/.p196-runtime")
 equalpin(fi(base/"main14-local-provider-materialization.json"),M["local_execution"]["materialization_receipt"])
 equalpin(fi(base/"p196_main14_local_compact.zip"),M["local_execution"]["compact_archive"])
 equalpin(fi(D/"SHA256SUMS.json"),M["local_execution"]["original_checksums"])
 assert j(base/"main14-local-provider-materialization.json")["all_member_bytes_verified"] is True
 return {"original_artifact":18135378743,"lossless_archive_bytes":70750832}
def custody():
 assert M["prior_run"]["previous_artifact_only_objects"]==R["artifact_only_pending_git_objects"]
 assert M["prior_run"]["previous_durable_manifest"]==R["durable_manifest"]
 for row in R["artifact_only_pending_git_objects"]:
  equalpin(fi(D/row["object"]["artifact_path"]),row["object"])
 assert len(R["artifact_only_pending_git_objects"])==8 and len(R["durable_objects"])==7
 return {"artifact_only":8,"Git_custody":7,"publication_changes":0}
def no_network():
 for bad in ["urllib","P196_BLOB_TOKEN","api_json(","toolchain\", \"install","GITHUB_TOKEN"]:
  assert bad not in s,bad
 assert 'activation.get("execution_kind") != "LOCAL"' in s
 return {"network_calls":0,"toolchain_installs":0,"workflow_calls":0}
def activation():
 for needle in ['activation["runner"]','activation["manifest"]','activation["target_modules"]','activation["claim_fence"]','out.mkdir(parents=True, exist_ok=False)']:
  assert needle in s,needle
 return {"explicit_Root_activation":True,"fresh_evidence_directory":True}
def immutable():
 for path,pin in [(P/"LocalG14AuditNineNative.py",I["runner"]),(P/"manifest.json",I["manifest"]),(P/"INPUT_BLOB_CACHE_INDEX.json",I["cache"]),(P/"PatchPlan.json",I["patch_plan"])]: equalpin(fi(path),pin)
 return {"selected_bytes":"exact"}
functions=[patch_replay,syntax,helpers,command_guard,normal_native,common_native,provider_union,imports,raw_providers,foundation,original,partial_stages,partial_object,namespace,unchanged_targets,exact_cache,gates,policies,runtime,archive,custody,no_network,activation,immutable]
assert len(functions)==len(I["checks"])==24
for name,f in zip(I["checks"],functions): ck(name,f)
report={"schema":"p196.local-g14-audit-nine-author-first-comparison.v1","intent":ident((P/"FirstIntent.json").read_bytes()),"runner":I["runner"],"manifest":I["manifest"],"checks":results,"passed":sum(x["pass"] for x in results),"total":len(results),"controller_executions":0,"Lean_invocations":0,"checker_invocations":0,"native_stages":0,"history":"Original first whole-controller comparison; all failures retained verbatim."}
(P/"FirstComparison.json").write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
print(json.dumps({"passed":report["passed"],"total":report["total"],"failed":[r for r in results if not r["pass"]],"report":str(P/"FirstComparison.json")}))

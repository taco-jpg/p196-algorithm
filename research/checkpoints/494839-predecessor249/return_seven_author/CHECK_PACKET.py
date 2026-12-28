from pathlib import Path
import json,hashlib,re
B=Path(__file__).resolve().parent
def pin(v):
 b=v if isinstance(v,bytes) else v.encode()
 return {"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest()}
def save(p,v):
 t=json.dumps(v,ensure_ascii=False,indent=2)+"\n";(B/p).parent.mkdir(parents=True,exist_ok=True);(B/p).write_text(t);return pin(t)
a=json.loads((B/"COMPLETE_API.json").read_text()); basis=json.loads((B/"history/NATIVE_BASIS.json").read_text())
ownmods=list(dict.fromkeys(r["module"] for r in a["own"])); sm={s["module"]:s for s in a["whole_sources"]}
graph={}
for k in ["late_projection","early_projection"]:
 for m,imp in basis[k]["complete_import_map"].items():
  if m in graph and graph[m]!=imp: raise RuntimeError("graph disagreement "+m)
  graph[m]=imp
for s in a["whole_sources"]:
 imp=re.findall(r"^import (\S+)$",s["source_text"],re.M)
 if s["module"] in graph and graph[s["module"]]!=imp: raise RuntimeError("header disagreement "+s["module"])
 graph[s["module"]]=imp
order=[];seen=set();active=set()
def visit(m):
 if m=="Std": return
 if m in active: raise RuntimeError("cycle "+m)
 if m in seen:return
 if m not in graph:raise RuntimeError("missing graph "+m)
 active.add(m)
 for d in graph[m]:visit(d)
 active.remove(m);seen.add(m);order.append(m)
for m in ownmods:visit(m)
rows={}
for k in ["late_projection","early_projection"]:
 for r in basis[k]["accepted_rows"]:rows[r["module"]]=r
for r in basis["late_accepted"]:rows[r["module"]]=r
for r in json.loads((B/"history/FIRST_NATIVE_OUTCOMES.json").read_text())["accepted"]:rows[r["module"]]=r
rr=basis["low_third_receipt"];rp=Path(rr["object"]);raw=rp.read_bytes()
assert len(raw)==rr["object_bytes"] and hashlib.sha256(raw).hexdigest()==rr["object_sha256"]
rows[rr["module"]]={"module":rr["module"],"source":{"git_blob":rr["source_git_blob"],"bytes":rr["source_bytes"],"sha256":rr["source_sha256"]},"object":pin(raw),"path":str(rp),"read_only":rp.stat().st_mode&0o222==0,"qualification":"ROOT_ORIGINAL_PASS_RAW_IDENTITY_VERIFIED_NO_REPLAY","original_receipt":rr}
external=["P196.W20ScalarT240.Terminal5TenPortAlgebra","P196.W20ScalarT240.Terminal5TenPort"]
pending={m for m in ownmods+external if m not in rows or rows[m].get("source",{}).get("git_blob")!=sm[m]["pin"]["git_blob"]};accepted=[rows[m] for m in order if m not in pending]
assert all(m in rows or m in pending for m in order)
checks=[]
def ck(n,v): checks.append({"name":n,"pass":bool(v)})
for s in a["whole_sources"]:
 ck(s["module"]+" full source pin",pin(s["source_text"])==s["pin"])
 ck(s["module"]+" disk source pin",pin((B/s["path"]).read_bytes())==s["pin"])
for r in a["own"]+a["called"]:
 s=next(s for s in a["whole_sources"] if s["pin"]==r["source"]);text=s["source_text"];sp=r["span"]
 ck(r["qualified_name"]+" char span",text[sp["char_start"]:sp["char_end"]]==r["full"])
 ck(r["qualified_name"]+" byte span",text.encode()[sp["byte_start"]:sp["byte_end"]].decode()==r["full"])
 ck(r["qualified_name"]+" complete type/body",r["type"]+r["separator"]+r["body"]==r["full"])
 for k in ["full","type","body"]:ck(r["qualified_name"]+" "+k+" pin",pin(r[k])==r[k+"_pin"])
for m in ownmods:
 s=sm[m];ck(m+" local source pin",pin(Path(s["local_source"]).read_bytes())==s["pin"])
 ck(m+" direct imports available",all(d=="Std" or d in order for d in graph[m]))
for r in accepted:
 ck(r["module"]+" retained object identity fields",r["object"]["bytes"]>0 and len(r["object"]["sha256"])==64)
ck("no held manager modules",all(not any(x in m for x in ["Terminal73TwoCell","Terminal73ThreeCell","WholeSuffix"]) for m in order))
ck("seven authored/shared source rows",len(set(ownmods+external))==7)
report={"schema":"p196-return-seven-local-comparison-v1","status":"PASS" if all(x["pass"] for x in checks) else "FAIL","checks":checks,"passed":sum(x["pass"] for x in checks),"failed":sum(not x["pass"] for x in checks)}
save("LOCAL_COMPARISON.json",report);assert report["failed"]==0
projection={"schema":"p196-return-seven-current-dependency-projection-v1","status":"SOURCE_INTERFACES_CLOSED_NATIVE_OUTCOMES_SEPARATE","scope":{"owned_authored_sources":len(ownmods),"pending_owned_sources":len(set(ownmods)&pending),"separate_frontier_suppliers":len(external),"accepted_originals":len(accepted),"modules":len(order),"owned_audits":len(a["prints"]),"pending_owned_audits":sum(p["module"] in pending for p in a["prints"])},"dependency_order":order,"complete_import_map":{m:graph[m] for m in order},"owned_sources":[{"module":m,"source":sm[m]["pin"],"local_source":sm[m]["local_source"],"status":"RUNTIME_OUTCOME_PENDING" if m in pending else "ACCEPTED_ORIGINAL_RESTORE_ONLY"} for m in ownmods],"frontier_suppliers":[{"module":m,"source":sm[m]["pin"],"status":"SEPARATE_RUNTIME_COHORT_PENDING"} for m in external],"accepted_rows":accepted,"per_subject_closure":{},"limits":{"wall_seconds":1200,"address_space_bytes":6442450944,"max_heartbeats":8000000},"accepted_source_compiles":0,"physical_query_calls":0,"original_endpoint_requests":0}
for m in ownmods:
 sub=set()
 def reach(x):
  if x=="Std" or x in sub:return
  sub.add(x)
  for d in graph[x]:reach(d)
 reach(m)
 projection["per_subject_closure"][m]={"modules":len(sub),"pending":sorted(sub&pending),"accepted_originals":len(sub-pending)}
save("NATIVE_PROJECTION.json",projection)
sourceidx={"schema":"p196-return-seven-source-index-v1","sources":[{"module":m,"source":sm[m]["pin"],"path":sm[m]["path"],"local_source":sm[m]["local_source"],"imports":[{"module":d,"source":sm[d]["pin"] if d in sm else None} for d in graph[m]],"status":"RUNTIME_OUTCOME_PENDING" if m in pending else "ACCEPTED_ORIGINAL_RESTORE_ONLY"} for m in ownmods],"separate_suppliers":projection["frontier_suppliers"],"whole_sources":[{"module":s["module"],"source":s["pin"],"path":s["path"]} for s in a["whole_sources"]]}
save("SOURCE_INDEX.json",sourceidx)
print(json.dumps({"checks":report["passed"],"failed":report["failed"],"scope":projection["scope"],"per_subject":projection["per_subject_closure"]}))

from pathlib import Path
import json,hashlib,re,shutil

BASE=Path("/workspace/library-files/p196-root98-six-fourteen-fifteen-boundary-source-5c8c105226cc")
P61415=Path("/workspace/library-files/p196-root98-six-fourteen-fifteen-source-5c8c105226cc")
P13911=Path("/workspace/library-files/p196-root97-thirteen-nine-eleven-source-5c8c105226cc")
def pin(path):
 b=path.read_bytes()
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),
         "git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def save(rel,obj):
 p=BASE/rel;p.parent.mkdir(parents=True,exist_ok=True)
 p.write_text(json.dumps(obj,indent=2,ensure_ascii=False)+"\n")
def copy(src,rel):
 p=BASE/rel;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(src.read_bytes())
 return {"path":rel,**pin(p)}
references=[]
for label,parent,stem,audit in [
 ("61415",P61415,"BSixFourteenFifteenReturn","BSixFourteenFifteenReturn.full2.audit.lean"),
 ("13911",P13911,"BThirteenNineElevenReturn","BThirteenNineElevenReturn.full1.audit.lean")]:
 for src,rel in [
  (parent/"source"/(stem+".lean"),"source.lean"),
  (parent/"audit"/audit,"audit.lean"),
  (parent/"dependency_plan.json","dependency_plan.json"),
  (parent/"path_map.json","path_map.json"),
  (parent/"publication_receipt.json","publication_receipt.json")]:
  references.append(copy(src,"reference/"+label+"/"+rel))
for label in ["61414","1518"]:
 for rel in ["source.lean","audit.lean","accepted.json","outcome.json","completion.json"]:
  references.append(copy(P61415/"reference"/label/rel,"reference/"+label+"/"+rel))

old0=json.loads((P61415/"dependency_plan.json").read_text())
old1=json.loads((P13911/"dependency_plan.json").read_text())
accepted=dict(old1["providers"])
shared=[]
for name,row in old0["providers"].items():
 if name in accepted:
  for part in ["source","object"]:
   assert accepted[name][part]["sha256"]==row[part]["sha256"],(name,part)
  shared.append(name)
 else: accepted[name]=row
foundation=Path("/workspace/library-files/p196-research-scratch-5c8c105226cc/root95-six-fourteen-fourteen-native-recovery-v1/stage/sources/P196/Foundations/LychrelDigitSums.lean")
assert pin(foundation)["sha256"]==accepted["P196.Foundations.LychrelDigitSums"]["source"]["sha256"]
references.append(copy(foundation,"reference/foundation/LychrelDigitSums.lean"))

def imports(p):return re.findall(r"^import\s+(\S+)",p.read_text(),re.M)
pending={}
for label,stem,audit in [
 ("61415","BSixFourteenFifteenReturn","BSixFourteenFifteenReturn.full2.audit.lean"),
 ("13911","BThirteenNineElevenReturn","BThirteenNineElevenReturn.full1.audit.lean")]:
 name="P196.Direct196Overflow."+stem
 pending[name]={"source":{"path":"reference/"+label+"/source.lean",**pin(BASE/"reference"/label/"source.lean")},
   "audit":{"path":"reference/"+label+"/audit.lean",**pin(BASE/"reference"/label/"audit.lean")},
   "imports":imports(BASE/"reference"/label/"source.lean"),
   "status":"SOURCE_ONLY_PARENT_NATIVE_PENDING_AT_FREEZE",
   "authority":"Original author map and source/audit retained; no accepted source/object tuple invented."}
targets=[]
for stem,count,defs in [("BSixFourteenFifteenBoundary",5,2),("BThirteenNineElevenBoundary",2,1)]:
 src=BASE/"source"/(stem+".lean");aud=BASE/"audit"/(stem+".full"+str(count)+".audit.lean")
 targets.append({"module":"P196.Direct196Overflow."+stem,
  "source":{"path":str(src.relative_to(BASE)),**pin(src)},
  "audit":{"path":str(aud.relative_to(BASE)),**pin(aud)},
  "imports":imports(src),"public_theorems":count,"predicates":defs,
  "status":"SOURCE_ONLY_NEW_TARGET"})
graph={k:v["imports"] for k,v in accepted.items()}
graph.update({k:v["imports"] for k,v in pending.items()})
graph.update({v["module"]:v["imports"] for v in targets})
def closure(root):
 seen=set();active=set();order=[];standard=set()
 def visit(n):
  if not n.startswith("P196."):
   assert n in ["Lean","Std"],n;standard.add(n);return
  if n in seen:return
  assert n not in active,n
  assert n in graph,n
  active.add(n)
  for dep in graph[n]:visit(dep)
  active.remove(n);seen.add(n);order.append(n)
 visit(root)
 return {"root":root,"p196_nodes":len(seen),"accepted_provider_count":len(seen&accepted.keys()),
   "pending_parent_count":len(seen&pending.keys()),"new_target_count":len(seen&{v["module"] for v in targets}),
   "standard_imports":sorted(standard),"topological_order":order}
contexts=[closure(v["module"]) for v in targets]
assert len(accepted)==125
assert contexts[0]["p196_nodes"]==101
assert contexts[1]["p196_nodes"]==129
assert set(contexts[1]["topological_order"])==set(graph)
plan={"schema":"p196-source-only-boundary-plan-v1","status":"SOURCE_ONLY_TWO_NEW_TARGETS_WITH_TWO_PENDING_PARENTS",
 "accepted_provider_count":len(accepted),"pending_parent_count":len(pending),"new_target_count":len(targets),
 "graph_count":len(graph),"accepted_providers":accepted,"pending_parents":pending,"targets":targets,
 "contexts":contexts,"graph":graph,
 "provider_merge":{"base13911_count":len(old1["providers"]),"base61415_count":len(old0["providers"]),
 "shared_count":len(shared),"shared_source_object_identities_exact":True,
 "shared_modules":shared,"original_records_retained":"The13911 rows remain literal; only the distinct accepted1518 row is appended."},
 "qualification":"Historical3gate and original4gate supplier authorities remain unchanged. Pending source parents are separate from accepted providers.",
 "actions":{"native":0,"checker":0,"transition_queries":0,"provider_object_reads":0,"provider_replays":0,"restorations":0}}
save("dependency_plan.json",plan)
save("reference_manifest.json",references)
save("native_order.json",{"status":"ROOT_ONLY_FUTURE_NATIVE_PENDING",
 "pending_parent_dependencies":["P196.Direct196Overflow.BSixFourteenFifteenReturn","P196.Direct196Overflow.BThirteenNineElevenReturn"],
 "new_target_order":[v["module"] for v in targets],"actions":0})
print(json.dumps({"accepted":len(accepted),"pending_parents":len(pending),"new_targets":2,
 "contexts":[{k:v for k,v in c.items() if k!="topological_order"} for c in contexts],
 "plan":pin(BASE/"dependency_plan.json"),"references":len(references)},ensure_ascii=False))

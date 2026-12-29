import json,hashlib,re
from pathlib import Path
BASE=Path("/workspace/scratch/p196-direct386-original8-L-native-v105")
ROOT=Path(__file__).parent
def pin(p):
 p=Path(p);n=p.stat().st_size;h=hashlib.sha256();g=hashlib.sha1(("blob "+str(n)+"\0").encode())
 with p.open("rb") as f:
  while b:=f.read(1048576):h.update(b);g.update(b)
 return dict(path=str(p),bytes=n,sha256=h.hexdigest(),git_blob=g.hexdigest())
r7=json.loads((ROOT/"R7.exact.json").read_text())
assert pin(ROOT/"R7.exact.json")["git_blob"]=="4bd0168fc2b5a64890e1b4d28459cfd5576d4867"
nodes={x["module"]:x for x in r7["unaccepted_source_nodes_in_dependency_order"]}
cuts={x["module"]:x["authority"] for x in r7["accepted_cut_boundaries"]}
repair=json.loads((BASE/"repairs/first-j-fast-membership-original8/RESULT.json").read_text())
reused=[]
for row in repair["sources"]:
 m=row["module"];assert nodes[m]["source"]["git_blob"]==row["selected_source"]["git_blob"]
 reused.append({"module":m,"selected_source":row["selected_source"]["git_blob"],"status":"ALREADY_SELECTED_IN_R7_NO_NEW_SOURCE_CREDIT"})
f=BASE/"modules/ElevenFifthSamePredecessors/attempt-0003/audit-repair-0001/RESULT.json"
d=json.loads(f.read_text());assert d["status"]=="THREEPASS_SAME_OBJECT_AUDIT_ONLY_CONTINUATION"
cuts["P196.Direct196Nongrowth.ElevenFifthSamePredecessors"]={"source":d["source_after"],"object":d["objects_after"]["olean"],"authority_result":pin(f),"status":d["status"],"cumulative_active_seconds":d["cumulative_active_seconds"],"scoped_admission":"Pending separate Root365 decision"}
f=BASE/"modules/FifthBoundaryPredecessors/attempt-0001/RESULT.json"
d=json.loads(f.read_text());assert d["status"]=="THREEPASS_EXACT_SELECTED_TARGET"
cuts["P196.Direct196Nongrowth.FifthBoundaryPredecessors"]={"source":d["selected"]["source"],"object":d["outputs"]["olean"],"authority_result":pin(f),"status":d["status"],"active_seconds":d["active_seconds"],"scoped_admission":"Pending separate Root365 decision"}
f=BASE/"recovered/four-earlier-three-row-accepted/ADMISSION.exact.json";a=json.loads(f.read_text())
assert a["decision"]=="ADMITTED_EXACT_THREE_CONDITIONAL_PUBLICS_FULL0_4_4"
cuts["P196.Direct196Nongrowth.FourEarlierPredecessors"]={"source":a["source"],"object":a["products"][0]["identity"],"admission":pin(f),"recovery_binding":"0c144a77b11678ef87dfa784a08bf07c714c319d","new_native_calls":0}
p=ROOT/"NongrowingTwoFourNinePorts.exact.lean";assert pin(p)["git_blob"]=="c85ca941ddcce6f914ad8e6d08816e72722e210e"
nodes["P196.Direct196Nongrowth.NongrowingTwoFourNinePorts"]={"module":"P196.Direct196Nongrowth.NongrowingTwoFourNinePorts","source":pin(p),"imports":re.findall(r"^import\s+(P196\.[A-Za-z0-9_.]+)",p.read_text(),re.M),"status":"SOURCE_ONLY_IMPORTS_HELD_DOUBLE"}
seen=set();missing=set();ordered=[];used=[]
def visit(m):
 if m in seen:return
 seen.add(m)
 if m in cuts:used.append({"module":m,"authority":cuts[m]});return
 if m not in nodes:missing.add(m);return
 for dep in nodes[m]["imports"]:
  if dep.startswith("P196."):visit(dep)
 ordered.append(nodes[m])
target="P196.Direct196Nongrowth.K3NotNineFifteenSixteenFirstJNongrowingL";visit(target)
front=[n for n in ordered if all(x in cuts for x in n["imports"] if x.startswith("P196."))]
out={"schema":"p196.original8-L-current-partial-closure.v1","status":"PENDING_ORIGINAL8_NATIVE","root":target,"parent_r7":pin(ROOT/"R7.exact.json"),"selected_source_recovery":reused,"unaccepted_source_nodes_in_dependency_order":ordered,"verified_cut_boundaries":used,"missing_exact_source_names":sorted(missing),"counts":{"known_unaccepted":len(ordered),"verified_cut_boundaries":len(used),"missing_exact_source_names":len(missing)},"immediate_frontier":front,"holds":["Matched full9 historical native50 disposition","Double original460/511 task/fence/ACT unknown"],"graph_failure_qualification":"948cbf7aee902476798a9342d8282cbe6b6f3cbb","prefix_portable_custody":"4e41efbe4e67fcabd934b140131c971a9499432b","graph_update_native_calls":0,"global_absence_claim":False,"P196":"UNDECIDED"}
p=ROOT/"CLOSURE_R8.json";p.write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps({"result":pin(p),"counts":out["counts"],"missing":out["missing_exact_source_names"],"frontier":[{"module":x["module"],"source":x["source"]["git_blob"],"imports":x["imports"],"status":x["status"]} for x in front]}))

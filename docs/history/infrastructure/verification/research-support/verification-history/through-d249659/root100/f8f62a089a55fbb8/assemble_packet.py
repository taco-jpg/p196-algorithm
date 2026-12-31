#!/usr/bin/env python3
"""Source metadata assembly only; no Lean/checker/object/replay action."""
import pathlib,json,hashlib,re
BASE=pathlib.Path("/workspace/library-files/p196-root98-six-fourteen-fifteen-source-5c8c105226cc")
ROOTS={
 "61414":pathlib.Path("/workspace/library-files/p196-research-scratch-5c8c105226cc/root95-six-fourteen-fourteen-native-recovery-v1"),
 "1518":pathlib.Path("/workspace/library-files/p196-research-scratch-5c8c105226cc/root95-fifteen-eight-family-native-recovery-v1")}
NAMES={"61414":"BSixFourteenFourteenReturn","1518":"BFifteenEightFamilyReturn"}
TARGET="P196.Direct196Overflow.BSixFourteenFifteenReturn"
def pin(b):
 if isinstance(b,str):b=b.encode()
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def write(rel,body):
 if not isinstance(body,str):body=json.dumps(body,ensure_ascii=False,indent=2)+"\n"
 p=BASE/rel;p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists() and p.read_text()!=body:raise RuntimeError("Changed existing "+rel)
 p.write_text(body);return {"path":rel,**pin(body)}
def ref(rel,path):
 b=path.read_bytes();p=BASE/rel;p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists() and p.read_bytes()!=b:raise RuntimeError("Changed reference "+rel)
 p.write_bytes(b);return {"path":str(path),**pin(b)}
def header(body,name):
 m=re.search(r"(?m)^(?:private\s+)?(?:theorem|def)\s+"+re.escape(name)+r"\b",body)
 if not m:raise RuntimeError("Missing "+name)
 return body[m.start():body.index(":=",m.start())].strip()
source=(BASE/"source/BSixFourteenFifteenReturn.lean").read_text()
audit=(BASE/"audit/BSixFourteenFifteenReturn.full2.audit.lean").read_text()
assert pin(source)["git_blob"]=="87adec89381bc13888e81407c2734066297689f1"
assert pin(audit)["git_blob"]=="75b17518ade17e4ce22b83523ed89c5f1a67a32d"
plans={};regs={};outcomes={};refs={};sources={}
for key,root in ROOTS.items():
 name=NAMES[key];module="P196.Direct196Overflow."+name;refs[key]={}
 paths={"providers":"input/providers.json","accepted":"stage/accepted.json","completion":"stage/completion.json",
  "outcome":"stage/attempts/"+name+"/attempt01/outcome.json"}
 for label,rel in paths.items():refs[key][label]=ref("reference/"+key+"/"+label+".json",root/rel)
 plans[key]=json.loads((root/paths["providers"]).read_text());regs[key]=json.loads((root/paths["accepted"]).read_text())
 outcomes[key]=json.loads((root/paths["outcome"]).read_text());record=regs[key][module]
 for label in ["source","audit"]:
  refs[key][label]=ref("reference/"+key+"/"+label+".lean",pathlib.Path(record[label]["path"]))
  assert all(refs[key][label][k]==record[label][k] for k in ["bytes","sha256","git_blob"])
 sources[key]=(BASE/("reference/"+key+"/source.lean")).read_text()
 assert outcomes[key]["status"]=="SCOPED_RESEARCH_ACCEPTANCE"
 assert len(outcomes[key]["actions"])==4 and all(x["status"]=="passed" and x["exit_code"]==0 for x in outcomes[key]["actions"])
 assert outcomes[key]["object"]["sha256"]==record["object"]["sha256"]
assert plans["61414"]["providers"]==plans["1518"]["providers"]
providers=json.loads(json.dumps(plans["61414"]["providers"]));assert len(providers)==97
for key,name in NAMES.items():
 module="P196.Direct196Overflow."+name;record=regs[key][module]
 providers[module]={"source":record["source"],"audit":record["audit"],"object":record["object"],
 "imports":re.findall(r"(?m)^import\s+(.+)$",sources[key]),"origin":"EXISTING_ROOT95_SCOPED_ACCEPTANCE",
 "original_accepted_record":record,"evidence":{"registry":refs[key]["accepted"],"outcome":refs[key]["outcome"],
 "completion":refs[key]["completion"],"original_actions":[{k:a[k] for k in ["name","exit_code","status","log_sha256"]} for a in outcomes[key]["actions"]],
 "qualification":"Original completed four gates, read as existing metadata only. No new object read, native proof action or replay."}}
imports=re.findall(r"(?m)^import\s+(.+)$",source);graph={m:r["imports"] for m,r in providers.items()};graph[TARGET]=imports
visiting=set();seen=set();order=[];external=set()
def visit(m):
 if not m.startswith("P196."):assert m in ["Lean","Std"];external.add(m);return
 if m in seen:return
 assert m in graph and m not in visiting
 visiting.add(m)
 for d in graph[m]:visit(d)
 visiting.remove(m);seen.add(m);order.append(m)
visit(TARGET)
assert len(providers)==99 and len(order)==100 and set(providers)|{TARGET}==seen
plan={"schema":"p196-six-fourteen-fifteen-source-plan-v1","status":"SOURCE_ONLY_NEW_TARGET",
 "target":{"module":TARGET,"source":{"path":"source/BSixFourteenFifteenReturn.lean",**pin(source)},
 "audit":{"path":"audit/BSixFourteenFifteenReturn.full2.audit.lean",**pin(audit)},"imports":imports,
 "full_theorem_assertions":2,"definition_signatures":2,"definition_body_assertions":2,"axiom_endpoint_count":4},
 "provider_count":99,"graph_count":100,"providers":providers,"graph":graph,"topological_order":order,
 "standard_imports":sorted(external),"roots":[x for x in imports if x.startswith("P196.")],
 "runtime":plans["61414"]["runtime"],"allowed_axioms":plans["61414"]["allowed_axioms"],"limits":plans["61414"]["limits"],
 "exact_parent_references":refs,"merge":{"identical_overlap":97,"historical_rows_changed":0,
 "added_existing_accepted_modules":["P196.Direct196Overflow."+x for x in NAMES.values()]},
 "qualification":"All97 base records are identical in both actual parent closures and remain literal. Two existing accepted parents are appended with original metadata; original three-gate provider qualifications are not upgraded. No13911 or new pending provider is imported.",
 "new_native_actions":0,"provider_replays":0,"provider_object_reads":0,"provider_restorations":0,"transition_queries":0}
write("dependency_plan.json",plan)
write("native_order.json",{"status":"SOURCE_ONLY_PROPOSED_SINGLETON","order":[TARGET],"root_only_native":True,
 "full_theorem_assertions":2,"definition_signatures":2,"definition_body_assertions":2,"axiom_endpoint_count":4})
spec=[
 ("accepted61415InverseAt","61414","nongrowing_inverse_at"),
 ("accepted61415NextCut","61414","nongrowing_next_cut"),
 ("accepted61415GrowingCut","61414","growing_next_cut"),
 ("accepted61415GrowingEmission","61414","growing_emission"),
 ("accepted61415FourthPorts","61414","fourth_ports"),
 ("accepted61415SevenFourteenLower","1518","seven_fourteen_growing_lower"),
 ("accepted61415SevenFourteenPair","1518","nongrowing_seven_fourteen_pair")]
private=[{"alias":alias,"module":"P196.Direct196Overflow."+NAMES[k],"namespace":"Direct196Overflow."+NAMES[k],
 "private_name":name,"exact_header":header(sources[k],name),"source":refs[k]["source"],"accepted_registry":refs[k]["accepted"],
 "use":"Direct official Lean.mkPrivateNameCore; no copied helper body and no new helper credit."} for alias,k,name in spec]
public=[]
for k,names in {"61414":["previous_three_seven_seven"],"1518":["previous_seven_fourteen_seven","actual_seven_eighteen_impossible"]}.items():
 for name in names:public.append({"module":"P196.Direct196Overflow."+NAMES[k],"namespace":"Direct196Overflow."+NAMES[k],
 "name":name,"exact_header":header(sources[k],name),"source":refs[k]["source"]})
slices={
 "P196.Actual196FourteenSourceNineReturnSlice01":["prefix_two","prefix_three","prefix_four","image_three","image_four","short_forward_nongrowing","growing_four_frame","nongrowing_prefix","forward_head_gt_ten_nongrowing"],
 "P196.Actual196FourteenSourceNineReturnSlice02":["actual_width_five_three","actual_three_large_impossible"],
 "P196.Actual196FourteenSourceNineReturnSlice03":["growing_actual_interior_balance"]}
for m,names in slices.items():
 p=ROOTS["61414"]/"stage/sources"/(m.replace(".","/")+".lean")
 pinrow=ref("reference/api/"+m.split(".")[-1]+".lean",p)
 assert pinrow["sha256"]==providers[m]["source"]["sha256"]
 body=p.read_text()
 for name in names:public.append({"module":m,"namespace":"Actual196FourteenSourceNineReturnSlice","name":name,"exact_header":header(body,name),"source":pinrow})
write("api_provenance.json",{"schema":"p196-61415-direct-api-provenance-v1",
 "source_author":"issue_frontier","Root_contribution":"Assigned13911-to61415 scope,377/7147 reuse direction; corrected growing family agreed before this source.",
 "private_aliases":private,"public_apis":public,"generic_helper_proof_copies":0,
 "old_15815_family_not_used":True,"old7147_whole_predicate_preserved":True,"old377_whole_predicate_preserved":True,
 "independent_peer":"PENDING","native":"NOT_INVOKED"})
print(json.dumps({"plan":pin((BASE/"dependency_plan.json").read_bytes()),"provider_count":99,"graph_count":100,
 "private_aliases":len(private),"public_apis":len(public)}))


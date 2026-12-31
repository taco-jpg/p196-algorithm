#!/usr/bin/env python3
"""Assemble source-only13911 metadata from saved source and accepted parent records.
No Lean/checker/native command, object access, proof replay or transition query.
"""
import pathlib,json,hashlib,re
BASE=pathlib.Path("/workspace/library-files/p196-root97-thirteen-nine-eleven-source-5c8c105226cc")
ROOTS={
 "1399":pathlib.Path("/workspace/library-files/p196-research-scratch-5c8c105226cc/root95-thirteen-nine-nine-native-recovery-v1"),
 "61414":pathlib.Path("/workspace/library-files/p196-research-scratch-5c8c105226cc/root95-six-fourteen-fourteen-native-recovery-v1")}
NAMES={"1399":"BThirteenNineNineReturn","61414":"BSixFourteenFourteenReturn"}
TARGET="P196.Direct196Overflow.BThirteenNineElevenReturn"
def pin(b):
 if isinstance(b,str): b=b.encode()
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def write(rel,body):
 if not isinstance(body,str): body=json.dumps(body,ensure_ascii=False,indent=2)+"\n"
 p=BASE/rel;p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists() and p.read_text()!=body: raise RuntimeError("Refuse changed existing artifact "+str(p))
 p.write_text(body);return {"path":rel,**pin(body)}
def ref(rel,path):
 b=path.read_bytes();p=BASE/rel;p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists() and p.read_bytes()!=b:raise RuntimeError("Reference collision "+str(p))
 p.write_bytes(b);return {"path":str(path),**pin(b)}
def header(body,name):
 m=re.search(r"(?m)^(?:private\s+)?(?:theorem|def)\s+"+re.escape(name)+r"\b",body)
 if not m: raise RuntimeError("Missing declaration "+name)
 return body[m.start():body.index(":=",m.start())].strip()
source=(BASE/"source/BThirteenNineElevenReturn.lean").read_text()
audit=(BASE/"audit/BThirteenNineElevenReturn.full1.audit.lean").read_text()
assert pin(source)["sha256"]=="7352f991b8c7f58778cb566b47aec70067465bf001a1a00c5bb77852d251ec22"
assert pin(audit)["sha256"]=="a4a877a23b1b97ce1ce08f0a7224d84a2d774af76133493dbeb329e21ba692e5"
plans={};regs={};outcomes={};refs={};sources={}
for key,root in ROOTS.items():
 name=NAMES[key];module="P196.Direct196Overflow."+name
 paths={"providers":"input/providers.json","accepted":"stage/accepted.json","completion":"stage/completion.json",
        "outcome":"stage/attempts/"+name+"/attempt01/outcome.json"}
 refs[key]={}
 for label,rel in paths.items():
  refs[key][label]=ref("reference/"+key+"/"+label+".json",root/rel)
 plans[key]=json.loads((root/paths["providers"]).read_text())
 regs[key]=json.loads((root/paths["accepted"]).read_text())
 outcomes[key]=json.loads((root/paths["outcome"]).read_text())
 record=regs[key][module]
 for label in ["source","audit"]:
  p=pathlib.Path(record[label]["path"]);refs[key][label]=ref("reference/"+key+"/"+label+".lean",p)
  assert all(refs[key][label][k]==record[label][k] for k in ["bytes","sha256","git_blob"])
 sources[key]=(BASE/("reference/"+key+"/source.lean")).read_text()
 assert outcomes[key]["status"]=="SCOPED_RESEARCH_ACCEPTANCE"
 assert len(outcomes[key]["actions"])==4
 assert all(a["exit_code"]==0 and a["status"]=="passed" for a in outcomes[key]["actions"])
 assert outcomes[key]["object"]["sha256"]==record["object"]["sha256"]
providers=json.loads(json.dumps(plans["1399"]["providers"]))
assert len(providers)==122 and len(plans["61414"]["providers"])==97
for m,row in plans["61414"]["providers"].items(): assert providers[m]==row
for key,name in NAMES.items():
 module="P196.Direct196Overflow."+name;record=regs[key][module]
 imports=re.findall(r"(?m)^import\s+(.+)$",sources[key])
 providers[module]={"source":record["source"],"object":record["object"],"audit":record["audit"],"imports":imports,
  "origin":"EXISTING_ROOT95_SCOPED_ACCEPTANCE","original_accepted_record":record,
  "evidence":{"registry":refs[key]["accepted"],"outcome":refs[key]["outcome"],"completion":refs[key]["completion"],
    "original_actions":[{k:a[k] for k in ["name","status","exit_code","log_sha256"]} for a in outcomes[key]["actions"]],
    "qualification":"Existing original four-gate receipt only. No new provider proof action, replay, object read or acceptance upgrade."}}
imports=re.findall(r"(?m)^import\s+(.+)$",source)
graph={m:r["imports"] for m,r in providers.items()};graph[TARGET]=imports
visiting=set();seen=set();order=[];external=set()
def visit(m):
 if not m.startswith("P196."):
  assert m in ["Lean","Std"];external.add(m);return
 assert m in graph
 if m in seen:return
 assert m not in visiting
 visiting.add(m)
 for d in graph[m]:visit(d)
 visiting.remove(m);seen.add(m);order.append(m)
visit(TARGET)
assert len(providers)==124 and len(order)==125 and set(providers)|{TARGET}==seen
plan={"schema":"p196-thirteen-nine-eleven-source-dependency-plan-v1","status":"SOURCE_ONLY_TARGET_NATIVE_PENDING",
 "target":{"module":TARGET,"source":{"path":"source/BThirteenNineElevenReturn.lean",**pin(source)},
 "audit":{"path":"audit/BThirteenNineElevenReturn.full1.audit.lean",**pin(audit)},"imports":imports,
 "full_theorem_assertions":1,"definition_signatures":1,"definition_body_assertions":1,"axiom_endpoint_count":2},
 "roots":[x for x in imports if x.startswith("P196.")],"standard_imports":sorted(external),
 "provider_count":len(providers),"graph_count":len(order),"topological_order":order,"providers":providers,"graph":graph,
 "runtime":plans["1399"]["runtime"],"allowed_axioms":plans["1399"]["allowed_axioms"],"limits":plans["1399"]["limits"],
 "exact_parent_references":refs,
 "merge":{"base_provider_count":122,"second_parent_provider_count":97,"literal_overlap_count":97,
 "added_existing_accepted_modules":["P196.Direct196Overflow."+x for x in NAMES.values()],
 "historical_rows_modified":0,"unreachable_nodes":[]},
 "qualification":"All122 base provider records are literal. The entire97-provider second closure is an identical-record subset. Two actual accepted parents are appended with original registry/outcome/completion. Historical three-gate qualifications remain unchanged. Object pins are metadata, not newly read objects. This target is SOURCE_ONLY.",
 "new_native_actions":0,"provider_replays":0,"provider_object_reads":0,"provider_restorations":0,"transition_queries":0}
write("dependency_plan.json",plan)
write("native_order.json",{"status":"SOURCE_ONLY_PROPOSED_SINGLETON","order":[TARGET],"root_only_native":True,
 "full_theorem_assertions":1,"definition_signatures":1,"definition_body_assertions":1,"axiom_endpoint_count":2})
spec=[
 ("accepted13911NgCellLemma","1399","ng_cell"),
 ("accepted13911NineFork","1399","ng_0_1_9"),
 ("accepted13911InverseAt","1399","nongrowing_inverse_at"),
 ("accepted13911NextCut","1399","nongrowing_next_cut"),
 ("accepted13911FourthPorts","61414","fourth_ports")]
private=[]
for alias,key,name in spec:
 private.append({"alias":alias,"module":"P196.Direct196Overflow."+NAMES[key],
 "namespace":"Direct196Overflow."+NAMES[key],"private_name":name,"exact_header":header(sources[key],name),
 "source":refs[key]["source"],"accepted_registry":refs[key]["accepted"],"outcome":refs[key]["outcome"],
 "use":"Direct Lean.mkPrivateNameCore reference; zero helper-proof-body copy and zero new helper credit."})
publicspec={
 "P196.Actual196FourteenSourceNineReturnSlice01":["prefix_two","prefix_three","prefix_four","image_three"],
 "P196.Actual196FourteenSourceNineReturnSlice02":["actual_width_five_three"],
 "P196.Actual196FourteenSourceEighteenZeroReturnStructure":["forward_head_gt_ten_nongrowing","actual_nongrowing_four_relation"],
 "P196.Direct196Overflow.BSixNineThirdBound":["actual_six_nine_third_le_thirteen"]}
public=[]
for m,names in publicspec.items():
 path=ROOTS["1399"]/"stage/sources"/(m.replace(".","/")+".lean")
 p=ref("reference/api/"+m.split(".")[-1]+".lean",path);assert p["sha256"]==providers[m]["source"]["sha256"]
 body=path.read_text()
 namespace="Actual196FourteenSourceNineReturnSlice" if "NineReturnSlice" in m else "Actual196FourteenSourceEighteenZeroReturn" if m.endswith("ZeroReturnStructure") else "Direct196Overflow.BSixNineThirdBound"
 for name in names:public.append({"module":m,"namespace":namespace,"name":name,"source":p,"exact_header":header(body,name)})
write("api_provenance.json",{"schema":"p196-13911-direct-api-provenance-v1",
 "source_author":"/root/issue_frontier","mathematical_outline_and_width_corner_contribution":"/root",
 "reservation":{"issue":505,"comment":8185205908,"prior_source":"Root write aborted before dispatch; no earlier13911 candidate supplied"},
 "private_aliases":private,"public_apis":public,"generic_helper_proof_copies":0,
 "independent_peer":"PENDING_ROOT_ASSIGNMENT","native":"NOT_INVOKED",
 "runtime_reset":"Primary source/audit were already locally saved and Git-created/whole-readback verified before a V8 reset. Metadata in this packet is newly assembled from the preserved exact parent files; no lost draft-metadata identity is claimed."})
thm=header(source,"previous_thirteen_nine_eleven")
predStart=source.index("def ThirteenNineElevenEarlierAt")
predEnd=source.index("\n/-- A width-four",predStart)
pred=source[predStart:predEnd].strip()
write("public_types.txt",thm+"\n\n"+pred+"\n")
boundaries=[source.index("open Lean in"),source.index("/-- Complete physical inverse"),predStart,source.index("/-- A width-four"),source.index("\n#print axioms Direct196Overflow.BThirteenNineElevenReturn.previous")]
labels=["header","aliases","raw","predicate","theorem"]
starts=[0]+boundaries[:-1]
parts=[]
for label,start,end in zip(labels,starts,boundaries):
 text=source[start:end];parts.append(text);write("fragments/"+label+".txt",text)
footer=source[boundaries[-1]:];parts.append(footer);write("fragments/footer.txt",footer)
assert "".join(parts)==source
print(json.dumps({"source":pin(source),"audit":pin(audit),"plan":pin((BASE/"dependency_plan.json").read_bytes()),
 "provider_count":124,"graph_count":125,"literal_overlap":97,"private_aliases":len(private),"public_apis":len(public)}))


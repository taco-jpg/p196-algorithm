#!/usr/bin/env python3
"""Independent metadata-only review; no controller, fixture, Lean, payload or archive invocation."""
import ast,copy,hashlib,json,re
from pathlib import Path
P=Path("/workspace/scratch/494839441414/semantic_terminal65_restoration")
R=Path(__file__).resolve().parent
def pin(raw):
 if isinstance(raw,str): raw=raw.encode()
 return {"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest()}
def load(path): return json.loads(path.read_bytes())
def encode(value): return (json.dumps(value,indent=2,ensure_ascii=False)+"\n").encode()
checks=[]
def check(name,condition,evidence=None):
 checks.append({"name":name,"pass":bool(condition),"evidence":evidence})
 if not condition: raise AssertionError(name)
manifest=load(P/"MANIFEST.json")
handoff=load(P/"HANDOFF.json")
index=load(P/"INDEX.json")
current=load(P/"RESTORATION.json")
baseline=load(P/"inputs/BASELINE_RESTORATION.json")
basis=load(P/"inputs/OFFICIAL_AUTHENTICATION_BASIS.json")
contract=load(P/"inputs/CONTROLLER_CONTRACT.json")
inverse=load(P/"WHOLE_INVERSE.json")
inventory=load(P/"SOURCE_INVENTORY.json")
axioms=load(P/"AXIOM_INVENTORY.json")
references=load(P/"inputs/REFERENCES.json")
finite=load(P/"inputs/FINITE_SOURCE_INDEX.json")
closed=load(P/"inputs/FINITE_REVIEW_INDEX.json")
for name,expected in (("RESTORATION.json",manifest["restoration"]),
 ("SOURCE_INVENTORY.json",manifest["source_inventory"]),("AXIOM_INVENTORY.json",manifest["axiom_inventory"]),
 ("WHOLE_INVERSE.json",manifest["whole_inverse"]),("AUTHOR_COMPARISON.json",manifest["comparison"]),
 ("AUTHOR_UTILITY_HISTORY.json",manifest["utility_history"]),
 ("inputs/BASELINE_RESTORATION.json",manifest["baseline_restoration"]),
 ("inputs/OFFICIAL_AUTHENTICATION_BASIS.json",manifest["official_authentication_basis"]),
 ("inputs/CONTROLLER_CONTRACT.json",references["contract"]),
 ("inputs/FINITE_SOURCE_INDEX.json",references["finite_source_index"]),
 ("inputs/FINITE_REVIEW_INDEX.json",references["finite_index"])):
 check("complete metadata identity "+name,pin((P/name).read_bytes())==expected,expected)
check("handoff manifest exact",handoff["manifest"]==pin((P/"MANIFEST.json").read_bytes()))
check("handoff index exact",handoff["index"]==pin((P/"INDEX.json").read_bytes()))
check("current and predecessor whole pins",inverse["before"]==pin((P/"inputs/BASELINE_RESTORATION.json").read_bytes()) and inverse["after"]==pin((P/"RESTORATION.json").read_bytes()))
def parent(obj,path):
 for key in path[:-1]: obj=obj[key]
 return obj,path[-1]
forward=copy.deepcopy(baseline)
seen=set()
for operation in inverse["operations"]:
 path=operation["path"]; key=tuple(path)
 check("unique exact inverse path "+"/".join(path),key not in seen);seen.add(key)
 obj,last=parent(forward,path)
 check("full before value "+"/".join(path),(last in obj)==operation["before_present"] and (not operation["before_present"] or obj[last]==operation["before"]))
 obj[last]=copy.deepcopy(operation["after"])
check("21 exact operations",len(inverse["operations"])==21)
check("whole forward structured exact",forward==current)
check("whole forward byte exact",encode(forward)==(P/"RESTORATION.json").read_bytes())
reverse=copy.deepcopy(current)
for operation in reversed(inverse["operations"]):
 obj,last=parent(reverse,operation["path"])
 check("full after value "+"/".join(operation["path"]),obj[last]==operation["after"])
 if operation["before_present"]: obj[last]=copy.deepcopy(operation["before"])
 else: del obj[last]
check("whole reverse structured exact",reverse==baseline)
check("whole reverse byte exact",encode(reverse)==(P/"inputs/BASELINE_RESTORATION.json").read_bytes())

for field in ("ready","repository","external","prior_official","limits","official_success_authentication_basis"):
 check("whole inherited field "+field,current[field]==baseline[field],pin(encode(current[field])))
check("full original official basis unchanged",current["official_success_authentication_basis"]==manifest["official_authentication_basis"])
check("original official history equals full basis",current["prior_official"]==basis["prior_official"])
check("empty selected original set",current["selected_official_modules"]==contract["selected_official_modules"]==[])
check("same foundation custody excluding projection",
 {k:v for k,v in current["foundation_bundle"].items() if k!="selected"}==
 {k:v for k,v in baseline["foundation_bundle"].items() if k!="selected"})
old_found={x["module"]:x for x in baseline["foundation_bundle"]["selected"]}
old_other={x["module"]:x for x in baseline["original_objects"]}
basis_found={x["module"]:x for x in basis["foundation_bundle"]["selected"]}
basis_other={x["module"]:x for x in basis["original_objects"]}
originals=current["foundation_bundle"]["selected"]+current["original_objects"]
check("exact50 plus5 originals",len(current["foundation_bundle"]["selected"])==50 and len(current["original_objects"])==5)
check("55 unique original modules",len({x["module"] for x in originals})==55)
full_original_comparison=[]
for kind,rows,prior,reference in (("foundation",current["foundation_bundle"]["selected"],old_found,basis_found),
                                ("other",current["original_objects"],old_other,basis_other)):
 for row in rows:
  name=row["module"]
  check("whole predecessor original "+name,row==prior[name])
  check("whole accepted basis original "+name,row==reference[name])
  check("original imports preserved "+name,current["imports"][name]==baseline["imports"][name]==basis["imports"][name])
  full_original_comparison.append({"module":name,"kind":kind,"whole_record":row,"imports":current["imports"][name],
                                  "baseline_whole_equal":True,"basis_whole_equal":True})
check("exact controller schema/status",current["schema"]==contract["restoration_schema"] and current["status"]==contract["restoration_status"])
check("exact scope contract",current["scope"]==contract["scope"]==manifest["scope"])
check("exact35 fixture count",current["required_synthetic_cases"]==contract["required_synthetic_cases"]==35)
check("inert metadata",current["ready"] is False and manifest["ready"] is False and inventory["ready"] is False)
check("UNKNOWN complete historical record",current["prior_native103_unknown"]==contract["prior_native103_unknown"]==manifest["prior_native103_unknown"])
check("UNKNOWN not reclassified",current["prior_native103_unknown"]["original_outcome"]=="UNKNOWN" and current["prior_native103_unknown"]["original_outcome_reclassified"] is False)
check("history predecessor intact",current["history"]["complete_previous_history"]==baseline["history"])
check("full baseline reference",current["history"]["complete_predecessor_restoration"]==pin((P/"inputs/BASELINE_RESTORATION.json").read_bytes()))
check("source packet independently closed",current["source_packet"]==manifest["source_packet"])
check("source reviews exact flat pins",current["source_reviews"]==manifest["full_source_reviews"] and all(set(x)=={"git_blob","bytes","sha256"} for x in current["source_reviews"]))

# Source identities/import headers/print names only; no mathematical re-review.
finite_by={x["module"]:x for x in finite["files"]}
contract_by={x["module"]:x for x in contract["ordered_subjects"]}
subjects=current["subjects"]
check("ordered65 exact subject scope",[s["module"] for s in subjects]==[s["module"] for s in contract["ordered_subjects"]])
check("finite63 exact source order",[s["module"] for s in subjects[1:-1]]==finite["build_order"])
subject_comparison=[]
for n,s in enumerate(subjects):
 name=s["module"]; expected=contract_by[name]
 check("complete source identity "+name,s["source"]==expected["source"])
 check("source prior status "+name,s["prior_status"]==expected["prior_status"])
 check("current verification remains uninvoked "+name,s["current_verification_status"]=="NOT_INVOKED")
 check("fixed source path "+name,s["stored_source"]=="source/"+name.replace(".","/")+".lean.txt")
 raw=(P/s["stored_source"]).read_bytes()
 check("whole current source bytes "+name,pin(raw)==s["source"])
 text=raw.decode()
 imports=re.findall(r"^import\s+(\S+)\s*$",text,re.M)
 check("full import header "+name,imports==s["imports"]==current["imports"][name]==expected["imports"])
 namespaces=[];short=[];qualified=[]
 for line in text.splitlines():
  z=re.fullmatch(r"\s*namespace\s+(\S+)\s*",line)
  if z: namespaces.append(z.group(1));continue
  z=re.fullmatch(r"\s*end(?:\s+\S+)?\s*",line)
  if z:
   check("source namespace stack "+name,bool(namespaces))
   namespaces.pop();continue
  z=re.fullmatch(r"\s*#print axioms\s+(\S+)\s*",line)
  if z:
   command=z.group(1);short.append("#print axioms "+command)
   qualified.append(command if command.startswith("W20ScalarT240.") else ".".join(namespaces+[command]))
 check("whole source print lines "+name,short==s["source_print_commands"])
 check("exact qualified commands "+name,qualified==s["axiom_commands"]==expected["axiom_commands"])
 check("planned print lines "+name,s["planned_fully_qualified_print_commands"]==["#print axioms "+x for x in qualified])
 if name in finite_by:
  row=finite_by[name]
  check("finite source pinned unchanged "+name,s["source"]=={k:row[k] for k in ("git_blob","bytes","sha256")})
  check("finite imported commands unchanged "+name,s["axiom_commands"]==row["print_commands"])
  check("finite prior source status "+name,row["status"]=="NOT_INVOKED")
 subject_comparison.append({"module":name,"source":s["source"],"imports":imports,"prior_status":s["prior_status"],
                            "current_status":s["current_verification_status"],"source_print_commands":short,"axiom_commands":qualified})
check("oneUNKNOWN64NOT_INVOKED",sum(s["prior_status"]=="UNKNOWN" for s in subjects)==1 and sum(s["prior_status"]=="NOT_INVOKED" for s in subjects)==64)
check("actual physical filename",
 subjects[-1]["module"]=="P196.W20ScalarT240.Terminal53PersistentThreeColumnLateActual" and
 all(x.startswith("W20ScalarT240.Terminal53PersistentThreeColumnLateCut.") for x in subjects[-1]["axiom_commands"]))
check("323 prints with319 finite",sum(len(s["axiom_commands"]) for s in subjects)==323 and sum(len(s["axiom_commands"]) for s in subjects[1:-1])==319)

graph=current["imports"]
visible={x["module"] for x in originals};all_nodes=visible|{s["module"] for s in subjects}
check("complete120 node graph",len(graph)==120 and set(graph)==all_nodes and len(all_nodes)==120)
visiting=set();visited=set()
def walk(name):
 if not name.startswith("P196."):
  check("declared external import",name in current["external"]);return
 check("declared graph node",name in graph)
 if name in visited:return
 check("acyclic graph",name not in visiting)
 visiting.add(name)
 for imp in graph[name]:walk(imp)
 visiting.remove(name);visited.add(name)
for s in subjects:
 for imp in s["imports"]:
  check("subject build order "+s["module"]+" -> "+imp,not imp.startswith("P196.") or imp in visible)
 visible.add(s["module"]);walk(s["module"])
check("transitive closure exact120",visited==all_nodes)
check("source inventory full subjects",inventory["subjects"]==subjects)
check("source inventory full imports",inventory["imports"]==graph)
check("source inventory exact original records",
 inventory["original_records"]==[{"module":r["module"],"original_record":r,"imports":graph[r["module"]]} for r in originals])
check("build order and stage needs",inventory["build_order"]==current["stage_needs"]["compile_order"]==[s["module"] for s in subjects])
check("stage source paths exact",current["stage_needs"]["current_sources"]==[s["stored_source"] for s in subjects])
check("stage shared import root",current["stage_needs"]["single_shared_import_root"]=={"originals":55,"new_destinations":65,"total":120})
check("full axiom inventory",axioms["total_commands"]==323 and axioms["finite_commands"]==319 and axioms["lateforward_commands"]==2 and axioms["actual_commands"]==2 and axioms["subjects"]==[
 {"module":s["module"],"source":s["source"],"axiom_commands":s["axiom_commands"],"source_print_commands":s["source_print_commands"]} for s in subjects])

# Metadata contract compatibility without calling controller functions.
tree=ast.parse((P/"inputs/CONTROLLER.py").read_text())
literals={}
for node in tree.body:
 if isinstance(node,ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0],ast.Name):
  try:literals[node.targets[0].id]=ast.literal_eval(node.value)
  except (ValueError,TypeError):pass
check("literal controller subject list",literals["SUBJECTS"]==tuple((s["module"],s["source"]["git_blob"]) for s in subjects))
check("literal controller empty selector",literals["SELECTED_OFFICIAL_MODULES"]==())
check("literal controller official basis",literals["OFFICIAL_AUTHENTICATION_BASIS"]==current["official_success_authentication_basis"])
check("literal controller unknown record",literals["PRIOR_NATIVE103_UNKNOWN"]==current["prior_native103_unknown"])
check("source_reviews controller JSON-pin shape",all(isinstance(x["bytes"],int) and re.fullmatch("[a-f0-9]{40}",x["git_blob"]) and re.fullmatch("[a-f0-9]{64}",x["sha256"]) for x in current["source_reviews"]))

readback=load(P/"inputs/CP162_READBACK.json")
state=load(P/"inputs/CP162_STATE.json")
check("base checkpoint identity",current["source_checkpoint"]==contract["source_checkpoint"]==readback["commit"]=="32248321132e9eb014b62dbf847c88d8c0674e94")
check("complete CP162 state hash",pin((P/"inputs/CP162_STATE.json").read_bytes())==readback["committed_state"])
check("base checkpoint state and parent",state["checkpoint_number"]==162 and state["parent_checkpoint"]==readback["state_reported_parent"])
check("base-only provenance exact",current["source_checkpoint_provenance"]["base_checkpoint_readback"]==readback and readback["new_source_claim"]=="SEPARATELY_PINNED_IMMUTABLE_SOURCE_PACKETS")
check("current new source packets separate",current["source_checkpoint_provenance"]["current_source_packets"]==current["source_packet"])
check("historical LateForward alias exact",current["source_checkpoint_provenance"]["lateforward_inherited_committed_provenance"]["baseline"]==manifest["baseline_restoration"])

indexed={r["path"]:r for r in index["files"]}
check("404 unique packet paths",len(indexed)==len(index["files"])==404)
check("303 closed prior paths",len(closed["files"])==303)
for row in closed["files"]:
 p="closed-source-packet/"+row["path"]
 check("coherent closed packet "+row["path"],indexed.get(p)==dict(row,path=p))
for p in ("INDEX.json","HANDOFF.json"):
 name="inputs/FINITE_REVIEW_INDEX.json" if p=="INDEX.json" else "inputs/FINITE_REVIEW_HANDOFF.json"
 row=indexed["closed-source-packet/"+p]
 check("closed peer original "+p,{k:row[k] for k in ("git_blob","bytes","sha256")}==pin((P/name).read_bytes()))
own=[]
for row in index["files"]:
 if row["path"].startswith("closed-source-packet/"):continue
 check("own full metadata/source path "+row["path"],pin((P/row["path"]).read_bytes())=={k:row[k] for k in ("git_blob","bytes","sha256")})
 own.append(row)
check("99 own current paths",len(own)==99)
check("source reviews preserved in handoff",handoff["closed_source_reviews"]==current["source_reviews"])
history=load(P/"AUTHOR_UTILITY_HISTORY.json")
check("two preparation failures preserved",len(history["exact_inverses"])==2 and len(history["attempts"])==3)
for field in ("compiler_invocations","subject_invocations","fixture_invocations","original_object_payload_reads","original_archive_opens","original_artifact_requests","transition_or_census_evaluations","ref_actions"):
 check("no execution or payload action "+field,current["execution"][field]==0)

result={"schema":"p196-native65-independent-restoration-metadata-comparison-v1",
 "status":"PASS_METADATA_ONLY_NO_EXECUTION",
 "restoration":pin((P/"RESTORATION.json").read_bytes()),
 "baseline":pin((P/"inputs/BASELINE_RESTORATION.json").read_bytes()),
 "basis":pin((P/"inputs/OFFICIAL_AUTHENTICATION_BASIS.json").read_bytes()),
 "controller":pin((P/"inputs/CONTROLLER.py").read_bytes()),
 "whole_inverse":pin((P/"WHOLE_INVERSE.json").read_bytes()),
 "source_inventory":pin((P/"SOURCE_INVENTORY.json").read_bytes()),
 "author_index":pin((P/"INDEX.json").read_bytes()),
 "check_count":len(checks),"checks":checks,"whole_original_comparison":full_original_comparison,
 "complete_subject_metadata":subject_comparison,"exact_graph":graph,
 "unchanged_fields":["prior_official","official_success_authentication_basis","limits","foundation custody except selected","all55 whole originals and import lists"],
 "historical_unknown":current["prior_native103_unknown"],
 "closed_source_paths_preserved":303,"source_math_review_repeated":False,
 "controller_or_fixture_invocations":0,"original_payload_actions":0,"native_invocations":0,"ref_actions":0}
raw=encode(result);(R/"COMPARISON.json").write_bytes(raw)
print(json.dumps({"status":result["status"],"checks":len(checks),"comparison":pin(raw)}))

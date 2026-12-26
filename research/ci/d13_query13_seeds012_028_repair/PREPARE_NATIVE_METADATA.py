from pathlib import Path
import ast,copy,hashlib,json,re
ROOT=Path("/tmp/d13-frontier-seed012-028-native")
CACHE=ROOT/"cache"
OUT=ROOT/"native"
OUT.mkdir(parents=True,exist_ok=True)
cfg=json.loads((ROOT/"CONFIG.json").read_text())
pkg=cfg["package"]
def raw(key): return (CACHE/key).read_text()
def obj(key): return json.loads(raw(key))
def ident(data,path=None):
    b=data.encode()
    d={"blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"sha256":hashlib.sha256(b).hexdigest(),"bytes":len(b)}
    if path is not None:d["path"]=path
    return d
def dump(v):return json.dumps(v,ensure_ascii=False,indent=2)+"\n"
checks=[]
def ck(name,yes,detail=None):
    if not yes: raise AssertionError(name)
    checks.append({"check":name,"pass":True,**({"detail":detail} if detail is not None else {})})
old=obj("BASE_CALLER");base=obj("BASE_CONTEXT");ctx=obj("CONTEXT552")
man=obj("MANIFEST");plan=obj("COPY_PLAN");group=obj("GROUP");adapt=obj("ADAPTED_GROUP")
full=obj("FULL");byte=obj("BYTE");handoff=obj("SEED11_HANDOFF");fh=obj("FORMATTER_HANDOFF")
ft=obj("BASE_FILE_TABLE.json");controller_delta=obj("CONTROLLER_DELTA")
rows=copy.deepcopy(ft["files"]);rowmap={r["path"]:r for r in rows}
public=copy.deepcopy(old["public_files"]);newpaths=[];pins={};material={}
def add(pin,role):
    path=pin["path"]
    ck("safe path "+path,not path.startswith("/") and "\\" not in path and ".." not in Path(path).parts)
    if path in rowmap:
        ck("existing Git identity "+path,rowmap[path]["blob"]==pin["blob"] and rowmap[path]["bytes"]==pin["bytes"])
        if rowmap[path].get("sha256") is not None:ck("existing SHA identity "+path,rowmap[path]["sha256"]==pin["sha256"])
    else:
        row={**pin,"mode":"100644","role":role};rowmap[path]=row;rows.append(row);newpaths.append(path)
    if pin.get("sha256") is not None:
        p={"sha256":pin["sha256"],"bytes":pin["bytes"]}
        if path in public:ck("unchanged public pin "+path,public[path]==p)
        public[path]=p
    return pin
def materialize(name,data,key,role="current_metadata",pin_public=True):
    path=pkg+"/"+name
    pin=ident(data,path)
    p=OUT/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(data)
    material[path]=str(p)
    pins[key]=pin
    if pin_public:add(pin,role)
    else:
        row={**pin,"mode":"100644","role":role};rowmap[path]=row;rows.append(row);newpaths.append(path)
    return pin
add(plan["base541_caller"],"unchanged_original_successful_caller")
for name,p in group["records"].items():add(p,"original_seed11_record_or_carrier_alias_only")
for name,p in group["evidence"].items():
    ck("original evidence record alias "+name,any(p==r for r in group["records"].values()))
for name,key,src in [
 ("CONTEXT552.json","context","CONTEXT552"),
 ("accepted/SEED11_ORIGINAL_COPY_GROUP.json","original_group","GROUP"),
 ("accepted/SEED11_COPY_GROUP.json","adapted_group","ADAPTED_GROUP"),
 ("GROUP_ADAPTER_DELTA.json","group_delta","GROUP_ADAPTER_DELTA"),
 ("COPY_PLAN.json","copy_plan","COPY_PLAN"),
 ("restore_accepted552.py","wrapper","WRAPPER"),
 ("WRAPPER_DELTA.json","wrapper_delta","WRAPPER_DELTA"),
 ("CONTROLLER_DELTA.json","controller_delta","CONTROLLER_DELTA"),
 ("gate.py","gate.py","CONTROL_gate.py"),
 ("make_report.py","make_report.py","CONTROL_make_report.py"),
 ("publish_lane.py","publish_lane.py","CONTROL_publish_lane.py")]:
    materialize(name,raw(src),key)
for name,src in [("INTAKE","FULL"),("BYTE_INTAKE","BYTE"),("INDEX","INTAKE_INDEX"),("HANDOFF","SEED11_HANDOFF")]:
    materialize("accepted/seed11/"+name+".json",raw(src),"seed11_"+name,"existing_accepted_metadata")
for module,p in handoff["accepted_entries"].items():
    add({**p,"path":pkg+"/accepted/seed11/entries/"+module.rsplit(".",1)[1]+".json"},"original_accepted_entry_alias")
provenance=[
 ("MANIFEST","MANIFEST"),("ROOT_FORMATTER_PEER","ROOT_SOURCE_PEER"),
 ("FORMATTER_HANDOFF","FORMATTER_HANDOFF"),("SELECTED_ORIGINAL_BLOCKS","SELECTED_ORIGINAL_BLOCKS"),
 ("ORIGINAL_INVENTORY","ORIGINAL_INVENTORY"),("ORIGINAL013_FULL","ORIGINAL013_FULL"),("ORIGINAL014_FULL","ORIGINAL014_FULL")]
for name,src in provenance:materialize("source_provenance/"+name+".json",raw(src),"provenance_"+name,"exact_existing_source_provenance")
pins["provenance_GENERATION_RESULT"]={**man["original_result"],"path":pkg+"/source_provenance/GENERATION_RESULT.json"}
add(pins["provenance_GENERATION_RESULT"],"sole_original_formatter_result_Git_alias")
targets={};files=copy.deepcopy(ctx["files"])
for s in man["sources"]:
    b=s["block"];m=s["module"];sourcepath="sources/"+m.replace(".","/")+".lean"
    src=raw("SOURCE_"+str(b));audit=raw("AUDIT_"+str(b))
    ck("returned source identity "+m,ident(src)==s["source"])
    ck("returned audit identity "+m,ident(audit)==s["audit"])
    ns=s["endpoints"][0].rsplit(".",1)[0]
    imports=re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$",src,re.M)
    ck("accepted direct import "+m,imports==["P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedStepComposition"])
    sp=materialize(sourcepath,src,"source_"+str(b),"exact_returned_new_source")
    ap=materialize("audits/Block"+str(b).zfill(3)+".txt",audit,"audit_"+str(b),"exact_returned_audit")
    targets[m]={"source":sourcepath,"object":"lib/"+m.replace(".","/")+".olean","source_blob":s["source"]["blob"],"source_sha256":s["source"]["sha256"],"source_bytes":s["source"]["bytes"],"imports":imports,"endpoints":s["endpoints"],"audit_namespace":ns,"public_source_path":sp["path"]}
    ck("fresh source path "+m,sourcepath not in files)
    files[sourcepath]={"sha256":s["source"]["sha256"],"bytes":s["source"]["bytes"]}
closure=obj("ACCEPTED_CLOSURE")
materialize("ACCEPTED_CLOSURE.json",raw("ACCEPTED_CLOSURE"),"closure","accepted_import_closure_metadata")
reached=set()
def visit(m):
    if m in reached:return
    ck("import available "+m,m in ctx["modules"])
    reached.add(m)
    for n in ctx["modules"][m]["imports"]:
        if n.startswith("P196."):visit(n)
for target in targets.values():
    for m in target["imports"]:
        if m.startswith("P196."):visit(m)
ck("accepted closure195",len(reached)==195)
ck("frozen accepted closure rows",[ctx["modules"][m] for m in sorted(reached)]==closure["modules"])
ck("context552/1284",len(ctx["modules"])==552 and len(ctx["files"])==1284)
ck("input1301",len(files)==1301)
ck("current17/17",len(targets)==17 and sum(len(r["endpoints"]) for r in targets.values())==17)
for m,r in base["modules"].items():ck("prior module unchanged "+m,ctx["modules"].get(m)==r)
for p,r in base["files"].items():ck("prior accepted file unchanged "+p,ctx["files"].get(p)==r)
ck("eleven original additions",set(ctx["modules"])-set(base["modules"])==set(plan["added_order"]) and len(plan["added_order"])==11)
ck("actual runtime unchanged",ctx["runtime"]==base["runtime"])
ck("original eleven actual accepted",full["accepted_target_order"]==plan["added_order"] and full["original_master_status"]=="passed" and full["endpoint_count"]==11)
ck("original sole byte custody",full["original_new_object_decodes"]==11 and full["original_new_object_bytes"]==6041888)
for m,e in full["accepted_entries"].items():
    for k in ["source","source_sha256","source_bytes","object","object_sha256","object_bytes","imports"]:
        ck("actual entry "+m+" "+k,ctx["modules"][m][k]==e[k])
ck("adapter evidence list only",{**group,"evidence":list(group["evidence"].values())}==adapt)
ck("original group193 records",len(group["records"])==193 and len(group["evidence"])==47 and len(group["modules"])==11)
for k in ["modules","records","pairs","target_order","original_target_order","original_output","original_master_status"]:
    ck("group original unchanged "+k,adapt[k]==group[k])
c=copy.deepcopy(old)
for k in ["target_order","copy_plan","source_split","current_source_factoring","source_repair_provenance","original_source_commit"]:
    c["historical_seed001_011_"+k]=copy.deepcopy(old[k])
c.update(schema="p196-query13-seeds012-028-native-plan.v1",status="PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT",
 branch=cfg["branch"],lane=cfg["lane"],parent_commit=cfg["parent"],
 original_source_commit="f3a3b11872c9ef44f9937049d5ea30db9d1a04fa",
 verified_dependency_count=552,modules=ctx["modules"],files=files,accepted_context=pins["context"],
 public_files=copy.deepcopy(public),targets=targets,target_order=list(targets),
 target_reachable_project_dependencies=sorted(reached),target_reachable_project_dependency_count=195,
 base541_context=copy.deepcopy(old["accepted_context"]),base541_original_caller=copy.deepcopy(plan["base541_caller"]),
 base541_restoration_helper=copy.deepcopy(old["restoration_helper"]),copy_plan=pins["copy_plan"],
 restoration_helper=pins["wrapper"],controller_sha256=pins["gate.py"]["sha256"],last_source_delta=pins["controller_delta"],
 accepted_closure=pins["closure"],
 scope="Compile only the seventeen exact returned repairs for original Blocks012-028, seeds192-463, and audit their seventeen certified endpoints. Copy all552 actual accepted pairs through the unchanged541 delegate and the eleven original accepted seed pairs. Accepted Blocks000-011, composition helper, canonical-zero supplier and all assemblers are excluded from new targets. Preserve the two selected original failed blocks and fifteen unstarted blocks, their complete original failed masters, and the156 still-pending Blocks029-184. No graph/search/formatter invocation, old proof repetition or resource increase.",
 source_split={"new_targets":17,"new_audits":17,"selected_blocks":[12,28],"original_seed_propositions":272,"returned_sources_only":True,"accepted_seed_blocks_excluded":[0,11],"assemblers_excluded":True},
 current_source_factoring={"status":"SOURCE_GENERATED_NATIVE_PENDING","accepted_modules":552,"new_targets":17,"new_audits":17,"returned_manifest":pins["provenance_MANIFEST"],"root_source_peer":pins["provenance_ROOT_FORMATTER_PEER"],"returned_output_review":man["output_review"],"controller_delta":pins["controller_delta"],"copy_group_adapter":pins["group_delta"]},
 source_repair_provenance={"returned_manifest":pins["provenance_MANIFEST"],"original_generation":pins["provenance_GENERATION_RESULT"],"formatter_preparation":pins["provenance_FORMATTER_HANDOFF"],"root_source_peer":pins["provenance_ROOT_FORMATTER_PEER"],"selected_original_blocks":pins["provenance_SELECTED_ORIGINAL_BLOCKS"],"original_inventory":pins["provenance_ORIGINAL_INVENTORY"],"original_failed_cohort013":pins["provenance_ORIGINAL013_FULL"],"original_failed_cohort014":pins["provenance_ORIGINAL014_FULL"],"source_output_review":man["output_review"],"formatter_body_entries":1,"native_acceptance":None,"actual_seed11_intake":pins["seed11_INTAKE"],"actual_seed11_byte_intake":pins["seed11_BYTE_INTAKE"],"selected_failed_original":[s["block"] for s in man["sources"] if s["original_status"]=="FAILED_ORIGINAL"],"selected_unstarted_original":[s["block"] for s in man["sources"] if s["original_status"]=="UNSTARTED_ORIGINAL"],"outside_selection_pending":man["remaining_unaccepted_outside_selection"]})
ck("same original base541 pin objects",c["base541_context"]==plan["base_context"] and c["base541_restoration_helper"]==plan["base541_helper"])
ck("literal caller status",c["status"]=="PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT")
for p,v in old["public_files"].items():ck("inherited public pin "+p,c["public_files"][p]==v)
for m in c["target_order"]:ck("fresh target "+m,m not in ctx["modules"])
caller=materialize("source_pins_"+cfg["lane"]+".json",dump(c),"caller","current_native_caller",False)
operations=[]
missing=object()
def diff(a,b,path=()):
    if a==b:return
    if isinstance(a,dict) and isinstance(b,dict):
        for k in a:
            if k not in b:operations.append({"op":"remove","path":list(path+(k,)),"before":a[k]})
            else:diff(a[k],b[k],path+(k,))
        for k in b:
            if k not in a:operations.append({"op":"add","path":list(path+(k,)),"after":b[k]})
    else:operations.append({"op":"replace","path":list(path),"before":a,"after":b})
diff(old,c)
def apply_ops(v,ops,reverse=False):
    v=copy.deepcopy(v)
    for op in reversed(ops) if reverse else ops:
        at=v
        for k in op["path"][:-1]:at=at[k]
        k=op["path"][-1];kind=op["op"]
        before=op.get("after" if reverse else "before",missing);after=op.get("before" if reverse else "after",missing)
        ck("caller delta precondition "+"/".join(op["path"]),at.get(k,missing)==before)
        if after is missing:del at[k]
        else:at[k]=copy.deepcopy(after)
    return v
ck("caller forward exact",apply_ops(old,operations)==c)
ck("caller inverse exact",apply_ops(c,operations,True)==old)
pin_delta={"schema":"p196-seeds012-028-caller-delta.v1","status":"PREPARED_NEVER_INVOKED","original":plan["base541_caller"],"current":caller,"operation_count":len(operations),"operations":operations,"forward_exact":True,"inverse_exact":True,"old_public_pins_preserved":len(old["public_files"]),"accepted_modules_preserved":552,"old_caller_objects_preserved":["accepted_context","restoration_helper"],"scope":"Only current caller identity/count/source/provenance bindings; no original context, proof or carrier bytes changed."}
materialize("PINS_DELTA.json",dump(pin_delta),"caller_delta","metadata_exact_inverse",False)
def text_inverse(original,current,edits,label):
    v=original
    for n,e in enumerate(edits):
        pos=e["at"];before=e["before"];after=e["after"]
        ck(label+" forward region "+str(n),v[pos:pos+len(before)]==before)
        v=v[:pos]+after+v[pos+len(before):]
    ck(label+" forward bytes",v==current)
    for n,e in enumerate(reversed(edits)):
        pos=e["at"];before=e["before"];after=e["after"]
        ck(label+" inverse region "+str(n),v[pos:pos+len(after)]==after)
        v=v[:pos]+before+v[pos+len(after):]
    ck(label+" inverse bytes",v==original)
text_inverse(raw("BASE_WRAPPER"),raw("WRAPPER"),obj("WRAPPER_DELTA")["edit_groups"],"wrapper")
for name,spec in controller_delta["files"].items():
    text_inverse(raw("BASE_"+name),raw("CONTROL_"+name),spec["edit_groups"],name)
validator=raw("VALIDATOR")
ck("original8054 validator present",len(validator.encode())==8054 and validator in raw("BASE_WRAPPER"))
ck("current8054 validator byte exact",validator in raw("WRAPPER"))
def function_segments(src):
    lines=src.splitlines(keepends=True)
    return {n.name:"".join(lines[n.lineno-1:n.end_lineno]) for n in ast.parse(src).body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
oldfunc=function_segments(raw("BASE_gate.py"));newfunc=function_segments(raw("CONTROL_gate.py"))
for name in controller_delta["proof_routines_unchanged"]:ck("unchanged proof routine "+name,oldfunc[name]==newfunc[name])
workflow=raw("BASE_workflow.yml");edits=[]
def replace_all(before,after,label):
    global workflow
    count=workflow.count(before);ck("workflow expected occurrence "+label,count>0)
    start=0
    for j in range(count):
        pos=workflow.index(before,start);edits.append({"name":label+"#"+str(j),"at":pos,"before":before,"after":after})
        workflow=workflow[:pos]+after+workflow[pos+len(before):];start=pos+len(after)
replace_all("d13-query13-seeds001-011-repair","d13-query13-seeds012-028-repair","workflow names and roots")
replace_all("d13_query13_seeds001_011_repair","d13_query13_seeds012_028_repair","package")
replace_all("seeds001_011","seeds012_028","lane")
replace_all(ident(raw("BASE_CALLER"))["sha256"],caller["sha256"],"caller SHA")
for name,key in [("make_report.py","report SHA"),("publish_lane.py","publisher SHA")]:
    replace_all(ident(raw("BASE_"+name))["sha256"],pins[name]["sha256"],key)
replace_all(ident(raw("BASE_CONTROLLER_DELTA.json"))["sha256"],pins["controller_delta"]["sha256"],"delta SHA")
replace_all("Verify eleven original unstarted seed-block repairs","Verify seventeen original failed or unstarted seed-block repairs","step label")
wp=materialize("workflow.yml",workflow,"workflow","current_workflow",False)
workflow_repo=".github/workflows/research-d13-query13-seeds012-028-repair-ci.yml"
rows.append({**wp,"path":workflow_repo,"mode":"100644","role":"current_native_workflow"});newpaths.append(workflow_repo)
material[workflow_repo]=str(OUT/"workflow.yml")
text_inverse(raw("BASE_workflow.yml"),workflow,edits,"workflow")
wd={"schema":"p196-seeds012-028-workflow-delta.v1","status":"PREPARED_NEVER_INVOKED","original":ident(raw("BASE_workflow.yml"),cfg["old_package"]+"/workflow.yml"),"current":wp,"edit_count":len(edits),"edit_groups":edits,"forward_exact":True,"inverse_exact":True,"runtime_caps_unchanged":True,"native_workflow_path":workflow_repo}
materialize("WORKFLOW_DELTA.json",dump(wd),"workflow_delta","metadata_exact_inverse",False)
ck("workflow direct caller digest",caller["sha256"] in workflow)
for k in ["make_report.py","publish_lane.py","controller_delta"]:ck("workflow direct digest "+k,pins[k]["sha256"] in workflow)
ck("old runtime caps retained",'timeout-minutes: 165' in workflow and 'timeout-minutes: 155' in workflow and 'ulimit -v 8388608' in workflow and 'LEAN_NUM_THREADS: "1"' in workflow)
ck("old helper publication32 pin",c["publication_helper"]==old["publication_helper"]==controller_delta["publication_cap32_unchanged"])
ck("current scope excludes accepted000-011",all(int(m[-3:])>=12 for m in targets))
ck("original selected qualification",c["source_repair_provenance"]["selected_failed_original"]==[12,28] and c["source_repair_provenance"]["selected_unstarted_original"]==list(range(13,28)))
ck("outside156 stays pending",c["source_repair_provenance"]["outside_selection_pending"]=={"blocks":[29,184],"count":156,"original_failed":9,"original_unstarted":147})
parse_results=[]
for name in ["restore_accepted552.py","gate.py","make_report.py","publish_lane.py"]:
    parsed=ast.parse((OUT/name).read_text(),filename=name)
    parse_results.append({"file":name,"status":"PASS_AST_ONLY","imports_executed":0,"body_calls":0})
import yaml
data=yaml.safe_load(workflow)
ck("workflow exact sole lane",data["jobs"]["verify"]["strategy"]["matrix"]["include"]==[{"lane":cfg["lane"],"pins":caller["sha256"]}])
ck("workflow trigger exact",data.get("on",data.get(True))["push"]["branches"]==[cfg["branch"]])
parse_results.append({"file":"workflow.yml","status":"PASS_YAML_PARSE_ONLY","dispatch":0})
syntax={"schema":"p196-seeds012-028-syntax-only.v1","status":"PASS","controls":parse_results,"proof_or_helper_execution":0,"formatter_calls":0,"native_calls":0}
materialize("SYNTAX.json",dump(syntax),"syntax","parse_only_metadata",False)
static={"schema":"p196-seeds012-028-controls-static.v1","status":"PASS_NATIVE_PENDING","check_count":len(checks),"checks":checks,"counts":{**cfg["counts"],"old_public_pins":len(old["public_files"]),"current_public_pins":len(c["public_files"])},"proof_routines_unchanged":controller_delta["proof_routines_unchanged"],"receipt_validator":controller_delta["receipt_validator"],"syntax_only":syntax,"operations":{"native":0,"helper":0,"compiler":0,"checker":0,"formatter":0,"query":0,"old_object_fetch":0,"old_object_decode":0,"ref":0},"qualification":"The previous caller-blob publication was interrupted by a shared runtime reset before an identity returned. This metadata-only caller is reconstructed from the exact durable inputs and will be reconciled by content-addressed Git lookup before publication. No candidate, guard or ref was created by that interruption."}
materialize("STATIC.json",dump(static),"static","static_controls_metadata",False)
builder=ident(Path(__file__).read_text(),pkg+"/PREPARE_NATIVE_METADATA.py")
add_builder=False
(OUT/"PREPARE_NATIVE_METADATA.py").write_text(Path(__file__).read_text())
material[builder["path"]]=str(OUT/"PREPARE_NATIVE_METADATA.py")
rows.append({**builder,"mode":"100644","role":"metadata_only_builder"});newpaths.append(builder["path"]);pins["builder"]=builder
runtime={"schema":"p196-seeds012-028-native-runtime-index.v1","status":"RUNTIME_FROZEN_NATIVE_NOT_INVOKED","package":pkg,"branch":cfg["branch"],"lane":cfg["lane"],"parent_receipt":cfg["parent"],"parent_tree":"a3042328a872477189b60fe8d27d32e5477e10ec","target_order":list(targets),"counts":static["counts"],"accepted_context":pins["context"],"accepted_closure":pins["closure"],"controls":{"restorer":pins["wrapper"],"gate":pins["gate.py"],"report":pins["make_report.py"],"publisher":pins["publish_lane.py"],"caller":caller,"workflow":wp},"deltas":{"wrapper":pins["wrapper_delta"],"controller":pins["controller_delta"],"caller":pins["caller_delta"],"workflow":pins["workflow_delta"],"group_adapter":pins["group_delta"]},"source_manifest":pins["provenance_MANIFEST"],"original_result":pins["provenance_GENERATION_RESULT"],"root_source_peer":pins["provenance_ROOT_FORMATTER_PEER"],"returned_output_review":man["output_review"],"new_source_pins":{s["module"]:pins["source_"+str(s["block"])] for s in man["sources"]},"new_audit_pins":{s["module"]:pins["audit_"+str(s["block"])] for s in man["sources"]},"original_seed11_group":pins["original_group"],"adapted_group":pins["adapted_group"],"original_seed11_intake":pins["seed11_INTAKE"],"original_seed11_byte":pins["seed11_BYTE_INTAKE"],"unchanged_base541_caller":plan["base541_caller"],"unchanged_base541_helper":plan["base541_helper"],"publication_helper":c["publication_helper"],"syntax":pins["syntax"],"static":pins["static"],"builder":builder,"current_output_prefix":cfg["output_prefix"],"original_output_roots":obj("BASE_RUNTIME_INDEX.json")["original_output_roots"]+[group["original_output"]],"full_original_validator":controller_delta["receipt_validator"],"native_calls":0,"ref_actions":0,"root_is_sole_activation_owner":True,"pending_independent_controls_peer":True}
materialize("RUNTIME_INDEX.json",dump(runtime),"runtime_index","frozen_runtime_index",False)
state={"config":cfg,"pins":pins,"rows":rows,"public_files":c["public_files"],"new_paths":newpaths,"materials":material,"runtime_index":runtime}
(ROOT/"BUILD_STATE.json").write_text(dump(state))
(ROOT/"PUBLICATION_QUEUE.json").write_text(dump([{"path":path,**ident(Path(loc).read_text()),"local":loc} for path,loc in material.items()]))
print(dump({"status":"PREPARED_METADATA_ONLY","runtime_index":pins["runtime_index"],"caller":caller,"workflow":wp,"static":pins["static"],"checks":len(checks),"paths_before_final_metadata":len(rows),"public_pins":len(c["public_files"]),"sources":17,"audits":17,"native":0}))

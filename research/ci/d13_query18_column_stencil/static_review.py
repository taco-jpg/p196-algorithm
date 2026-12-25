from pathlib import Path
import ast, copy, hashlib, json, re
import yaml

ROOT = Path(__file__).parent
NATIVE, BASE, PROV = ROOT/"native", ROOT/"baseline", ROOT/"provenance"
checks = []
def check(label, ok, detail=None):
    checks.append({"label": label, "pass": bool(ok), **({"detail": detail} if detail is not None else {})})
    if not ok:
        raise AssertionError(label)
def raw(path): return path.read_bytes()
def read(path): return json.loads(raw(path))
def sha(data): return hashlib.sha256(data).hexdigest()
def segment(source, name):
    tree=ast.parse(source)
    node=next(n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef)) and n.name==name)
    return ast.get_source_segment(source,node)
def reverse_delta(before, after, delta):
    value=after
    for e in reversed(delta["edits"]):
        ps=[]; shift=0
        for p in e["positions"]:
            ps.append(p+shift); shift+=len(e["new"])-len(e["old"])
        for p in reversed(ps):
            check("delta fragment: "+e["label"],value[p:p+len(e["new"])]==e["new"])
            value=value[:p]+e["old"]+value[p+len(e["new"]):]
        check("delta step: "+e["label"],sha(value.encode())==e["before_sha256"])
    check("complete delta inverse",value==before)

pins=read(NATIVE/"CONTROL_LOCAL_PINS.json")
paths={"wrapper":"restore_accepted288.py","controller":"gate.py","report":"make_report.py","publisher":"publish_lane.py","caller":"source_pins_chain.json","copy_plan":"COPY_PLAN.json","source_spec":"TARGET_SPEC.json","closure":"IMPORT_CLOSURE.json","controller_delta":"CONTROLLER_DELTA.json","caller_delta":"CALLER_DELTA.json","workflow":"workflow.yml","workflow_delta":"WORKFLOW_DELTA.json"}
for key,name in paths.items():
    data=raw(NATIVE/name)
    check("current local bytes: "+key,len(data)==pins[key]["bytes"] and sha(data)==pins[key]["sha256"])
baseline=read(NATIVE/"CONTROL_BASELINE_INDEX.json")
for key,name in {"wrapper":"restore_accepted287.py","controller":"gate.py","report":"make_report.py","publisher":"publish_lane.py","caller":"source_pins.json","workflow":"workflow.yml","accepted_context":"accepted_context287.json","copy_plan":"COPY_PLAN.json","source_spec":"TARGET_SPEC.json","closure":"IMPORT_CLOSURE.json","controller_delta":"CONTROLLER_DELTA.json"}.items():
    data=raw(BASE/name); p=baseline[key]
    check("baseline local bytes: "+key,len(data)==p["bytes"] and sha(data)==p["sha256"])
delta=read(NATIVE/"CONTROLLER_DELTA.json")
for key,oldname,newname in [("wrapper","restore_accepted287.py","restore_accepted288.py"),("controller","gate.py","gate.py"),("report","make_report.py","make_report.py"),("publisher","publish_lane.py","publish_lane.py")]:
    reverse_delta((BASE/oldname).read_text(),(NATIVE/newname).read_text(),delta["deltas"][key])
for name in ["restore_accepted288.py","gate.py","make_report.py","publish_lane.py"]:
    ast.parse((NATIVE/name).read_text())
    check("Python AST only: "+name,True)
oldgate=(BASE/"gate.py").read_text(); gate=(NATIVE/"gate.py").read_text()
proof_names=["sha","utc","atomic","query","imports","run","audit_axioms","download_pinned_artifact","verify_input_files","run_targets"]
for name in proof_names:
    check("unchanged proof routine: "+name,segment(oldgate,name)==segment(gate,name))
oldw=(BASE/"restore_accepted287.py").read_text(); w=(NATIVE/"restore_accepted288.py").read_text()
def validator(s,key):
    a=s.index("    for group in c['"+key+"']:\n")
    b=s.index("    assert set(recovered) == ADDED",a)
    return s[a:b]
ov=validator(oldw,"accepted_after281_groups"); nv=validator(w,"accepted_after287_groups")
check("original validator exact8534 bytes",len(ov.encode())==8534 and len(nv.encode())==8534)
check("validator label only",nv==ov.replace("accepted_after281_groups","accepted_after287_groups"))
for name in ["digest","safe"]: check("wrapper utility unchanged "+name,segment(oldw,name)==segment(w,name))
ctx=read(PROV/"accepted_context288.json"); priorctx=read(BASE/"accepted_context287.json")
c=read(NATIVE/"source_pins_chain.json"); old=read(BASE/"source_pins.json")
check("accepted counts",len(ctx["modules"])==288 and len(ctx["files"])==756)
for key,row in priorctx["modules"].items():check("old module row "+key,ctx["modules"][key]==row)
for key,row in priorctx["files"].items():check("old accepted file "+key,ctx["files"][key]==row)
check("caller modules exact",c["modules"]==ctx["modules"])
check("caller status exact",c["status"]=="PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT")
check("caller counts",c["verified_dependency_count"]==288 and len(c["files"])==767 and len(c["target_order"])==11)
for key,row in old["public_files"].items():check("old public pin "+key,c["public_files"][key]==row)
for key in ["artifact","publication_helper","expected_compiler_sha256","expected_checker_sha256","checker_source_commit","dependency_compilation_permitted","dependency_replay_repeated","main_mutation_permitted","interrupted_native_attempts"]:
    check("inherited runtime contract "+key,c[key]==old[key])
check("no old dependency compilation",c["dependency_compilation_permitted"] is False and c["dependency_replay_repeated"] is False and c["main_mutation_permitted"] is False)
check("context runtime",ctx["runtime"]["compiler_sha256"]==c["expected_compiler_sha256"] and ctx["runtime"]["checker_sha256"]==c["expected_checker_sha256"] and ctx["runtime"]["checker_commit"]==c["checker_source_commit"])
check("unchanged287 delegate",c["base287_plan"]==baseline["caller"] and c["base287_restoration_helper"]==baseline["wrapper"] and c["base287_context"]==baseline["accepted_context"])
check("old literal staging exact",c["historical_literal18_target_order"]==old["target_order"] and c["historical_literal18_targets"]==old["targets"])
check("old source slots exactly one",old["target_order"]==["P196.UniformSixRelaxationProbe.FourSixEighteenProductCycle"] and len(old["files"])==755)
g=read(PROV/"LITERAL18_COPY_GROUP.json")
check("original group exact",c["accepted_after287_groups"]==[g])
check("original passed master",g["original_master_status"]=="passed" and g["original_receipt_commit"]=="e209b231b98faef023d1e4e0e75a097d975a34cd" and len(g["records"])==38 and len(g["modules"])==1)
for pin in list(g["records"].values())+g["evidence"]:
    check("original material pin "+pin["path"],c["public_files"][pin["path"]]=={"sha256":pin["sha256"],"bytes":pin["bytes"]})
for module,pair in g["pairs"].items():
    row=ctx["modules"][module]
    check("original source binding "+module,pair["source"]["sha256"]==row["source_sha256"] and pair["source"]["bytes"]==row["source_bytes"])
    check("original object binding "+module,pair["object_sha256"]==row["object_sha256"] and pair["object_bytes"]==row["object_bytes"])
    check("original encoded pin "+module,c["public_files"][pair["encoded_object"]["path"]]=={"sha256":pair["encoded_object"]["sha256"],"bytes":pair["encoded_object"]["bytes"]})
spec=read(NATIVE/"TARGET_SPEC.json"); closure=read(NATIVE/"IMPORT_CLOSURE.json")
check("exact spec/caller",c["targets"]==spec["targets"] and c["target_order"]==spec["target_order"])
tables={}
for n in ast.parse(gate).body:
    if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id in ["TARGET_SOURCE_PINS","TARGET_ENDPOINTS","TARGET_AUDIT_NAMESPACES","LANE_TARGETS"]:
        tables[n.targets[0].id]=ast.literal_eval(n.value)
check("lane exact",tables["LANE_TARGETS"]=={"chain":c["target_order"]})
ready=set(ctx["modules"]); expected=dict(ctx["files"]); total=0
for module in c["target_order"]:
    row=c["targets"][module]; src=NATIVE/row["source"]; data=raw(src); text=data.decode()
    check("new target absent "+module,module not in ready)
    check("source bytes "+module,len(data)==row["source_bytes"] and sha(data)==row["source_sha256"]==tables["TARGET_SOURCE_PINS"][module])
    imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",text,re.M)
    check("source imports "+module,imports==row["imports"] and all(x in ready for x in imports if x.startswith("P196.")))
    ns=row["audit_namespace"]
    names=re.findall(r"^#print axioms ([A-Za-z0-9_.]+)\s*$",text,re.M)
    names=[x if x.startswith(ns+".") else ns+"."+x for x in names]
    check("source audit namespace "+module,ns==tables["TARGET_AUDIT_NAMESPACES"][module])
    check("source endpoints "+module,names==row["endpoints"]==tables["TARGET_ENDPOINTS"][module])
    audit=NATIVE/"audits"/("_".join(module.split(".")[2:])+".lean")
    names2=re.findall(r"^#print axioms ([A-Za-z0-9_.]+)\s*$",audit.read_text(),re.M)
    check("audit file endpoints "+module,names2==row["endpoints"])
    check("source public pin "+module,c["public_files"][row["public_source_path"]]=={"sha256":sha(data),"bytes":len(data)})
    expected[row["source"]]={"sha256":sha(data),"bytes":len(data)}
    total+=len(row["endpoints"]); ready.add(module)
check("all767 staged files exact",expected==c["files"])
check("all511 endpoint audits",total==511)
reached=set()
def visit(name):
    if name in c["targets"]:
        for d in c["targets"][name]["imports"]:
            if d.startswith("P196."):visit(d)
    else:
        check("dependency exists "+name,name in ctx["modules"])
        if name in reached:return
        reached.add(name)
        for d in ctx["modules"][name]["imports"]:
            if d.startswith("P196."):visit(d)
for m in c["target_order"]:visit(m)
check("exact147 closure",sorted(reached)==c["target_reachable_project_dependencies"]==closure["accepted_modules"] and len(reached)==147==c["target_reachable_project_dependency_count"])
for m in reached:check("closure original row "+m,closure["records"][m]==ctx["modules"][m])
workflow=(NATIVE/"workflow.yml").read_text(); oldworkflow=(BASE/"workflow.yml").read_text()
reverse_delta(oldworkflow,workflow,read(NATIVE/"WORKFLOW_DELTA.json"))
wf=yaml.safe_load(workflow)
check("YAML parse only",isinstance(wf,dict))
check("workflow branch exact",wf.get("on",wf.get(True))["push"]["branches"]==[c["branch"]])
check("workflow caller hash",wf["jobs"]["verify"]["strategy"]["matrix"]["include"]==[{"lane":"chain","pins":pins["caller"]["sha256"]}])
for key,name in [("report","make_report.py"),("publisher","publish_lane.py"),("controller_delta","CONTROLLER_DELTA.json")]:
    check("workflow direct hash "+key,'digest(root/"'+name+'")=="'+pins[key]["sha256"]+'"' in workflow)
check("workflow same timeouts",wf["jobs"]["verify"]["timeout-minutes"]==165 and next(s for s in wf["jobs"]["verify"]["steps"] if s.get("timeout-minutes"))["timeout-minutes"]==155)
check("workflow one thread",wf["jobs"]["verify"]["env"]["LEAN_NUM_THREADS"]=="1")
check("workflow same memory",workflow.count("ulimit -v 8388608")==1)
check("current output isolated","d13-query18-sparse-literal" not in workflow and "/d13-query18-column-stencil-" in workflow)
for key,name in [("report","make_report.py"),("publisher","publish_lane.py")]:
    text=(NATIVE/name).read_text()
    check("isolated "+key+" output","d13-query18-column-stencil" in text and "d13-query18-sparse-literal" not in text)
    check("isolated "+key+" report","reports/research/Query18ColumnStencil/" in text and "reports/research/Query18SparseLiteral/" not in text)
summary={"schema":"p196.query18-column-static-controls.v1","status":"PASS_SOURCE_ONLY_NATIVE_PENDING","checks":len(checks),"failed":0,"counts":read(NATIVE/"COUNTS.json"),"python_ast_parses":4,"yaml_parses":1,"source_predicate_evaluations":0,"helper_calls":0,"decoder_calls":0,"proof_calls":0,"query_calls":0,"formatter_calls":0,"ref_updates":0,"records":checks}
(ROOT/"STATIC_CONTROLS.json").write_text(json.dumps(summary,indent=2)+"\n")
print(json.dumps({k:v for k,v in summary.items() if k!="records"}))

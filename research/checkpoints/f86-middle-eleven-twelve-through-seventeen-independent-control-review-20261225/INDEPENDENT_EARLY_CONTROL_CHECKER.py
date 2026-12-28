#!/usr/bin/env python3
"""Read-only DATA checks; never imports or executes the candidate controller/helpers."""
import ast, hashlib, json, re
from pathlib import Path
ROOT=Path(__file__).resolve().parent
P=ROOT/"inputs/current"
RECORDS=[]
def check(name, ok, detail=None):
    RECORDS.append({"name":name,"pass":bool(ok),**({} if detail is None else {"detail":detail})})
def js(path): return json.loads(path.read_text())
def txt(path): return path.read_text()
def pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob_sha1":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),"mode":"100644"}
def fp(path): return pin(path.read_bytes())
def imports(text):
    return [n for line in re.findall(r"(?m)^import\s+([^\n]+)",text) for n in line.split()]
def span(text,a,b):
    start=text.index(a)
    return text[start:text.index(b,start)]
code=txt(P/"run_gate.py"); oldcode=txt(P/"baseline/run_gate.py")
flow=txt(P/"WORKFLOW.yml"); oldflow=txt(P/"baseline/WORKFLOW.yml")
C={}
for node in ast.parse(code).body:
    if isinstance(node,ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0],ast.Name):
        try: C[node.targets[0].id]=ast.literal_eval(node.value)
        except (ValueError,TypeError): pass
T=C["EXACT_TARGETS"]; A=C["EXACT_AUTHORITIES"]
E=js(P/"ENDPOINTS.json")["endpoints"]
B=js(P/"SOURCE_CURRENT_BINDINGS.json")["source_authorities"]
check("literal ordered six target map",T==js(P/"TARGETS.json")["targets"] and len(T)==6 and len({t["module"] for t in T})==6)
check("literal six authority map",A==B and len(A)==len(E)==6)
check("63+6+6/18 scope",C["SCOPE"]=={"accepted_inputs":63,"new_modules":6,"new_endpoints":6,"native_stages":18})
check("unchanged per-stage native limits",C["LIMITS"]=={"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,"cpus":1,"stack_bytes":67108864})
check("four executable Python paths",C["CODE"]==("run_gate.py","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py"))
for name,sha in C["EXACT_HELPERS"].items():
    check("exact successful helper "+name,fp(P/name)["sha256"]==sha)
for t,a,e in zip(T,A,E):
    tag=a["slug"]+" "
    path=P/a["genuine_review"]["file"]; r=js(path)
    check(tag+"whole genuine review identity",fp(path)=={k:a["genuine_review"][k] for k in ("bytes","sha256","git_blob_sha1","mode")})
    check(tag+"exact candidate/status",r["schema"]==1 and r["status"]=="PASS_UNCOMPILED" and r["candidate"]==a["candidate"])
    check(tag+"source-only actual bool/null schema",r["compiled"] is False and r["native_acceptance"] is a["expected_native_acceptance"] and r["new_object"] is None)
    check(tag+"exact source scope dictionary",r["exact_source_scope"]==a["review_source_scope"] and a["review_source_scope"] in ({"new_modules":1,"endpoints":1},{"modules":1,"endpoints":1}))
    check(tag+"full endpoint from exact namespace",r["module"]==t["module"]==e["module"] and r["endpoint"]==a["review_endpoint"]==e["review_endpoint"] and e["endpoint"]==t["module"]+"."+r["endpoint"].rsplit(".",1)[-1] and t["endpoints"]==[e["endpoint"]])
    check(tag+"source and audit review descriptors",r["source"]==a["source"] and r["audit"]==a["audit"])
    texts={}
    for role in ("source","audit"):
        path=P/t[role+"_file"]; q=txt(path); f=fp(path); texts[role]=q
        check(tag+role+" complete byte/SHA/Git identity",all(f[k]==a[role][k] for k in ("bytes","sha256","git_blob_sha1")) and f["bytes"]==t[role+"_bytes"] and f["sha256"]==t[role+"_sha256"])
        check(tag+role+" exact import header",imports(q)==t[role+"_imports"])
    source,audit=texts["source"],texts["audit"]
    marker="theorem "+e["endpoint"].rsplit(".",1)[-1]
    check(tag+"unique endpoint and literal example",source.count(marker)==1 and audit.count("\nexample\n")==1)
    source_type=source.split(marker,1)[1].split(" := by",1)[0]
    audit_type=audit.split("\nexample",1)[1].split(" :=",1)[0]
    check(tag+"whole unchanged source type",source_type==e["complete_source_type"]==r["complete_source_type"]==r["full_type"])
    check(tag+"whole independently literal audit type",audit_type==e["complete_literal_audit_type"]==r["complete_literal_audit_type"]==r["full_literal_type"])
    check(tag+"actual telescope representation",e["public_telescope"]==a["public_telescope"]==r["public_telescope"])
    tel=r["public_telescope"]["text"] if type(r["public_telescope"]) is dict else r["public_telescope"]
    check(tag+"original17/14/five/no new premises",source_type.startswith(tel) and audit_type.startswith(tel) and r["original_binders"]==e["original_binders"]==17 and r["original_premises"]==e["original_premises"]==14 and r["original_conclusion_implications"]==e["original_conclusion_implications"]==5 and type(r["additional_public_premises"]) is int and r["additional_public_premises"]==e["additional_public_premises"]==0 and r["new_public_premises"]==e["new_public_premises"]==[])
    check(tag+"axiom-print names exact",re.findall(r"(?m)^#print axioms\s+(\S+)\s*$",source)==t["source_print_names"] and "namespace "+t["module"]+"\n" in source and re.findall(r"(?m)^#print axioms\s+(\S+)\s*$",audit)==t["endpoints"] and t["audit_print_names"]=={e["endpoint"]:e["endpoint"]})

admission=js(ROOT/"CURRENT_ROOT_ADMISSION.json")
prior=js(P/"accepted62/accepted_imports.json")
manifest=js(P/"accepted_imports.json")
def module_path(name,suffix): return name.replace(".","/")+suffix
old_snapshot={module_path(r["module"],".olean"):r["object"]["sha256"] for r in prior["imports"]}
snapshot={module_path(r["module"],".olean"):r["object"]["sha256"] for r in manifest["imports"]}
graph={r["module"]:r["imports"] for r in manifest["imports"]}
check("complete actual Root63 admission identity",fp(ROOT/"CURRENT_ROOT_ADMISSION.json")==C["ADMISSION_PIN"] and (ROOT/"CURRENT_ROOT_ADMISSION.json").read_bytes()==(P/"authority/accepted63/ROOT_NATIVE_ACCEPTANCE.json").read_bytes())
check("actual admission status and owner representation",admission["status"]=="ROOT_ACCEPTED_EXACT_TWENTIETH_FOURTEEN62_NORMALIZED_NATIVE_ARTIFACT" and admission["native_acceptance"] is True and admission["admission_owner"]=="Root64 / bowen")
check("actual62-to63 admission scope",admission["scope"]=={"accepted_inputs_before":62,"newly_admitted_modules":1,"newly_admitted_full_endpoints":1,"admitted_source_context_after":63,"native_stages":3})
check("admitted full original boundary",admission["original_binders"]==17 and admission["original_premises"]==14 and admission["conclusion_implications"]==5 and type(admission["additional_public_premises"]) is int and admission["additional_public_premises"]==0)
check("prior62 manifest whole historical equality",(P/"accepted62/accepted_imports.json").read_bytes()==(ROOT/"PRIOR62_MANIFEST.json").read_bytes())
check("all62 complete import records preserved",prior["enabled"] is True and prior["pending_roots"]==prior["context_conflicts"]==[] and len(prior["imports"])==62 and manifest["enabled"] is True and manifest["pending_roots"]==manifest["context_conflicts"]==[] and len(manifest["imports"])==63 and manifest["imports"][:-1]==prior["imports"])
for key in prior:
    if key not in ("purpose","accepted_roots","imports"):
        check("historical manifest field preserved "+key,manifest[key]==prior[key])
check("actual prior62 snapshot",admission["accepted_previous"]["count"]==62 and admission["accepted_previous"]["object_snapshot"]==old_snapshot)
check("actual63 graph and snapshot",admission["accepted_after"]["count"]==63 and admission["accepted_after"]["object_snapshot"]==snapshot and admission["source_graph"]==graph)
check("actual63 source closure",admission["source_closure"]=={"nodes":63,"project_edges":100,"standard_edges":5,"reachable_nodes":63,"unreachable":[]})
check("all three admitted supplier stages", [r["stage"] for r in admission["stages"]]==["compile","official_replay","imported_audit"] and all(r["module"]==C["ACCEPTED_PREFIX"] and r["returncode"]==0 and r["status"]=="passed" and 0<=r["seconds"]<=1200 and r["postcheck"]["status"]=="passed" and r["postcheck"]["runtime"]["status"]=="passed" for r in admission["stages"]))
check("exact supplier axiom map",admission["endpoint_axioms"]=={"compile":["propext","Classical.choice","Quot.sound"],"imported_audit":["propext","Classical.choice","Quot.sound"]})
added=manifest["imports"][-1]; product=admission["new_object"]; encoding=js(P/"accepted63/NEW_OBJECT_ENCODING.json")
check("sole accepted63 append identity",added["module"]==C["ACCEPTED_PREFIX"] and added["source"]["bytes"]==admission["source"]["bytes"] and added["source"]["sha256"]==admission["source"]["sha256"] and added["object"]["bytes"]==product["bytes"] and added["object"]["sha256"]==product["sha256"] and added["original_acceptance"]["commit"]==C["ADMISSION_COMMIT"])
check("admitted source full bytes and imports",all(fp(P/"accepted63/Source.lean.txt")[k]==admission["source"][k] for k in ("bytes","sha256","git_blob_sha1")) and imports(txt(P/"accepted63/Source.lean.txt"))==added["imports"])
check("exact complete carrier descriptor",fp(P/"accepted63/NEW_OBJECT_ENCODING.json")==product["carrier_pin"] and encoding["encoding"]=="gzip+base64-split-text" and len(encoding["parts"])==15 and encoding["original_bytes"]==product["bytes"] and encoding["original_sha256"]==product["sha256"] and encoding["original_git_blob_sha1"]==product["git_blob_sha1"] and product["original_zip_mode_raw"]==33188 and product["original_permission_mode"]==420)
for part in encoding["parts"]:
    raw=(P/"accepted63"/part["path"]).read_bytes()
    check("complete unchanged saved carrier "+part["path"],pin(raw)=={k:part[k] for k in ("bytes","sha256","git_blob_sha1","mode")} and raw.endswith(b"\n") and b"\n" not in raw[:-1])
check("complete encoded length without decoder",sum(p["bytes"]-1 for p in encoding["parts"])==encoding["base64_characters"])
objects=js(ROOT/"CURRENT_ROOT_OBJECT_SNAPSHOT.json")
check("exact Root63 physical snapshot",objects["count"]==63 and objects["objects"]==snapshot and (ROOT/"CURRENT_ROOT_OBJECT_SNAPSHOT.json").read_bytes()==(P/"authority/accepted63/ACCEPTED63_OBJECTS.json").read_bytes())
available=set(graph); full_graph=dict(graph)
for target in T:
    check(target["label"]+" dependency-before-consumer",target["module"] not in available and set(target["source_imports"])<=available)
    available.add(target["module"]); full_graph[target["module"]]=target["source_imports"]
reached=set(); active=set(); traversal={"cycle":False,"missing":False}
def visit(name):
    if name in ("Std","Init"): return
    if name in active: traversal["cycle"]=True; return
    if name in reached: return
    if name not in full_graph: traversal["missing"]=True; return
    active.add(name)
    for child in full_graph[name]: visit(child)
    active.remove(name); reached.add(name)
visit(T[-1]["module"])
check("69-node complete acyclic reachability",len(full_graph)==len(reached)==69 and not any(traversal.values()) and js(P/"EXACT_SOURCE_CLOSURE.json")["graph"]==full_graph)
check("106 project and5 standard edges",sum(n in full_graph for v in full_graph.values() for n in v)==106 and sum(n in ("Std","Init") for v in full_graph.values() for n in v)==5)
issuance=js(ROOT/"ACTUAL_PREPARATION_ISSUANCE.json"); claim=js(P/"ACTUAL_NATIVE_CLAIM.json")
check("actual complete frozen task issuance",claim==C["EXACT_CLAIM"] and claim==issuance.get("task",issuance.get("claim")))
check("strict current fence1 scope",claim["taskId"]==C["TASK"] and claim["agentNumber"]==64 and claim["owner"]=="bowen" and claim["fence"]==C["NATIVE_FENCE"]==1 and claim["status"]=="active" and claim["resultEventId"] is None)

composition=js(P/"CONTROLLER_COMPOSITION.json")
main_start="def main():\n"; current_main=code[code.index(main_start):]; old_main=oldcode[oldcode.index(main_start):]; transformed=old_main
for op in composition["main_operations"]:
    check("main unique forward "+op["label"],transformed.count(op["before"])==1)
    transformed=transformed.replace(op["before"],op["after"])
check("whole main five-operation forward",transformed==current_main)
for op in reversed(composition["main_operations"]):
    check("main unique inverse "+op["label"],transformed.count(op["after"])==1)
    transformed=transformed.replace(op["after"],op["before"])
check("whole main five-operation inverse",transformed==old_main)
native=span(code,"        def stage(",'        need(len(record["targets"])')
check("whole native3921 exactly retained",native==span(oldcode,"        def stage(",'        need(len(record["targets"])') and pin(native.encode())==composition["native_unit"] and native==txt(P/"native/NATIVE_UNIT.py.txt"))
old62=span(code,"def bind_restored(","def main():")
check("old62 complete binder retained",old62==span(oldcode,"def bind_restored(","def main():") and pin(old62.encode())==composition["old62_binding_exact"])
wd=js(P/"WORKFLOW_DELTA.json"); w=oldflow
def offsets(s,needle):
    result=[]; i=0
    while True:
        i=s.find(needle,i)
        if i<0: return result
        result.append(i); i+=len(needle)
for op in wd["operations"]:
    found=offsets(w,op["before"])
    check("workflow forward offsets "+op["label"],found==op["before_offsets"] and len(found)==op["count"])
    w=w.replace(op["before"],op["after"])
    check("workflow after offsets "+op["label"],offsets(w,op["after"])==op["after_offsets"])
check("whole workflow exact forward",w==flow)
for op in reversed(wd["operations"]):
    check("workflow inverse offsets "+op["label"],offsets(w,op["after"])==op["after_offsets"])
    w=w.replace(op["after"],op["before"])
check("whole workflow exact inverse",w==oldflow)
line=next(s.strip() for s in flow.splitlines() if s.strip().startswith("text_targets="))
exported=ast.literal_eval(line.split("=",1)[1]); projection=js(P/"CURRENT_PROJECTION_CONTRACT.json")
check("exact39 preserved member paths",len(exported)==39 and exported==projection["text_targets"] and sorted(exported)==projection["expected_paths"])
check("all six source/audit projection identities",all(exported.get(projection["prefix"]+"/lean/"+module_path(t["module"],".lean"))=={"bytes":t["source_bytes"],"sha256":t["source_sha256"]} and exported.get(projection["prefix"]+"/lean/Audits/"+t["module"].rsplit(".",1)[-1]+".lean")=={"bytes":t["audit_bytes"],"sha256":t["audit_sha256"]} for t in T))
line=next(s.strip() for s in flow.splitlines() if s.strip().startswith("allowed_objects=set("))
allowed=ast.literal_eval(ast.parse(line.split("=",1)[1],mode="eval").body.args[0])
check("only six new target objects exported",allowed==sorted(projection["prefix"]+"/objects/"+module_path(t["module"],".olean") for t in T) and allowed==projection["allowed_new_objects"])
check("original archive sealed before byte projection",flow.index("with zipfile.ZipFile(out,'w'")<flow.index("text_targets=") and "with zipfile.ZipFile(out,'r') as saved:" in flow)
check("explicit aggregate projection bounds",projection["per_file_raw"]==16*1024*1024 and projection["total_raw"]==96*1024*1024 and projection["total_gzip"]==24*1024*1024 and wd["native_limits_unchanged"]==C["LIMITS"])
check("explicit global job360 minutes", "timeout-minutes: 360" in flow and any(op["before"]=="timeout-minutes: 150" and op["after"]=="timeout-minutes: 360" for op in wd["operations"]))
check("one remote pinned runtime dependency call",flow.count("gh api repos/taco-jpg/p196-algorithm/actions/artifacts/17786433755/zip")==1 and 'if [ "$P196_R71_DOWNLOAD_STATUS" -eq 0 ] && [ "$P196_R71_PARENT_STATUS" -eq 0 ]; then' in flow and 'if [ "$P196_R71_BOOTSTRAP_STATUS" -ne 0 ]; then exit "$P196_R71_BOOTSTRAP_STATUS"; fi' in flow)
check("actual same unused route first-push guard",'github.run_attempt == 1' in flow and "branches: ["+C["BRANCH"]+"]" in flow and C["WORKFLOW_PATH"] in flow and 'os.environ.get("GITHUB_RUN_ATTEMPT") == "1"' in code)
check("inactive and complete current-review guards",'pins.get("enabled") is True' in code and 'review.get("approved_immutable_input_sha256") == {n: h for n, h in files.items() if n != "INDEPENDENT_CONTROL_REVIEW.json"}' in code and 'not any(p.is_symlink() for p in packet.rglob("*"))' in code)
check("exact eighteen ordered native terminal check",'record["native_processes_started"] == 18 and record["native_launch_attempts"] == 18' in code and '[(t["module"], stage_name) for t in targets for stage_name in ("compile", "official_replay", "imported_audit")]' in code)
check("fresh exclusive admitted object install",'not obj.exists() and not obj.is_symlink() and rel_obj not in snapshot' in code and 'with obj.open("xb") as stream:' in code and 'obj.chmod(0o444)' in code and 'restore.freeze_imports(import_root)' in code)
check("strict complete carrier decode guards",'base64.b64decode(encoded, validate=True)' in code and 'hashlib.sha256(packed).hexdigest() == encoding["compressed_sha256"]' in code and 'blob_sha(raw) == product["git_blob_sha1"]' in code and 'format(zlib.crc32(raw) & 0xffffffff, "08x") == product["crc32"]' in code and 'stream.read(encoding["original_bytes"] + 1)' in code)
check("old62 snapshot both sides of promotion",'snapshot == admission["accepted_previous"]["object_snapshot"]' in code and 'snapshot == admission["accepted_after"]["object_snapshot"]' in code and code.count("restore.verify_unchanged(import_root, snapshot)")>=4)
check("all runtime inventory checks retained",'helper.prepare_runtime_inventory(packet, runtime, runtime_root, output)' in code and 'helper.verify_runtime_inventory(*runtime_context)' in code and 'Pinned compiler/library/checker differs' in code and 'Full runtime inventory failed before any native process' in code)
check("checker child compiler PATH is pinned",'PATH=str(sysroot / "bin") + os.pathsep + os.environ.get("PATH", "")' in code)
expected=js(ROOT/"EXPECTED_INPUTS.json")
for binding in expected["origin_review_rows"]:
    a=next(x for x in A if x["slug"]==binding["slug"])
    check(binding["slug"]+" genuine original commit/file identity",binding["commit"]==a["genuine_review"]["commit"] and binding["main"]["sha"]==a["genuine_review"]["git_blob_sha1"] and binding["main"]["status"]=="added")
failed=sum(not r["pass"] for r in RECORDS)
report={"schema":1,"status":"PASS_BOUNDED_CURRENT_SIX_EARLY_CONTROLS" if not failed else "FAIL_BOUNDED_CURRENT_SIX_EARLY_CONTROLS","candidate":expected["candidate"]["commit"],"packet_tree":expected["packet_tree"],"check_count":len(RECORDS),"failed":failed,"records":RECORDS,"execution":{"controller":0,"project_helper":0,"native":0,"original_provider":0,"compact_decoder":0,"carrier_decoder":0,"historical_suite":0},"qualification":"Early immutable code, source authority and admission DATA only. Complete final gate maps/current review/readback remain required."}
with (ROOT/"EARLY_INDEPENDENT_DATA.json").open("x") as f:
    json.dump(report,f,indent=2); f.write("\n")
print(json.dumps({k:report[k] for k in ("status","check_count","failed")}))
for r in RECORDS:
    if not r["pass"]: print(json.dumps(r))

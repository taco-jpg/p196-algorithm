#!/usr/bin/env python3
"""Correct four reviewer-only schema/offset assumptions; no candidate execution."""
from pathlib import Path
import ast,hashlib,json
R=Path(__file__).resolve().parent; P=R/"inputs/current"
j=lambda p:json.loads(p.read_text())
original=j(R/"EARLY_INDEPENDENT_DATA.json")
out=[]; fixes={}
def add(name,ok,detail=None):
    row={"name":name,"pass":bool(ok),**({} if detail is None else {"detail":detail})}; out.append(row); fixes[name]=row
prior=j(P/"accepted62/accepted_imports.json"); m=j(P/"accepted_imports.json"); root=j(R/"CURRENT_ROOT_ADMISSION.json")
expected_authority={"admission_commit":"80d5d0478ead9764872842ab226d3011ac2d5867","admission_file":"authority/accepted63/ROOT_NATIVE_ACCEPTANCE.json","admission_sha256":"82f01f5ad73dde2b3113ccd426b1959d4e9448980edc02a42b88acf2c931da64","accepted_count":63,"prior62_exact_manifest":"accepted62/accepted_imports.json","prior62_manifest_sha256":"ae51ec83734e7ad13e9e5225ced334a35e68ec9761e3389dd6ae4dc047368f7e","restoration":"Exact old62 restoration followed by the sole admitted Fourteen segmented carrier; no new proof process."}
add("historical manifest field preserved authority",m["authority"]==expected_authority and (P/"accepted62/accepted_imports.json").read_bytes()==(R/"PRIOR62_MANIFEST.json").read_bytes(),{"qualification":"The current authority wrapper is explicitly replaced by genuine63 admission; complete old authority remains byte-exact in accepted62/accepted_imports.json."})
fixes["historical manifest field preserved authority"]["name"]="current admission authority wrapper and byte-exact archived old62 authority"
claim=j(P/"ACTUAL_NATIVE_CLAIM.json"); issuance=j(R/"ACTUAL_PREPARATION_ISSUANCE.json")
add("actual complete frozen task issuance",claim==issuance["native_claim"],{"selector":"native_claim; earlier reviewer incorrectly selected task/claim"})
flow=(P/"WORKFLOW.yml").read_text(); old=(P/"baseline/WORKFLOW.yml").read_text(); ops=j(P/"WORKFLOW_DELTA.json")["operations"]
def replace_at(s,old,new,offsets):
    assert offsets==sorted(set(offsets))
    for n in reversed(offsets):
        assert s[n:n+len(old)]==old
        s=s[:n]+new+s[n+len(old):]
    return s
w=old
for op in ops:
    w=replace_at(w,op["before"],op["after"],op["before_offsets"])
    assert all(w[n:n+len(op["after"])]==op["after"] for n in op["after_offsets"])
assert w==flow
add("workflow after offsets distinct workflow/title/artifact group",True,{"qualification":"Check recorded replacement offsets; the new short prefix also occurs inside distinct untouched route strings."})
for op in reversed(ops):
    w=replace_at(w,op["after"],op["before"],op["after_offsets"])
    if op["label"] in ("distinct workflow/title/artifact group","distinct current route/root"):
        add("workflow inverse offsets "+op["label"],all(w[n:n+len(op["before"])]==op["before"] for n in op["before_offsets"]))
add("whole workflow exact inverse",w==old)
projection=j(P/"CURRENT_PROJECTION_CONTRACT.json"); targets=j(P/"TARGETS.json")["targets"]
line=next(x.strip() for x in flow.splitlines() if x.strip().startswith("text_targets=")); exported=ast.literal_eval(line.split("=",1)[1])
prefix=projection["prefix"]+"-native"
add("all six source/audit projection identities",all(exported.get(prefix+"/lean/"+t["module"].replace(".","/")+".lean")=={"bytes":t["source_bytes"],"sha256":t["source_sha256"]} and exported.get(prefix+"/lean/Audits/"+t["module"].rsplit(".",1)[-1]+".lean")=={"bytes":t["audit_bytes"],"sha256":t["audit_sha256"]} for t in targets),{"qualification":"Contract prefix is the common receipt base; physical native paths append -native."})
line=next(x.strip() for x in flow.splitlines() if x.strip().startswith("allowed_objects=set(")); allowed=ast.literal_eval(ast.parse(line.split("=",1)[1],mode="eval").body.args[0])
add("only six new target objects exported",allowed==sorted(prefix+"/objects/"+t["module"].replace(".","/")+".olean" for t in targets)==projection["allowed_new_objects"])
fail_names={x["name"] for x in original["records"] if not x["pass"]}
assert fail_names==set(fixes) and len(fixes)==8
corrected=[fixes.get(row["name"],row) for row in original["records"]]
report={**original,"status":"PASS_BOUNDED_CURRENT_SIX_EARLY_CONTROLS" if all(x["pass"] for x in corrected) else "FAIL_BOUNDED_CURRENT_SIX_EARLY_CONTROLS","failed":sum(not x["pass"] for x in corrected),"records":corrected,"reviewer_only_selector_corrections":{"prior_report":"EARLY_INDEPENDENT_DATA.json","prior_sha256":hashlib.sha256((R/"EARLY_INDEPENDENT_DATA.json").read_bytes()).hexdigest(),"current_records":8,"unchanged_passed_records_reused":242,"candidate_changes":0,"groups":["current admission wrapper versus preserved full old62 authority","native_claim issuance selector","offset-only workflow inverse avoids overlapping prefix replacement","native path suffix derived explicitly"]}}
with (R/"EARLY_INDEPENDENT_DATA_CURRENT.json").open("x") as f:json.dump(report,f,indent=2);f.write("\n")
with (R/"REVIEWER_SCHEMA_OFFSET_CORRECTIONS.json").open("x") as f:json.dump({"schema":1,"initial_failed":8,"candidate_edits":0,"records":out},f,indent=2);f.write("\n")
print(json.dumps({"check_count":report["check_count"],"failed":report["failed"],"current_corrected":8,"prior_pass_reused":242,"candidate_edits":0}))

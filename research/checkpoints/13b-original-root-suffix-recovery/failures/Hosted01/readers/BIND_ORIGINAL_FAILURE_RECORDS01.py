import json,hashlib,re
from pathlib import Path
b=Path("/tmp/p196_publication_original_root_suffix_failed01");o=b/"original"
sha=lambda x:hashlib.sha256(x).hexdigest()
rep=json.loads((o/"verification.json").read_bytes());spec=json.loads((o/"inputs.json").read_bytes())
pins=rep["source_modules_sha256"];checks=[]
for module,p in spec["source_closure"].items():
    actual=pins[module]
    got=actual["sha256"] if isinstance(actual,dict) else actual
    assert got==p["sha256"],module
    checks.append({"module":module,"sha256":got,"pass":True})
assert rep["source_commit"]=="3f5c6226cac61371fab65b8aab1c9beb46afe4cb"
assert rep["requested_build_modules"]==["P196.N228ClosingTail.RootSuffix"]
assert rep["requested_audit_projects"]==["OriginalRootSuffix"]
assert rep["verification_script_sha256"]==spec["unchanged_policy_sha256"]["tools/verify.py"]
assert rep["verification_support_sha256"]["tools/lean_source.py"]==spec["unchanged_policy_sha256"]["tools/lean_source.py"]
selected={k:v for k,v in rep.items() if k!="source_modules_sha256"}
selected["source_modules_sha256"]={m:pins[m] for m in spec["source_closure"]}
selected["projection_scope"]={"status":"EXACT_SELECTED_SOURCE_PROJECTION_NOT_FULL_GLOBAL_REPORT","full_report_sha256":sha((o/"verification.json").read_bytes()),"full_report_bytes":(o/"verification.json").stat().st_size,"repository_source_count":len(pins),"selected_source_count":len(spec["source_closure"]),"full_original_report_retained":"original/verification.json and original ZIP"}
(b/"SELECTED_ORIGINAL_REPORT.json").write_text(json.dumps(selected,indent=2,ensure_ascii=False)+"\n")
tail=rep["phases"]["build"]["diagnostic_tail"]
(b/"ORIGINAL_DIAGNOSTIC_TAIL.txt").write_text(tail)
(b/"SELECTED_SOURCE_REPORT_BINDING.json").write_text(json.dumps(checks,indent=2)+"\n")
err=[line for line in tail.splitlines() if re.search(r"RootSuffix.lean:\d+:\d+:.*omega",line)]
assert len(err)==2,err
print(json.dumps({"status":"PASS_SELECTED_ORIGINAL_REPORT_BINDING","selected_sources":len(checks),"global_sources":len(pins),"errors":err,"report_sha256":sha((o/"verification.json").read_bytes()),"report_bytes":(o/"verification.json").stat().st_size,"tail_sha256":sha(tail.encode()),"projection_sha256":sha((b/"SELECTED_ORIGINAL_REPORT.json").read_bytes())}))

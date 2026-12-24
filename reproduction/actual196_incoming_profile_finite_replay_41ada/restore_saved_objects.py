#!/usr/bin/env python3
"""Install exact accepted quotient and compiled finite objects; run no proof."""
import gzip, io, json, os
from pathlib import Path
from common import OWN,BASE,PACKAGE,MODULE_PREFIX,need,plan,sha,raw_sha,write_new,record,protected_snapshot

def object_bytes(row):
    raw=(PACKAGE/row["file"]).read_bytes()
    need(len(raw)==row["bytes"] and raw_sha(raw)==row["sha256"],"Compressed object differs")
    with gzip.GzipFile(fileobj=io.BytesIO(raw)) as stream:
        data=stream.read(row["object_bytes"]+1)
    need(len(data)==row["object_bytes"] and len(data)>=64 and data.startswith(b"olean") and
         raw_sha(data)==row["object_sha256"],"Exact nonempty official object required")
    return data

def full_snapshot(value):
    result=protected_snapshot(value)
    q=value["accepted_quotient"];stem=BASE/Path(*q["module"].split("."))
    for suffix,key in [(".lean","source_sha256"),(".olean","object_sha256")]:
        p=stem.with_suffix(suffix)
        need(p.is_file() and not p.is_symlink() and sha(p)==q[key],"Accepted quotient differs")
        result[str(p)]=q[key]
    need(len(result)==56,"Exact28 protected source/object pairs required")
    return result

def main():
    value,dispatch=plan()
    need(os.environ.get("GITHUB_ACTIONS")=="true" and os.environ.get("GITHUB_RUN_ATTEMPT")=="1",
         "First hosted attempt only")
    need(not os.environ.get("GH_TOKEN") and not os.environ.get("GITHUB_TOKEN"),"No credential in restore stage")
    base=json.loads((OWN/"quotient_bootstrap_receipt.json").read_text())
    need(base["status"]=="PASS_EXACT27_ACCEPTED_IMPORTS","Unchanged27-import bootstrap required")
    q=value["accepted_quotient"];target=value["targets"][0]
    need(q["module"]==MODULE_PREFIX+"IncomingProfileQuotient" and
         target["module"]==MODULE_PREFIX+"IncomingProfileQuotientTable","Exact import and target")
    primary=json.loads((PACKAGE/q["primary_report"]).read_text())
    official=json.loads((PACKAGE/q["official_receipt"]).read_text())
    qclosure={r["module"]:{"source":r["source_sha256"],"object":r["object_sha256"]}
              for r in value["imports"] if r["module"] not in
              {MODULE_PREFIX+"NativeClosureFactorTable",MODULE_PREFIX+"SourceUnionFactorTable",
               MODULE_PREFIX+"IncomingProfileTable"}}
    qclosure[q["module"]]={"source":q["source_sha256"],"object":q["object_sha256"]}
    need(len(qclosure)==25 and primary["status"]=="PASS_QUOTIENT_ONE_MODULE_SEVEN_ENDPOINTS" and
         primary["source_sha256"]==q["source_sha256"] and primary["object_sha256"]==q["object_sha256"] and
         primary["official_receipt_sha256"]==sha(PACKAGE/q["official_receipt"]) and
         primary["compile_receipt_sha256"]==sha(PACKAGE/q["compile_receipt"]) and
         primary["endpoints"]==q["endpoints"] and primary["new_same_object_official_replays"]==1 and
         primary["audit_endpoints"]==7 and primary["old_dependency_compiles"]==primary["old_proof_replays"]==0,
         "Actual quotient1/7 acceptance required")
    need(official["status"]=="PASS" and official["module"]==q["module"] and
         official["before"]==official["after"]==qclosure and official["endpoints"]==q["endpoints"] and
         official["source_recompile"] is False and
         [s["stage"]for s in official["steps"]]==["official_kernel_replay","imported_axiom_audit"] and
         all(s["returncode"]==0 for s in official["steps"]),"Complete accepted quotient receipt")
    for step in official["steps"]:
        need(sha(PACKAGE/("accepted_quotient/official/"+step["stage"]+".log"))==step["log_sha256"],
             "Accepted quotient log differs")
    qsource=(PACKAGE/q["source_file"]).read_bytes();qobject=object_bytes(q["compiled_object"])
    need(raw_sha(qsource)==q["source_sha256"] and raw_sha(qobject)==q["object_sha256"],"Accepted quotient bytes")
    qstem=BASE/Path(*q["module"].split("."))
    write_new(qstem.with_suffix(".lean"),qsource);write_new(qstem.with_suffix(".olean"),qobject)
    compiled=json.loads((PACKAGE/target["compile_receipt"]).read_text())
    data=object_bytes(target["compiled_object"]);stem=BASE/Path(*target["module"].split("."))
    need(compiled["status"]=="COMPILER_SUCCESS" and compiled["returncode"]==0 and
         compiled["module"]==target["module"] and compiled["source_sha256"]==target["source_sha256"] and
         compiled["object_sha256"]==target["object_sha256"] and compiled["object_bytes"]==len(data) and
         compiled["official_replay"] is False and compiled["old_import_build"] is False and
         compiled["harness_sha256"]==target["compile_harness_sha256"] and
         compiled["compiler_log_sha256"]==sha(PACKAGE/target["compile_log"]) and
         sha(stem.with_suffix(".lean"))==target["source_sha256"],"Valid original finite compile required")
    write_new(stem.with_suffix(".olean"),data)
    need(not stem.with_suffix(".olean").is_symlink(),"Checker discovery requires a regular target object")
    for key,name in [("compile_receipt","compile_receipt.json"),("compile_log","compiler.log")]:
        write_new(OWN/"finite_compiled_input"/name,(PACKAGE/target[key]).read_bytes())
    for name in ["primary_verification.json","compile_receipt.json","compiler.log",
                 "official/receipt.json","official/official_kernel_replay.log",
                 "official/imported_axiom_audit.log","official/AxiomAudit.lean.txt"]:
        write_new(OWN/"accepted_quotient_evidence"/name,(PACKAGE/"accepted_quotient"/name).read_bytes())
    record(OWN/"finite_saved_objects_receipt.json",{
        "status":"EXACT28_ACCEPTED_IMPORTS_AND_SAVED_FINITE_OBJECT_RESTORED",
        "protected_source_object_pairs":full_snapshot(value),"source_sha256":target["source_sha256"],
        "object_sha256":target["object_sha256"],"object_bytes":len(data),
        "compile_receipt_sha256":sha(PACKAGE/target["compile_receipt"]),
        "source_compilations":0,"official_replays":0,"ledger_writes":0})
    print("EXACT_SAVED_OBJECTS_RESTORED_NO_PROOF_EXECUTION")
if __name__=="__main__":main()

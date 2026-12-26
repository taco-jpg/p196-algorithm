from pathlib import Path
import json, hashlib, re
R=Path(__file__).resolve().parent
def sha(b): return hashlib.sha256(b).hexdigest()
def save(name, obj, sort=False):
    b=(json.dumps(obj, indent=2, sort_keys=sort)+"\n").encode()
    p=R/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
    return {"path":name,"bytes":len(b),"sha256":sha(b)}
raw=(R/"original_job_console.log").read_bytes()
assert len(raw)==96073 and sha(raw)=="37e40770652b3874c5620d0b10db446cb6075d19865fc7e4543f1ae077fc0c27"
lines=raw.decode("utf-8-sig").splitlines()
plain=[re.sub(r"^\d{4}-\d\d-\d\dT\S+\s", "", s) for s in lines]
rows=[]
for i,s in enumerate(plain):
    if s.startswith("{"):
        try: rows.append({"line":i,"value":json.loads(s)})
        except json.JSONDecodeError: pass
batch=next(r["value"] for r in rows if r["value"].get("schema")=="p196-native630-ordered-target-original/v1")
provider=next(r["value"] for r in rows if r["value"].get("schema")=="p196-original629-selected294-byte-copy-receipt/v1")
runtime=next(r["value"] for r in rows if r["value"].get("schema")=="p196-native630-runtime-restoration/v1")
preflight=next(r["value"] for r in rows if r["value"].get("schema")=="p196-native608-static-resource-preflight/v1")
bindings=[save("console_objects.json",rows),save("batch_console_summary.json",batch,True),save("preflight_receipt.json",preflight,True)]
bp=save("copy629_receipt.json",provider,True)
assert bp["sha256"]==runtime["provider_receipt_sha256"],bp
bindings += [bp,save("runtime_restore_receipt.json",runtime,True)]
initial=["module","source","source_sha256","source_snapshot","started_utc","lean_sha256","checker_sha256","steps","passed"]
step_order=["name","command","exit_code","seconds","maxrss_kib","log","log_sha256"]
direct={r["value"]["module"]:r["value"] for r in rows if r["value"].get("passed") is True and "receipt" in r["value"]}
targets=batch["completed_targets"]+[batch["active_target"]]
for n,t in enumerate(targets,1):
    old=t["original_builder_result"]
    rec={k:old[k] for k in initial}
    rec["steps"]=[{k:s[k] for k in step_order} for s in old["steps"]]
    for k in ["source_unchanged","olean_sha256"]:
        if k in old:rec[k]=old[k]
    if "axioms" in old:
        assert direct[t["module"]]["axioms"]==old["axioms"]
        rec["axioms"]=direct[t["module"]]["axioms"]
    if "axiom_audit_passed" in old:rec["axiom_audit_passed"]=old["axiom_audit_passed"]
    b=save("builder_receipts/%02d_receipt.json"%n,rec)
    assert b["sha256"]==t["original_builder_receipt"]["sha256"],b
    bindings.append(b)
failed=batch["active_target"]
start=next(r["line"] for r in rows if r["value"].get("module")==failed["module"] and r["value"].get("name")=="compile")+1
stop=next(r["line"] for r in rows if r["value"].get("schema")==batch["schema"])
text="\n".join(plain[start:stop])
expected=failed["original_builder_result"]["steps"][0]["log_sha256"]
variants=[text,text+"\n",text.rstrip("\n")+"\n"]
matches=[b.encode() for b in variants if sha(b.encode())==expected]
assert matches,{"actual_hashes":[sha(s.encode()) for s in variants],"expected":expected,"first":text[:100],"last":text[-100:]}
b=matches[0];(R/"failed_compile.log").write_bytes(b)
bindings.append({"path":"failed_compile.log","bytes":len(b),"sha256":sha(b)})
result={"status":"PASS_EXACT_CONSOLE_BYTE_RECONSTRUCTION","console_sha256":sha(raw),"original_endpoint_reads":1,"original_endpoint_permanently_closed":True,"artifact_payload_downloads":0,"receipt_provenance":"Exact bytes reconstructed from the complete original console and bound trusted builder serialization; hashes match original receipt commitments. No original artifact receipt payload was separately fetched.","successful_receipts":6,"failed_receipts":1,"bindings":bindings}
save("console_byte_reconstruction.json",result)
print(json.dumps(result))

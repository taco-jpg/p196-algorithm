#!/usr/bin/env python3
"""Reconstruct exact disabled files from the saved ledger. Never invokes a process."""
import json,sys,hashlib
from pathlib import Path
src=Path(sys.argv[1]);dst=Path(sys.argv[2]);dst.mkdir(parents=True,exist_ok=True)
ledger=json.loads((src/"EXACT_CHANGE_LEDGER.json").read_text())
raw=(src/"history/ORIGINAL_CONTROLLER.py").read_text()
for op in ledger["controller_operations"]:
 assert raw.count(op["from"])==1
 raw=raw.replace(op["from"],op["to"],1)
for op in ledger["axiom_tightening"]["changes"]:
 assert raw.count(op["from"])==1
 raw=raw.replace(op["from"],op["to"],1)
def put(name,text,expected):
 b=text.encode();actual={"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
 assert all(actual[k]==expected[k] for k in actual)
 p=dst/name
 if p.exists():assert p.read_bytes()==b
 else:p.write_bytes(b)
put("AUDIT_ONLY_V2.py",raw,ledger["controller_selected"])
put("PLAN.json",ledger["selected_plan_raw"],ledger["plan_selected"])
template=(src/"ALLOCATION_TEMPLATE_DISABLED.json").read_text()
a=json.loads(template);assert a["status"]=="PENDING_NOT_AUTHORIZED" and a["claim"] is None and a["allocation_receipt"] is None and a["independent_control_review"] is None
p=dst/"ALLOCATION_TEMPLATE_DISABLED.json"
if p.exists():assert p.read_text()==template
else:p.write_text(template)
print(json.dumps({"status":"DISABLED_FILES_RECONSTRUCTED","native_calls":0,"allocation":None,"activation":None}))

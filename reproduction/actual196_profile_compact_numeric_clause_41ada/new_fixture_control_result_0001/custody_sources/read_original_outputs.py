import base64, hashlib, json
from pathlib import Path
base=Path("/tmp/p196_new_numeric_fixture_controls_7aa4be6c_0001")
names=["evidence/execution_started.json","evidence/process_started.json","evidence/receipt.json",
       "evidence/stdout.json","evidence/stderr.log","input_staging.json",
       "staging_transport_incident.json","run_once.py"]
files=[]
total=0
for name in names:
    p=base/name
    if not p.is_file() or p.is_symlink() or p.stat().st_size>2*1024*1024:
        raise ValueError("Bounded original custody path differs")
    raw=p.read_bytes()
    total+=len(raw)
    if total>16*1024*1024:
        raise ValueError("Bounded original custody total exceeded")
    files.append({"path":name,"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
                  "encoding":"base64","data":base64.b64encode(raw).decode("ascii")})
receipt={"schema":"p196-new-numeric-fixture-control-original-byte-custody-v1",
         "status":"ORIGINAL_FILES_READ_ONCE_AFTER_TERMINAL",
         "base":str(base),"files":[{k:v for k,v in r.items() if k!="data"} for r in files],
         "total_bytes":total,"original_control_invocations":1,
         "control_reruns":0,"subject_imports_by_reader":0,"archive_reads":0}
target=base/"evidence/custody_manifest.json"
with target.open("x",encoding="utf-8") as f:
    json.dump(receipt,f,indent=2,sort_keys=True);f.write("\n")
raw=target.read_bytes()
files.append({"path":"evidence/custody_manifest.json","bytes":len(raw),
              "sha256":hashlib.sha256(raw).hexdigest(),"encoding":"base64",
              "data":base64.b64encode(raw).decode("ascii")})
print(json.dumps({"schema":"p196-fresh-fixture-original-custody-transport-v1","files":files}))

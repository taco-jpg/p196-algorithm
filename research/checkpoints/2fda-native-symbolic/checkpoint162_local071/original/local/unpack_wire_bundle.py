#!/usr/bin/env python3
from pathlib import Path
import sys,json,hashlib
ROOT=Path(__file__).resolve().parent
CACHE=ROOT/"run/p196-2fda-native162/wire"
def pin(b):
 return {"blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"sha256":hashlib.sha256(b).hexdigest(),"bytes":len(b)}
p=Path(sys.argv[1]);raw=p.read_bytes();bundle=json.loads(raw)
CACHE.mkdir(parents=True,exist_ok=True)
reportpath=ROOT/"wire-transfer.json"
report=json.loads(reportpath.read_bytes()) if reportpath.exists() else {"schema":"p196.local071.connected-original-wire-transfer.v1","files":{},"batches":[],"native_calls":0,"codec_calls":0}
for row in bundle["entries"]:
 b=row["content"].encode();assert pin(b)==row["pin"]
 dest=CACHE/row["pin"]["blob"]
 if dest.exists():assert dest.read_bytes()==b
 else:
  with dest.open("xb") as f:f.write(b)
  dest.chmod(0o444)
 report["files"][row["pin"]["blob"]]=row["pin"]
bp=pin(raw)
if not any(x["blob"]==bp["blob"] for x in report["batches"]):report["batches"].append(bp)
tmp=reportpath.with_suffix(".tmp");tmp.write_text(json.dumps(report,indent=2)+"\n");tmp.replace(reportpath)
print(json.dumps({"status":"EXACT_STAGED","batch":bp,"count":len(bundle["entries"]),"bytes":sum(x["pin"]["bytes"] for x in bundle["entries"]),"total_files":len(report["files"]),"total_bytes":sum(x["bytes"] for x in report["files"].values())}))

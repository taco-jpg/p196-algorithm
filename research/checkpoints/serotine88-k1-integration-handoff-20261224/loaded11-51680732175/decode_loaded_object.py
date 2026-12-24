"""Restore the exact archived object without invoking Lean or a checker."""
from pathlib import Path
import argparse,base64,gzip,hashlib,json
ROOT=Path(__file__).resolve().parent
EXPECTED="1e068726f8aaf3008fd52760ba5933c0e914a2109ccfb6683afad5fe3f99849c"
def h(b):return hashlib.sha256(b).hexdigest()
def main():
 p=argparse.ArgumentParser(description=__doc__)
 p.add_argument("--verify-only",action="store_true")
 p.add_argument("--output-root",type=Path)
 a=p.parse_args()
 m=json.loads((ROOT/"OBJECT_TRANSPORT.json").read_bytes())
 assert m["module"]=="P196.K1WindowRetention.LoadedTables"
 assert m["object"]["sha256"]==EXPECTED
 raw=(ROOT/"objects/LoadedTables.olean.gz.base64").read_bytes()
 assert len(raw)==m["encoded"]["bytes"] and h(raw)==m["encoded"]["sha256"]
 assert raw.endswith(b"\n") and b"\n" not in raw[:-1]
 packed=base64.b64decode(raw[:-1],validate=True)
 assert len(packed)==m["compressed"]["bytes"] and h(packed)==m["compressed"]["sha256"]
 obj=gzip.decompress(packed)
 assert len(obj)==m["object"]["bytes"]==488816 and h(obj)==EXPECTED
 out={"status":"LOSSLESS_TRANSPORT_VERIFIED","object_bytes":len(obj),"object_sha256":h(obj),"native_verification_performed":False,"output_written":False}
 if not a.verify_only:
  if a.output_root is None:p.error("--output-root is required unless --verify-only is selected")
  q=a.output_root/"P196/K1WindowRetention/LoadedTables.olean"
  if q.exists() and q.read_bytes()!=obj:raise SystemExit("Refusing to overwrite a different existing object")
  q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(obj)
  out.update(output_written=True,output=str(q))
 print(json.dumps(out,indent=2))
if __name__=="__main__":main()


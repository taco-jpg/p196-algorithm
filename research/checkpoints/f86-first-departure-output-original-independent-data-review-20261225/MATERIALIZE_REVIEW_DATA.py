#!/usr/bin/env python3
"""Materialize only exact review DATA transports; no network/project execution."""
import base64,gzip,hashlib,json,sys
from pathlib import Path,PurePosixPath
def pin(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob_sha1":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def safe(name):return isinstance(name,str) and bool(name) and str(PurePosixPath(name))==name and not name.startswith("/") and all(p not in ("",".","..") and "TRANSFER_PRIVATE" not in p.upper() for p in name.split("/")) and "\\" not in name and ":" not in name
def main():
 if len(sys.argv)!=3:raise SystemExit("usage: MATERIALIZE_REVIEW_DATA.py REVIEW_PACKET NEW_OUTPUT_DIR")
 src,out=map(Path,sys.argv[1:]);manifest=json.loads((src/"TRANSPORT_MANIFEST.json").read_bytes())
 decoded={}
 for r in manifest["transports"]:
  assert safe(r["file"]) and safe(r["decoded_name"])
  b=(src/r["file"]).read_bytes();assert pin(b)==r["carrier"] and b.endswith(b"\n") and b.count(b"\n")==1
  z=base64.b64decode(b[:-1],validate=True);assert base64.b64encode(z)+b"\n"==b and pin(z)==r["compressed"]
  assert r["decoded"]["bytes"]<=16777216
  d=gzip.decompress(z);assert pin(d)==r["decoded"]
  assert r["decoded_name"] not in decoded;decoded[r["decoded_name"]]=d
 ctx=json.loads(decoded["REVIEW_CONTEXT.json"]);assert ctx["schema"]==1 and len(ctx["files"])==19
 names=set()
 for r in ctx["files"]:
  assert safe(r["path"]) and r["path"] not in names;names.add(r["path"])
  assert pin(r["content"].encode())=={k:r[k] for k in ("bytes","sha256","git_blob_sha1")}
 out.mkdir(parents=True,exist_ok=False)
 for name,b in decoded.items():
  p=out/"decoded"/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
 for r in ctx["files"]:
  p=out/"context"/r["path"];p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(r["content"].encode())
 print(json.dumps({"status":"PASS_EXACT_REVIEW_DATA_MATERIALIZATION","context_files":19,"decoded_transports":len(decoded)}))
if __name__=="__main__":main()

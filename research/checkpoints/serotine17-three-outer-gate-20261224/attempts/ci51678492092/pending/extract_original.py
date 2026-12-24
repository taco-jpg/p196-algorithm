#!/usr/bin/env python3
"""Preserve original remote artifact members and bind every original byte; no native commands."""
from pathlib import Path
import argparse,hashlib,io,json,zipfile

def sha(b):return hashlib.sha256(b).hexdigest()
def main():
 ap=argparse.ArgumentParser();ap.add_argument("--artifact",type=Path,required=True);ap.add_argument("--output",type=Path,required=True);a=ap.parse_args()
 raw=a.artifact.read_bytes();z=zipfile.ZipFile(io.BytesIO(raw));assert z.testzip() is None
 a.output.mkdir(parents=True,exist_ok=True)
 manifest={};selected={};root="r17-three-outer-run/";packet="research/checkpoints/serotine17-three-outer-gate-20261224/"
 for n in z.namelist():
  b=z.read(n);manifest[n]={"bytes":len(b),"sha256":sha(b)}
  marker=None;relative=None
  if root in n:
   tail=n.split(root,1)[1]
   if tail in ["control.json","before.json","after.json","preparation.json","runtime-hydration.json","result.json","runtime-control-before.json","runtime-control-after.json"]:
    relative="work-evidence/"+tail
   elif tail.startswith("modules/00-OuterThreeBound/") and tail.endswith((".json",".log")):
    relative=tail
  elif packet in n:
   tail=n.split(packet,1)[1]
   if tail in ["control.json","sources/OuterThreeBound.lean.txt","audits/OuterThreeBound.lean.txt","review-r10-remaining-controller.md","review-r10-remaining-controller.json"]:
    relative="frozen-packet/"+tail
  if relative:
   assert relative not in selected,relative
   p=a.output/relative;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
   selected[relative]={"bytes":len(b),"sha256":sha(b),"text":b.decode()}
 receipt={"status":"ORIGINAL_ARTIFACT_BYTES_AND_CRC_BOUND","original_bytes":len(raw),"original_sha256":sha(raw),"archive_members":len(manifest),"member_hashes":manifest,"native_commands":0}
 (a.output/"original-members.json").write_text(json.dumps(receipt,indent=2,sort_keys=True)+"\n")
 print(json.dumps({"path":str(a.output),"archive_bytes":len(raw),"archive_sha256":sha(raw),"archive_members":len(manifest),"selected":selected,"native_commands":0}))
if __name__=="__main__":main()

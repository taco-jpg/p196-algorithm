#!/usr/bin/env python3
"""Restore exact saved Lean objects without compilation or replay."""
from pathlib import Path
import hashlib,json,sys,zipfile
def pin(b):return dict(blob=hashlib.sha1(b"blob "+str(len(b)).encode()+bytes([0])+b).hexdigest(),sha256=hashlib.sha256(b).hexdigest(),bytes=len(b))
def safe(n):
 p=Path(n);assert not p.is_absolute() and ".." not in p.parts
 return p
delta,base,target=map(Path,sys.argv[1:4])
with zipfile.ZipFile(delta) as dz:
 m=json.loads(dz.read("MANIFEST.json"));assert pin(base.read_bytes())==m["base_pin"]
 for n,want in m["files"].items():safe(n);assert pin(dz.read(n))==want,n
 with zipfile.ZipFile(base) as bz:
  assert pin(bz.read("MANIFEST.json"))==m["base_manifest"]
  for label,rows in m["closures"].items():
   safe(label)
   for r in rows:
    rel=safe(r["module"].replace(".","/"))
    for kind,folder,suffix in [("source","sources",".lean"),("object","lib",".olean")]:
     want=r[kind];member=folder+"/"+want["blob"]+suffix
     archive=bz if r["storage"][kind]=="base" else dz
     b=archive.read(member);assert pin(b)==want,member
     p=target/label/folder/rel.with_suffix(suffix)
     p.parent.mkdir(parents=True,exist_ok=True)
     if p.exists():assert p.read_bytes()==b,"Refuse to overwrite differing file: "+str(p)
     else:p.write_bytes(b)
     if kind=="object":p.chmod(0o444)
print(json.dumps({"status":"EXACT_BYTES_RESTORED","closures":len(m["closures"]),"native_invocations":0,"object_codecs":0,"actual196_resolved":False}))


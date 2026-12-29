#!/usr/bin/env python3
"""Restore exact saved CP158 closures without compiler, replay, or object codec."""
from pathlib import Path
import hashlib,json,sys,zipfile
def pin(b):
    return dict(blob=hashlib.sha1(b"blob "+str(len(b)).encode()+bytes([0])+b).hexdigest(),sha256=hashlib.sha256(b).hexdigest(),bytes=len(b))
def safe(name):
    p=Path(name)
    assert not p.is_absolute() and ".." not in p.parts,name
    return p
current_path,previous_path,base_path,target=map(Path,sys.argv[1:5])
assert not target.exists(),"Use a fresh target directory"
with zipfile.ZipFile(current_path) as current,zipfile.ZipFile(previous_path) as previous,zipfile.ZipFile(base_path) as base:
    m=json.loads(current.read("MANIFEST.json"))
    assert pin(previous_path.read_bytes())==m["parents"]["cp156_cp157"]["pin"]
    assert pin(base_path.read_bytes())==m["parents"]["base"]["pin"]
    assert pin(previous.read("MANIFEST.json"))==m["parents"]["cp156_cp157"]["manifest"]
    assert pin(base.read("MANIFEST.json"))==m["parents"]["base"]["manifest"]
    for name,want in m["files"].items():
        safe(name)
        assert pin(current.read(name))==want,name
    archives={"base":base,"cp156_cp157":previous,"cp158":current}
    target.mkdir(parents=True,exist_ok=False)
    roles=0
    for label,rows in m["closures"].items():
        safe(label)
        for row in rows:
            rel=safe(row["module"].replace(".","/"))
            for kind,folder,suffix in [("source","sources",".lean"),("object","lib",".olean")]:
                want=row[kind];member=folder+"/"+want["blob"]+suffix
                b=archives[row["storage"][kind]].read(member)
                assert pin(b)==want,member
                p=target/label/folder/rel.with_suffix(suffix)
                p.parent.mkdir(parents=True,exist_ok=True)
                with p.open("xb") as stream:stream.write(b)
                p.chmod(0o444)
            roles+=1
    receipt=dict(status="EXACT_BYTES_RESTORED",closures=len(m["closures"]),module_roles=roles,
                 native_invocations=0,object_codecs=0,actual196_resolved=False)
    (target/"RESTORATION.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt))


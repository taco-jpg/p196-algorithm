#!/usr/bin/env python3
"""Restore exact CP160 closures from saved raw archives without proof or codec."""
from pathlib import Path
from contextlib import ExitStack
import hashlib,json,sys,zipfile
def pin(b):
    return dict(blob=hashlib.sha1(b"blob "+str(len(b)).encode()+bytes([0])+b).hexdigest(),sha256=hashlib.sha256(b).hexdigest(),bytes=len(b))
def safe(name):
    p=Path(name);assert not p.is_absolute() and ".." not in p.parts,name
    return p
assert len(sys.argv)==7,"CURRENT.zip CP159.zip CP158.zip CP156_CP157.zip BASE.zip FRESH_TARGET"
current_path,cp159_path,cp158_path,previous_path,base_path,target=map(Path,sys.argv[1:])
assert not target.exists(),"Use a fresh target directory"
with ExitStack() as stack:
    paths={"cp160":current_path,"cp159":cp159_path,"cp158":cp158_path,"cp156_cp157":previous_path,"base":base_path}
    archives={k:stack.enter_context(zipfile.ZipFile(p)) for k,p in paths.items()}
    current=archives["cp160"];m=json.loads(current.read("MANIFEST.json"))
    for key,want in m["parents"].items():
        assert pin(paths[key].read_bytes())==want["pin"],key
        assert pin(archives[key].read("MANIFEST.json"))==want["manifest"],key
    for name,want in m["files"].items():
        safe(name);assert pin(current.read(name))==want,name
    target.mkdir(parents=True,exist_ok=False);roles=0
    for label,rows in m["closures"].items():
        safe(label)
        for row in rows:
            rel=safe(row["module"].replace(".","/"))
            for kind,folder,suffix in [("source","sources",".lean"),("object","lib",".olean")]:
                want=row[kind];member=folder+"/"+want["blob"]+suffix
                b=archives[row["storage"][kind]].read(member);assert pin(b)==want,member
                p=target/label/folder/rel.with_suffix(suffix);p.parent.mkdir(parents=True,exist_ok=True)
                with p.open("xb") as stream:stream.write(b)
                p.chmod(0o444)
            roles+=1
    receipt=dict(status="EXACT_BYTES_RESTORED",closures=len(m["closures"]),module_roles=roles,native_invocations=0,object_codecs=0,actual196_resolved=False)
    (target/"RESTORATION.json").write_text(json.dumps(receipt,indent=2)+"\n");print(json.dumps(receipt))


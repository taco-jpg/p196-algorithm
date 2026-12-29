#!/usr/bin/env python3
"""Save exact raw CP159 proof objects and complete evidence without rerunning proofs."""
from pathlib import Path
import hashlib,json,stat,zipfile

def pin(b):
    return dict(blob=hashlib.sha1(b"blob "+str(len(b)).encode()+bytes([0])+b).hexdigest(),sha256=hashlib.sha256(b).hexdigest(),bytes=len(b))
def data(v):return (json.dumps(v,ensure_ascii=False,indent=2)+"\n").encode()
def stable(p):
    a=p.stat();b=p.read_bytes();z=p.stat()
    assert (a.st_size,a.st_mtime_ns,a.st_ino)==(z.st_size,z.st_mtime_ns,z.st_ino),str(p)
    return b,dict(path=str(p),mode=stat.S_IMODE(a.st_mode),st_nlink=a.st_nlink,stable=True)
root=Path(__file__).parent
cfg=json.loads((root/"configuration-frozen.json").read_text())
target=Path(cfg["target"]);assert not target.exists(),"Never overwrite an earlier archive"
ancestors={}
for key,a in cfg["ancestors"].items():
    path=Path(a["path"]);assert pin(path.read_bytes())==a["pin"],key
    with zipfile.ZipFile(path) as z:
        m=z.read("MANIFEST.json");assert pin(m)==a["manifest"],key
        ancestors[key]=json.loads(m)
old=ancestors["cp158"];closures=json.loads(json.dumps(old["closures"]))
known={}
for lane in closures.values():
    for row in lane:
        if row["module"] in known:
            assert all(known[row["module"]][k]==row[k] for k in ["source","object"]),row["module"]
        else:known[row["module"]]=row
for lane,wanted in cfg["new_closure_lanes"].items():
    assert lane not in closures,lane
    closures[lane]=[]
    for row in wanted:
        prior=known[row["module"]]
        assert all(prior[k]==row[k] for k in ["source","object"]),row["module"]
        closures[lane].append(json.loads(json.dumps(prior)))
payloads={};physical=[];observed={}
def add(name,b):
    p=Path(name);assert not p.is_absolute() and ".." not in p.parts,name
    if name in payloads:assert payloads[name]==b,name
    else:payloads[name]=b
for row in cfg["new_pairs"]:
    assert all(x["module"]!=row["module"] for x in closures[row["lane"]])
    record={k:row[k] for k in ["module","source","object"]}
    record["storage"]={"source":"cp159","object":"cp159"}
    for kind,folder,suffix in [("source","sources",".lean"),("object","lib",".olean")]:
        b,props=stable(Path(row[kind+"_path"]));assert pin(b)==row[kind],row["module"]
        add(folder+"/"+row[kind]["blob"]+suffix,b)
        physical.append(dict(module=row["module"],kind=kind,pin=row[kind],**props))
    closures[row["lane"]].append(record)
for name,item in cfg["metadata"].items():
    b=item["body"].encode();assert pin(b)==item["pin"],name;add("metadata/"+name,b)
for item in cfg["immutable_directories"]:
    p=Path(item["path"]);assert p.is_dir(),str(p)
    for file in sorted(p.rglob("*")):
        if not file.is_file() or file.suffix==".olean":continue
        b,props=stable(file);name="evidence/"+item["label"]+"/"+file.relative_to(p).as_posix()
        add(name,b);observed[name]=dict(pin=pin(b),**props)
for item in cfg["immutable_files"]:
    b,props=stable(Path(item["path"]))
    if "pin" in item:assert pin(b)==item["pin"],item["label"]
    name="metadata/"+item["label"];add(name,b);observed[name]=dict(pin=pin(b),**props)
add("metadata/previous-cp158-manifest.json",data(old))
add("metadata/physical-new-pairs.json",data(physical))
add("metadata/evidence-snapshot-bindings.json",data(observed))
add("metadata/build-configuration.json",(root/"configuration-frozen.json").read_bytes())
add("build.py",Path(__file__).read_bytes());add("restore.py",(root/"restore.py").read_bytes())
readme="""# CP159 exact raw runtime increment

This is an additive recovery archive. It adds five exact kernel-checked proof
objects. CP159 contains Construction TenThreeSixteen17, Cap SixteenNine16,
and the generic fourth-coefficient counterexample7. The two later CP160 pairs
are Orbit EighteenNongrowing4 and Root ForwardSetDiagnostics4. Later results
are separate from the CP159 publication count. Generic and diagnostic results
receive zero actual196 resolution credit. Peer status is recorded explicitly
in each included packet; raw object preservation does not imply peer completion.

Supply these three unchanged parent archives in the stated order:
P196_2fda_Runtime_CP158_LIVE80.zip
P196_2fda_Runtime_CP156_CP157_Increment.zip
P196_2fda_Runtime_CP155_LIVE75.zip

python restore.py CURRENT.zip CP158.zip CP156_CP157.zip BASE.zip FRESH_TARGET

All raw objects are ZIP_STORED. Building or restoring this archive invokes
no Lean compiler, proof replay, opaque transport encoding or decoding.
The fresh target receives six exact source/object closures, including the
new generic-counterexample and finite-diagnostic lanes. Existing archives and objects are unchanged.
Decimal196 and the global first-hit k1 obstruction remain open.
"""
add("README.md",readme.encode())
parents={key:{k:v for k,v in a.items() if k!="path"} for key,a in cfg["ancestors"].items()}
manifest=dict(schema="p196.raw-runtime-increment.cp159.v1",parents=parents,
 files={k:pin(v) for k,v in sorted(payloads.items())},closures=closures,
 counts=dict(payload_files=len(payloads),new_pairs=len(cfg["new_pairs"]),new_raw_objects=len(cfg["new_pairs"]),
 module_roles=sum(map(len,closures.values())),closure_sizes={k:len(v) for k,v in closures.items()}),
 scope=cfg["scope"],native_proof_invocations=0,object_codec_invocations=0,actual196_resolved=False)
mb=data(manifest);(root/"MANIFEST.json").write_bytes(mb)
with zipfile.ZipFile(target,"x",compression=zipfile.ZIP_STORED,allowZip64=True) as z:
    for name,b in sorted(payloads.items()):z.writestr(name,b)
    z.writestr("MANIFEST.json",mb)
with zipfile.ZipFile(target) as z:
    assert z.testzip() is None
    for name,want in manifest["files"].items():assert pin(z.read(name))==want,name
    assert z.read("MANIFEST.json")==mb
receipt=dict(schema="p196.raw-runtime-increment.cp159.build-receipt.v1",status="EXACT_RAW_ARCHIVE_VERIFIED",
 path=str(target),pin=pin(target.read_bytes()),manifest=pin(mb),counts=manifest["counts"],
 zip_members=len(payloads)+1,raw_object_compression="ZIP_STORED",crc_verified=True,
 native_proof_invocations=0,object_codec_invocations=0,actual196_resolved=False)
(root/"build-receipt.json").write_bytes(data(receipt));print(json.dumps(receipt))


#!/usr/bin/env python3
"""Create a raw additive recovery checkpoint with unchanged accepted objects."""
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
base=Path(cfg["base_path"]);previous=Path(cfg["previous_path"])
assert pin(base.read_bytes())==cfg["base_pin"]
assert pin(previous.read_bytes())==cfg["previous_pin"]
with zipfile.ZipFile(previous) as z:
    previous_manifest=z.read("MANIFEST.json")
    assert pin(previous_manifest)==cfg["previous_manifest"]
    old=json.loads(previous_manifest)
closures=json.loads(json.dumps(old["closures"]))
for rows in closures.values():
    for row in rows:
        row["storage"]={k:("cp156_cp157" if v=="increment" else v) for k,v in row["storage"].items()}
payloads={};physical=[];observed={}
def add(name,b):
    p=Path(name);assert not p.is_absolute() and ".." not in p.parts,name
    if name in payloads:assert payloads[name]==b,name
    else:payloads[name]=b
for row in cfg["new_pairs"]:
    assert all(x["module"]!=row["module"] for x in closures[row["lane"]])
    record={k:row[k] for k in ["module","source","object"]}
    record["storage"]={"source":"cp158","object":"cp158"}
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
        b,props=stable(file);name="native/"+item["label"]+"/"+file.relative_to(p).as_posix()
        add(name,b);observed[name]=dict(pin=pin(b),**props)
for item in cfg["immutable_files"]:
    b,props=stable(Path(item["path"]))
    if "pin" in item:assert pin(b)==item["pin"],item["label"]
    name="metadata/"+item["label"];add(name,b);observed[name]=dict(pin=pin(b),**props)
add("metadata/previous-increment-original.json",previous_manifest)
add("metadata/physical-new-pairs.json",data(physical))
add("metadata/native-snapshot-bindings.json",data(observed))
add("metadata/build-configuration.json",(root/"configuration-frozen.json").read_bytes())
add("build.py",Path(__file__).read_bytes())
add("restore.py",(root/"restore.py").read_bytes())
readme="""# CP158 exact raw runtime increment

Use this archive together with P196_2fda_Runtime_CP155_LIVE75.zip and
P196_2fda_Runtime_CP156_CP157_Increment.zip. The parent identities are in
MANIFEST.json. All raw Lean objects are ZIP_STORED; no accepted proof was
recompiled, replayed, or newly transport-encoded for this checkpoint.

This increment adds the accepted CP157 NineSixteenRestriction18 and
GrowingWindows9 pairs, plus the CP158 FiveNineEleven15, NineSixteenContinuation22,
and NineEighteen10 pairs. CP158 complete current-source peers were pending at
the LIVE80 boundary; subsequent exact peer/index additions are separate Git
evidence. The original CP157 hosted publication artifact and final receipt
are included. Old interrupted Cap002 and Construction020/014 remain UNKNOWN.

To restore in a fresh directory:
python restore.py CURRENT.zip PREVIOUS_INCREMENT.zip BASE.zip FRESH_TARGET

Four resulting closures retain all previous parents and all five new pairs.
No compiler, proof replay, or object codec is run by restore.py.
Decimal196 and the global first-hit k1 case remain open.
"""
add("README.md",readme.encode())
manifest=dict(schema="p196.raw-runtime-increment.cp158.v1",parents={
 "base":dict(pin=cfg["base_pin"],manifest=old["base_manifest"],library=cfg["base_library"]),
 "cp156_cp157":dict(pin=cfg["previous_pin"],manifest=cfg["previous_manifest"],library=cfg["previous_library"])},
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
receipt=dict(schema="p196.raw-runtime-increment.cp158.build-receipt.v1",status="EXACT_RAW_ARCHIVE_VERIFIED",
 path=str(target),pin=pin(target.read_bytes()),manifest=pin(mb),counts=manifest["counts"],
 zip_members=len(payloads)+1,raw_object_compression="ZIP_STORED",crc_verified=True,
 native_proof_invocations=0,object_codec_invocations=0,actual196_resolved=False)
(root/"build-receipt.json").write_bytes(data(receipt));print(json.dumps(receipt))


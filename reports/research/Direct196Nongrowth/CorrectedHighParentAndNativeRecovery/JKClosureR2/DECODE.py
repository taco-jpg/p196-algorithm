#!/usr/bin/env python3
import base64,hashlib,io,json,pathlib,sys,tarfile
root=pathlib.Path(__file__).resolve().parent
manifest=json.loads((root/"CUSTODY_MANIFEST.json").read_text())
def check(b,p):
    assert len(b)==p["bytes"]
    assert hashlib.sha256(b).hexdigest()==p["sha256"]
    assert hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==p["git_blob_identity"]
encoded=b""
for p in manifest["encoded_parts"]:
    b=(root/p["path"]).read_bytes();check(b,p);encoded+=b
archive=base64.b64decode(encoded,validate=True);check(archive,manifest["archive"])
members={}
with tarfile.open(fileobj=io.BytesIO(archive),mode="r:gz") as tf:
    allm=tf.getmembers();assert len(allm)==len(manifest["members"])
    for m in allm:
        p=pathlib.PurePosixPath(m.name)
        assert m.isfile() and not p.is_absolute() and ".." not in p.parts
        assert m.name not in members
        f=tf.extractfile(m);assert f is not None;members[m.name]=f.read()
for p in manifest["members"]:check(members[p["path"]],p)
dest=pathlib.Path(sys.argv[1]).resolve() if len(sys.argv)>1 else root/"decoded"
assert not dest.exists(),"Use a fresh destination"
dest.mkdir(parents=True)
for name,b in members.items():
    p=dest/name;p.parent.mkdir(parents=True,exist_ok=True)
    with p.open("xb") as f:f.write(b)
print(json.dumps({"status":"EXACT_CUSTODY_RECONSTRUCTED","members":len(members),"destination":str(dest),"native_execution":0}))

"""Restore the exact accepted four-module snapshot; no compiler is invoked."""
from pathlib import Path
import argparse,base64,gzip,hashlib,json,shutil
parser=argparse.ArgumentParser()
parser.add_argument("--dest",required=True)
args=parser.parse_args()
pack=Path(__file__).resolve().parents[1]
dest=Path(args.dest)
if dest.exists():
    raise SystemExit("Destination must be absent; existing work is never overwritten.")
manifest=json.loads((pack/"objects/manifest.json").read_text())
prepared=[]
for record in manifest.values():
    source=(pack/record["source_path"]).read_bytes()
    encoded=(pack/record["object_path"]).read_bytes()
    assert hashlib.sha256(source).hexdigest()==record["source_sha256"]
    assert hashlib.sha256(encoded).hexdigest()==record["encoding_sha256"]
    assert len(encoded)==record["encoding_bytes"]
    obj=gzip.decompress(base64.b64decode(encoded,validate=False))
    assert hashlib.sha256(obj).hexdigest()==record["object_sha256"]
    assert len(obj)==record["object_bytes"]
    prepared.append((Path(*record["module"].split(".")),source,obj))
dest.mkdir(parents=True)
for rel,source,obj in prepared:
    target=dest/rel
    target.parent.mkdir(parents=True,exist_ok=True)
    target.with_suffix(".lean").write_bytes(source)
    target.with_suffix(".olean").write_bytes(obj)
(dest/"evidence").mkdir()
shutil.copyfile(pack/"reproduction/run_new_targets.py",dest/"run_new_targets.py")
shutil.copyfile(pack/"reproduction/original_d13_gate.py",dest/"evidence/original_d13_gate.py")
print(json.dumps({"status":"exact accepted snapshot restored","modules":len(prepared),"destination":str(dest.resolve()),"compilation_performed":False}))

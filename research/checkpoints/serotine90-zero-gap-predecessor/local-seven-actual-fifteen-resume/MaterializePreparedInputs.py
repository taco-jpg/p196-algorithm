#!/usr/bin/env python3
"""Materialize only frozen prepared UTF8 inputs. No controller/native execution."""
import hashlib,json,pathlib,sys
d=json.loads(pathlib.Path(sys.argv[1]).read_text())
root=pathlib.Path(d["local_prepared_root"])
def identity(b):
    return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
rows=[]
items=[("LocalSevenActualFifteenResumeNative.py",d["selected"]["runner_text"],d["selected"]["runner"]),
       ("manifest.json",d["selected"]["manifest_text"],d["selected"]["manifest"]),
       ("InputBlobCacheIndex.json",d["selected"]["cache_text"],d["selected"]["cache"])]
items += [("blob-cache/"+x["filename"],x["body"],x) for x in d["cache_inputs"]]
for relative,text,pin in items:
    data=text.encode()
    seen=identity(data)
    assert all(seen[k]==pin[k] for k in ("bytes","sha256","git_blob")),relative
    path=root/relative
    path.parent.mkdir(parents=True,exist_ok=True)
    if path.is_symlink(): raise RuntimeError("Prepared file is a symlink: "+str(path))
    if path.exists():
        if path.read_bytes()!=data: raise RuntimeError("Refusing to overwrite: "+str(path))
    else:
        with path.open("xb") as f: f.write(data)
    path.chmod(0o444)
    assert identity(path.read_bytes())==seen
    rows.append({"relative":relative,"path":str(path),"identity":seen})
assert len(rows)==21
assert not (root/"RootActivation.json").exists()
out={"schema":"p196.local-seven-prepared-utf8.v1","status":"PREPARED_NOT_EXECUTED",
     "root":str(root),"file_count":len(rows),"files":rows,
     "accepted_raw_copies":0,"controller_execution":0,"native_execution":0,
     "activation_created":False}
pathlib.Path(sys.argv[2]).write_text(json.dumps(out,indent=2,sort_keys=True)+"\n")
print(json.dumps({"status":out["status"],"file_count":len(rows),"root":str(root)}))

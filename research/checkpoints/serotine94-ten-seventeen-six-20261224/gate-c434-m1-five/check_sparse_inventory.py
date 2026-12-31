#!/usr/bin/env python3
"""Verify exact sparse materialization before the unchanged acceptance scan."""
import hashlib,json,os,pathlib,re,subprocess,sys
assert __debug__
ROOT=pathlib.Path(os.environ["GITHUB_WORKSPACE"]).resolve()
EVIDENCE="research/checkpoints/serotine94-ten-seventeen-six-20261224/evidence"

def relative(value):
    assert isinstance(value,str) and re.fullmatch(r"[A-Za-z0-9._/-]+",value),value
    assert not value.startswith("/") and all(x not in ("",".","..") for x in value.split("/")),value
    return pathlib.PurePosixPath(value)

def identity(data):
    return {"blob":hashlib.sha1(b"blob "+str(len(data)).encode("ascii")+b"\0"+data).hexdigest(),
            "bytes":len(data),"sha256":hashlib.sha256(data).hexdigest()}

def exact(row):
    path=ROOT/relative(row["path"])
    assert path.is_file() and not path.is_symlink(),row["path"]
    assert path.resolve().is_relative_to(ROOT),row["path"]
    data=path.read_bytes();actual=identity(data)
    assert actual["blob"]==row["blob"] and actual["bytes"]==row["bytes"],row["path"]
    if "sha256" in row:assert actual["sha256"]==row["sha256"],row["path"]
    return data

assert len(sys.argv)==2
manifest_path=relative(sys.argv[1]).as_posix()
manifest=json.loads((ROOT/manifest_path).read_bytes())
inventory_pin=manifest["sparse_checkout_inventory"]
inventory=json.loads(exact(inventory_pin))
assert inventory["schema"]=="P196_EXACT_SPARSE_CHECKOUT_INVENTORY_V1"
assert inventory["manifest_path"]==manifest_path
assert inventory["acceptance_prefix"]==EVIDENCE
runtime_paths=[row["path"] for row in manifest["files"]]
assert len(runtime_paths)==len(set(runtime_paths))
assert inventory["runtime_paths"]==sorted(runtime_paths)
assert inventory_pin in manifest["files"]
expected_acceptances=inventory["acceptance_files"]
assert [row["path"] for row in expected_acceptances]==sorted({row["path"] for row in expected_acceptances})
for row in expected_acceptances:
    path=relative(row["path"])
    assert path.as_posix().startswith(EVIDENCE+"/")
    assert path.name.startswith("acceptance") and path.name.endswith(".json")
tree_raw=subprocess.check_output(["git","ls-tree","-r","-z","--full-tree","HEAD","--",EVIDENCE],cwd=ROOT)
tracked=[]
for entry in tree_raw.split(b"\0"):
    if not entry:continue
    meta,name=entry.split(b"\t",1);mode,kind,oid=meta.decode("ascii").split()
    path=name.decode("utf-8");base=pathlib.PurePosixPath(path).name
    if base.startswith("acceptance") and base.endswith(".json"):
        assert mode=="100644" and kind=="blob",path
        tracked.append({"path":path,"blob":oid})
assert sorted(tracked,key=lambda row:row["path"])==[
    {"path":row["path"],"blob":row["blob"]} for row in expected_acceptances
],"The complete published acceptance inventory changed; rebind before any proof invocation"
physical=sorted(path.relative_to(ROOT).as_posix() for path in (ROOT/EVIDENCE).rglob("acceptance*.json"))
assert physical==[row["path"] for row in expected_acceptances],"Sparse checkout omitted or added acceptance files"
required={}
groups=(manifest["files"],inventory["archive_inputs"],expected_acceptances,inventory["administrative_files"])
for rows in groups:
    for row in rows:
        relative(row["path"])
        old=required.get(row["path"])
        if old is not None:
            assert old["blob"]==row["blob"] and old["bytes"]==row["bytes"],row["path"]
            if "sha256" in old and "sha256" in row:assert old["sha256"]==row["sha256"],row["path"]
        required[row["path"]]=row if old is None or "sha256" in row else old
checkout_paths=sorted(set(required)|{manifest_path,relative(inventory["workflow_path"]).as_posix()})
assert inventory["checkout_paths"]==checkout_paths
verified={}
for path,row in sorted(required.items()):
    verified[path]=identity(exact(row))
out=pathlib.Path(os.environ["RUNNER_TEMP"])/"r94-evidence"
out.mkdir(parents=True,exist_ok=True)
record={"status":"passed","source_commit":os.environ["GITHUB_SHA"],
        "inventory":inventory_pin,"snapshot":inventory["snapshot"],
        "runtime_files":len(runtime_paths),"published_acceptance_files":len(expected_acceptances),
        "required_materialized_files":len(required),"checkout_path_count":len(checkout_paths),
        "required_materialized_bytes":sum(row["bytes"] for row in verified.values()),
        "verified_files":verified,"proof_processes":0,"accepted_provider_rebuilds":0,
        "accepted_provider_replays":0,
        "scope":"Exact materialization and complete published acceptance visibility; the existing fresh acceptance scan remains required."}
(out/"sparse-checkout-inventory.json").write_text(json.dumps(record,indent=2,sort_keys=True)+"\n")
print(json.dumps({key:record[key] for key in ("status","runtime_files","published_acceptance_files","required_materialized_files","checkout_path_count","required_materialized_bytes","proof_processes")}),flush=True)

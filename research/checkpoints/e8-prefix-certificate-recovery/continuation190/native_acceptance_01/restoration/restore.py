#!/usr/bin/env python3
"""Restore exactly the104 accepted project imports for the new E8 proof chain."""
from pathlib import Path
import hashlib,json,os,subprocess,time

ROOT=Path("/tmp/p196-root190-native")
REPO="/workspace/scratch/b18db2e8ff6b/repo"
os.environ["GIT_OBJECT_DIRECTORY"]="/tmp/p196-root190-native/git-objects"
os.environ["GIT_ALTERNATE_OBJECT_DIRECTORIES"]='/workspace/scratch/b18db2e8ff6b/repo/.git/objects'
PLAN=ROOT/"accepted104-selection.json"
def digest(b): return hashlib.sha256(b).hexdigest()
def git_blob(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def git(*args):
    return subprocess.run(["git","-C",REPO,*args],check=True,capture_output=True).stdout
def save(d):
    p=ROOT/"RESTORE_RECEIPT.json"
    q=p.with_suffix(".tmp")
    q.write_text(json.dumps(d,indent=2,sort_keys=True)+"\n")
    q.replace(p)
plan=json.loads(PLAN.read_text())
assert len(plan["required"])==104
raw=git("cat-file","blob",plan["map"]["git_blob"])
assert len(raw)==plan["map"]["bytes"] and digest(raw)==plan["map"]["sha256"]
accepted=json.loads(raw)
for r in plan["required"]:
    a=accepted[r["module"]]
    assert all(a.get(k)==r.get(k) for k in ["source","source_sha256","object","object_sha256","imports","endpoints"])
listing=git("ls-tree","-rz",plan["commit"],"--",plan["prefix"]+"/")
tree={}
for line in listing.split(b"\0"):
    if not line: continue
    meta,path=line.split(b"\t",1)
    mode,kind,oid=meta.decode().split()
    tree[path.decode()]={"mode":mode,"type":kind,"git_blob":oid}
selected=[]
for r in plan["required"]:
    for kind in ["source","object"]:
        rel=r[kind]
        path=plan["prefix"]+"/"+rel
        row=tree[path]
        assert row["mode"]=="100644" and row["type"]=="blob"
        selected.append({"module":r["module"],"kind":kind,"relative":rel,"publication_path":path,
                         "sha256":r[kind+"_sha256"],**row})
assert len(selected)==208 and len({r["relative"] for r in selected})==208
for r in plan["required"]:
    assert all(x in accepted or not x.startswith("P196.") for x in r["imports"])
receipt={"schema":"p196.root190.exact-accepted104-native-restoration.v1",
         "status":"RESTORING","selection_sha256":digest(PLAN.read_bytes()),
         "fixed_commit":plan["commit"],"fixed_prefix":plan["prefix"],"accepted_map":plan["map"],
         "old_compile":0,"old_replay":0,"original_artifact_requests":0,"files":[]}
save(receipt)
started=time.monotonic()
for i,r in enumerate(selected):
    dest=ROOT/"accepted"/r["relative"]
    if dest.exists():
        data=dest.read_bytes()
        assert data and digest(data)==r["sha256"] and git_blob(data)==r["git_blob"]
        origin="EXISTING_EXACT_LOCAL_COPY"
    else:
        data=git("cat-file","blob",r["git_blob"])
        assert data and digest(data)==r["sha256"] and git_blob(data)==r["git_blob"]
        dest.parent.mkdir(parents=True,exist_ok=True)
        with dest.open("xb") as f: f.write(data)
        origin="PUBLISHED_GIT_PAYLOAD_RESTORED"
    r["bytes"]=len(data)
    receipt["files"].append({**r,"local":str(dest),"origin":origin})
    receipt["seconds"]=time.monotonic()-started
    save(receipt)
    if i%20==19 or i+1==len(selected):
        print(json.dumps({"restored_files":i+1,"total":len(selected),"seconds":receipt["seconds"]}),flush=True)
receipt.update(status="EXACT104_SOURCE_OBJECT_PAIRS_RESTORED_NO_OLD_PROOF_REPEAT",module_count=104,
               file_count=208,total_bytes=sum(r["bytes"] for r in selected))
save(receipt)
print(json.dumps({k:receipt[k] for k in ["status","module_count","file_count","total_bytes","seconds"]}),flush=True)

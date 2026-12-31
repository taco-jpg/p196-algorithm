"""Freeze the actual successful pure preparation; print but never invoke Root's native command."""
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parent
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest())
def pin(p):return dict(path=str(p),**dig(p.read_bytes()))
def rec(p):return dict(relative_path=str(p.relative_to(W)),**dig(p.read_bytes()))
def normal(p):return {k:p[k] for k in ("bytes","sha256","git_blob")}
def write(p,j):assert not p.exists(),str(p);p.write_text(json.dumps(j,indent=2)+"\n")
assert not (W/"stage/attempts").exists() and not (W/"stage/accepted.json").exists()
assert not W.is_symlink() and not any(p.is_symlink() for p in W.rglob("*"))
r=json.loads((W/"readiness.json").read_bytes())
assert r["status"]=="PASS_READY_ROOT_ONLY_NATIVE" and r["error"] is None and r["failed"]==0
assert (r["providers"],r["graph_count"],r["full_theorems"],r["definition_body_assertions"],r["axiom_endpoints"])==(125,126,5,0,5)
assert r["native_actions"]==r["accepted_dependency_compilations"]==r["accepted_dependency_replays"]==0
for f in r["checked_files"]+r["checked_objects"]:assert dig((W/f["relative_path"]).read_bytes())==normal(f),f["relative_path"]
exclude={"readiness.json","path_map.json","controls/manifest.json"}
all_files=sorted(p for p in W.rglob("*") if p.is_file() and "__pycache__" not in p.parts and str(p.relative_to(W)) not in exclude)
actual={str(p.relative_to(W)) for p in all_files}
assert actual=={f["relative_path"] for f in r["checked_files"]+r["checked_objects"]},"file inventory changed after preflight"
files=[p for p in all_files if not str(p.relative_to(W)).startswith("stage/lib/")]+[W/"readiness.json"]
files=sorted(files)
manifest=dict(schema="p196.sixteen-seven125.frozen-controls.v2",status="PREPARED_UNEXECUTED",files=[rec(p) for p in files],
 provider_count=125,target_count=1,graph_count=126,full_theorem_assertions=5,definition_signatures=0,definition_body_assertions=0,axiom_endpoint_count=5,new_proof_actions=4,
 accepted_dependency_replays=0,source_peer_rerun=False,source_peer_map="4e418bb5727e743f86ff0b1340433fd144cd165d")
write(W/"controls/manifest.json",manifest)
write(W/"path_map.json",dict(schema="p196.sixteen-seven125.completed-control-packet.v2",status="PREPARED_UNEXECUTED",control_root=str(W),
 files=[rec(p) for p in files+[W/"controls/manifest.json"]],frozen_manifest=pin(W/"controls/manifest.json"),runner=pin(W/"controls/run_sixteen_seven_zero.py"),
 config=pin(W/"controls/config.json"),preflight=pin(W/"readiness.json"),selected_source_peer_maps=["4e418bb5727e743f86ff0b1340433fd144cd165d","d43bc9ba12805df8d39ee5fe802d6ac11afe3b47"],private_alpha_retry=json.loads((W/"input/repair_selection.json").read_bytes()),
 native_actions=0,accepted_dependency_replays=0,source_peer_rerun=False))
for f in manifest["files"]:assert dig((W/f["relative_path"]).read_bytes())==normal(f)
print(json.dumps(dict(path_map=pin(W/"path_map.json"),manifest=pin(W/"controls/manifest.json"),runner=pin(W/"controls/run_sixteen_seven_zero.py"),
 config=pin(W/"controls/config.json"),readiness=pin(W/"readiness.json"),checks=r["passed"],frozen_files=len(files),
 command="taskset -c 7 python "+str(W/"controls/run_sixteen_seven_zero.py")+" "+pin(W/"controls/manifest.json")["sha256"]),indent=2))

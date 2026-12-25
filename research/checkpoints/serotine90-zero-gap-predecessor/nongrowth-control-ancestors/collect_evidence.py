#!/usr/bin/env python3
"""Preserve actual two-control proofs and the complete original producer receipts used."""
import hashlib, json, os, shutil
from pathlib import Path
root=Path(".")
tmp=Path(os.environ["RUNNER_TEMP"])
packet=root/"research/checkpoints/serotine90-zero-gap-predecessor/nongrowth-control-ancestors"
manifest=json.loads((packet/"candidate-inputs.json").read_text())
prefix="serotine90-nongrowth-control-ancestors"
out=tmp/(prefix+"-evidence")
out.mkdir(parents=True,exist_ok=True)
paths=[manifest["registry_path"],manifest["workflow_path"],"lean/.lake/kernel-replay-ok.json",
 "lean/lean-toolchain","lean/lakefile.toml","lean/lake-manifest.json","tools/verify.py","tools/lean_source.py"]
paths+=manifest.get("ownership_files",[])
for module in [*[t["module"] for t in manifest["targets"]],*manifest["accepted_dependencies"]]:
 rel=module.replace(".","/")
 paths.append("lean/"+rel+".lean")
 paths+=["lean/.lake/build/lib/lean/"+rel+s for s in [".olean",".olean.hash",".ilean",".ilean.hash",".trace"]]
 paths+=["lean/.lake/build/ir/"+rel+s for s in [".c",".c.hash"]]
paths += [str(p) for p in packet.rglob("*") if p.is_file()]
copied,missing={},[]
def copy(src,name):
 if not src.is_file() or src.is_symlink():
  missing.append(name)
  return
 dest=out/name
 dest.parent.mkdir(parents=True,exist_ok=True)
 shutil.copyfile(src,dest)
 data=dest.read_bytes()
 copied[name]={"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest()}
intake_path=tmp/(prefix+"-intake.json")
intake=json.loads(intake_path.read_text()) if intake_path.is_file() else {}
paths+=list(intake.get("protected_checkout_files",{}))
for name in sorted(set(paths)):
 copy(root/name,name)
for suffix in ["verification.json","verification.log","intake.json","acceptance.json"]:
 name=prefix+"-"+suffix
 copy(tmp/name,name)
donor=tmp/(prefix+"-donor")
used=intake.get("used_original_files",{})
if used:
 for name in sorted(used):
  copy(donor/name,"original/neighbour/"+name)
else:
 # Preserve available original acceptance evidence even if intake rejected early.
 for name in ["artifact-bindings.json","lean/.lake/kernel-replay-ok.json",
              "serotine90-marker-neighbours-verification.json",
              "serotine90-marker-neighbours-acceptance.json",
              "serotine90-marker-neighbours-intake.json",
              "original/own/original/92af-active-verification.json",
              "original/own/artifact-bindings.json"]:
  copy(donor/name,"original/neighbour/"+name)
# Separate historical cached-object receipts remain provenance, never restored inputs.
for tag in ["compiled","arithmetic_compiled"]:
 for name in ["artifact-bindings.json","lean/.lake/kernel-replay-ok.json",
              "serotine90-marker-neighbours-verification.json",
              "serotine90-marker-neighbours-intake.json"]:
  source=donor/"original"/tag/name
  if source.is_file():
   copy(source,"original/neighbour/original/"+tag+"/"+name)
# Preserve the failed controls packet solely as original compiled-cache provenance.
compiled=tmp/(prefix+"-compiled-donor")
pending=intake.get("unaccepted_three_inverses_target",{})
compiled_used=pending.get("used_files",{})
if compiled_used:
 for name in sorted(compiled_used):
  copy(compiled/name,"original/three_inverses_compiled/"+name)
else:
 three_rel="P196/Actual196NongrowthAdjacency/ZeroGapNonemptyControlsThreeInverses"
 names=["artifact-bindings.json","lean/.lake/kernel-replay-ok.json",
        prefix+"-verification.json",prefix+"-intake.json",
        "research/checkpoints/serotine90-zero-gap-predecessor/nongrowth-control-ancestors/candidate-inputs.json",
        "lean/"+three_rel+".lean",
        "lean/P196/Actual196NongrowthAdjacency/ZeroGapNonemptyControlsTwoInverses.lean"]
 names+=["lean/.lake/build/lib/lean/"+three_rel+s for s in [".olean",".olean.hash",".ilean",".ilean.hash",".trace"]]
 names+=["lean/.lake/build/ir/"+three_rel+s for s in [".c",".c.hash"]]
 for name in names:
  copy(compiled/name,"original/three_inverses_compiled/"+name)
binding={"source_commit":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],
 "run_attempt":os.environ["GITHUB_RUN_ATTEMPT"],"files":copied,"missing":missing,
 "scope":"Actual copies of two fresh target proofs, two unchanged accepted imports, and every original producer file consumed by intake. The original Neighbour three-module/five-audit receipt is retained separately. No full inverse census, actual196 membership, or all-time conclusion."}
(out/"artifact-bindings.json").write_text(json.dumps(binding,indent=2)+"\n")
print(json.dumps({"copied_files":len(copied),"missing":missing},sort_keys=True))
pins={}
for name in ["artifact-bindings.json",prefix+"-verification.json",
             "lean/.lake/kernel-replay-ok.json",prefix+"-acceptance.json"]:
 path=out/name
 if path.is_file():
  data=path.read_bytes()
  pins[name]={"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),
              "computed_git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()}
print(json.dumps({"status":"ORIGINAL_RECEIPT_IDENTITIES","source_commit":os.environ["GITHUB_SHA"],
                  "run_id":os.environ["GITHUB_RUN_ID"],"pins":pins},sort_keys=True))

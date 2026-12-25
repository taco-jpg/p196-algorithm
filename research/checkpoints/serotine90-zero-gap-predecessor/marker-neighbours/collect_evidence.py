#!/usr/bin/env python3
"""Preserve the actual source-neighbour restrictions and original import receipts."""
import hashlib, json, os, shutil
from pathlib import Path
root=Path(".")
tmp=Path(os.environ["RUNNER_TEMP"])
packet=root/"research/checkpoints/serotine90-zero-gap-predecessor/marker-neighbours"
manifest=json.loads((packet/"candidate-inputs.json").read_text())
out=tmp/"serotine90-marker-neighbours-evidence"
out.mkdir(parents=True,exist_ok=True)
paths=[manifest["registry_path"],manifest["workflow_path"],"lean/.lake/kernel-replay-ok.json",
 "lean/lean-toolchain","lean/lakefile.toml","lean/lake-manifest.json","tools/verify.py","tools/lean_source.py"]
paths += manifest.get("ownership_files",[])
for module in [*[t["module"] for t in manifest["targets"]],*manifest["accepted_dependencies"]]:
 rel=module.replace(".","/")
 paths.append("lean/"+rel+".lean")
 paths += ["lean/.lake/build/lib/lean/"+rel+s for s in [".olean",".olean.hash",".ilean",".ilean.hash",".trace"]]
 paths += ["lean/.lake/build/ir/"+rel+s for s in [".c",".c.hash"]]
paths += [str(p) for p in packet.rglob("*") if p.is_file()]
copied,missing={},[]
def copy(src,name):
 if not src.is_file():
  missing.append(name)
  return
 dest=out/name
 dest.parent.mkdir(parents=True,exist_ok=True)
 shutil.copyfile(src,dest)
 copied[name]={"bytes":dest.stat().st_size,"sha256":hashlib.sha256(dest.read_bytes()).hexdigest()}
for name in sorted(set(paths)): copy(root/name,name)
for name in ["serotine90-marker-neighbours-verification.json","serotine90-marker-neighbours-verification.log",
 "serotine90-marker-neighbours-intake.json","serotine90-marker-neighbours-acceptance.json"]:
 copy(tmp/name,name)
donors={"product":tmp/"serotine90-marker-neighbours-donor","own":tmp/"serotine90-marker-neighbours-own-donor","collar":tmp/"serotine90-marker-neighbours-collar-donor","classification":tmp/"serotine90-marker-neighbours-classification-donor","nonempty":tmp/"serotine90-marker-neighbours-nonempty-donor","compiled":tmp/"serotine90-marker-neighbours-compiled-donor"}
for tag,path in donors.items():
 for name in ["artifact-bindings.json","lean/.lake/kernel-replay-ok.json"]:
  copy(path/name,"original/"+tag+"/"+name)
 for source in sorted(path.glob("*verification.json")):
  copy(source,"original/"+tag+"/"+source.name)
 for source in sorted(path.glob("*acceptance.json")):
  copy(source,"original/"+tag+"/"+source.name)
 for source in sorted(path.glob("*intake.json")):
  copy(source,"original/"+tag+"/"+source.name)
 for source in sorted((path/"original").rglob("*")):
  if source.is_file(): copy(source,"original/"+tag+"/"+str(source.relative_to(path)))
copy(donors["collar"]/"research/checkpoints/serotine90-zero-gap-predecessor/product/original-basic-report.json","original/original-basic-report.json")
# Retain the exact additional Arithmetic transport without duplicating its ancestor tree.
arithmetic_donor=tmp/"serotine90-marker-neighbours-arithmetic-compiled-donor"
arithmetic="P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourArithmetic"
arithmetic_rel=arithmetic.replace(".","/")
arithmetic_original_names=["artifact-bindings.json","lean/.lake/kernel-replay-ok.json",
 "serotine90-marker-neighbours-verification.json","serotine90-marker-neighbours-intake.json",
 "lean/"+arithmetic_rel+".lean"]
arithmetic_original_names += ["lean/.lake/build/lib/lean/"+arithmetic_rel+s for s in [".olean",".olean.hash",".ilean",".ilean.hash",".trace"]]
arithmetic_original_names += ["lean/.lake/build/ir/"+arithmetic_rel+s for s in [".c",".c.hash"]]
for name in arithmetic_original_names:
 copy(arithmetic_donor/name,"original/arithmetic_compiled/"+name)
binding={"source_commit":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],
 "run_attempt":os.environ["GITHUB_RUN_ATTEMPT"],"files":copied,"missing":missing,
 "scope":"Actual copies only. Acceptance requires original reports, current objects/traces, ledger and imported audits. All physical hypotheses are retained; no actual196 reachability or all-time conclusion."}
(out/"artifact-bindings.json").write_text(json.dumps(binding,indent=2)+"\n")
print(json.dumps({"copied_files":len(copied),"missing":missing}))

# Print identities of ORIGINAL receipt bytes for the next bounded import intake.
pins={}
for name in ["artifact-bindings.json","serotine90-marker-neighbours-verification.json","lean/.lake/kernel-replay-ok.json","serotine90-marker-neighbours-acceptance.json"]:
 if not (out/name).is_file():
  continue
 data=(out/name).read_bytes()
 pins[name]={"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),"computed_git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()}
print(json.dumps({"status":"ORIGINAL_RECEIPT_IDENTITIES","source_commit":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],"pins":pins},sort_keys=True))

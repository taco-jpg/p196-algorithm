#!/usr/bin/env python3
"""Preserve actual strip proof products and original accepted evidence."""
import hashlib, json, os, shutil
from pathlib import Path
root=Path(".")
tmp=Path(os.environ["RUNNER_TEMP"])
packet=root/"research/checkpoints/serotine90-zero-gap-predecessor/strip"
manifest=json.loads((packet/"candidate-inputs.json").read_text())
out=tmp/"serotine90-strip-evidence"
out.mkdir(parents=True,exist_ok=True)
paths=[manifest["registry_path"],manifest["workflow_path"],"lean/.lake/kernel-replay-ok.json",
 "lean/lean-toolchain","lean/lakefile.toml","lean/lake-manifest.json","tools/verify.py","tools/lean_source.py"]
for module in [manifest["source_module"],*manifest["accepted_dependencies"]]:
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
for name in ["serotine90-strip-verification.json","serotine90-strip-verification.log",
 "serotine90-strip-intake.json","serotine90-strip-acceptance.json"]:
 copy(tmp/name,name)
donor=tmp/"serotine90-strip-donor"
for relative,name in [
 ("serotine90-marker-verification.json","original/marker-verification.json"),
 ("serotine90-marker-acceptance.json","original/marker-acceptance.json"),
 ("serotine90-marker-intake.json","original/marker-intake.json"),
 ("artifact-bindings.json","original/marker-artifact-bindings.json"),
 ("lean/.lake/kernel-replay-ok.json","original/marker-kernel-replay-ok.json"),
 ("original/forward-verification.json","original/forward-verification.json"),
 ("original/forward-kernel-replay-ok.json","original/forward-kernel-replay-ok.json"),
 ("original/92af-active-verification.json","original/92af-active-verification.json")]:
 copy(donor/relative,name)
binding={"source_commit":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],
 "run_attempt":os.environ["GITHUB_RUN_ATTEMPT"],"files":copied,"missing":missing,
 "scope":"Actual copies only. Acceptance requires original canonical report, current object/trace, ledger and imported audits."}
(out/"artifact-bindings.json").write_text(json.dumps(binding,indent=2)+"\n")
print(json.dumps({"copied_files":len(copied),"missing":missing}))

#!/usr/bin/env python3
"""Preserve actual new product proofs and all original import receipts."""
import hashlib, json, os, shutil
from pathlib import Path
root=Path(".")
tmp=Path(os.environ["RUNNER_TEMP"])
packet=root/"research/checkpoints/serotine90-zero-gap-predecessor/product"
manifest=json.loads((packet/"candidate-inputs.json").read_text())
out=tmp/"serotine90-product-evidence"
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
for name in ["serotine90-product-verification.json","serotine90-product-verification.log",
 "serotine90-product-intake.json","serotine90-product-acceptance.json"]:
 copy(tmp/name,name)
donors={"product":tmp/"serotine90-product-donor","own":tmp/"serotine90-product-own-donor"}
for tag,relative,name in [
 ("product","r1-direct196-verification.json","original/product-verification.json"),
 ("product","artifact-bindings.json","original/product-artifact-bindings.json"),
 ("product","lean/.lake/kernel-replay-ok.json","original/product-kernel-replay-ok.json"),
 ("own","serotine90-second-growth-verification.json","original/second-growth-verification.json"),
 ("own","serotine90-second-growth-acceptance.json","original/second-growth-acceptance.json"),
 ("own","serotine90-second-growth-intake.json","original/second-growth-intake.json"),
 ("own","artifact-bindings.json","original/second-growth-artifact-bindings.json"),
 ("own","lean/.lake/kernel-replay-ok.json","original/second-growth-kernel-replay-ok.json"),
 ("own","original/92af-active-verification.json","original/92af-active-verification.json")]:
 copy(donors[tag]/relative,name)
binding={"source_commit":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],
 "run_attempt":os.environ["GITHUB_RUN_ATTEMPT"],"files":copied,"missing":missing,
 "scope":"Actual copies only. Acceptance requires original reports, current objects/traces, ledger and imported audits. Local path witnesses do not assert full-word or actual196 realizability."}
(out/"artifact-bindings.json").write_text(json.dumps(binding,indent=2)+"\n")
print(json.dumps({"copied_files":len(copied),"missing":missing}))

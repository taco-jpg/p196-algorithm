#!/usr/bin/env python3
"""Preserve actual sources, original receipts and generated proof evidence."""
import hashlib, json, os, shutil
from pathlib import Path
root=Path(".")
tmp=Path(os.environ["RUNNER_TEMP"])
packet=root/"research/checkpoints/serotine90-zero-gap-predecessor/marker"
manifest=json.loads((packet/"candidate-inputs.json").read_text())
out=tmp/"serotine90-marker-evidence"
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
for name in ["serotine90-marker-verification.json","serotine90-marker-verification.log",
 "serotine90-marker-intake.json","serotine90-marker-acceptance.json"]:
 copy(tmp/name,name)
copy(tmp/"serotine90-marker-intake.support-build.log","serotine90-marker-intake.support-build.log")
for relative,name in [
 ("serotine90-marker-forward-donor/serotine90-forward-verification.json","original/forward-verification.json"),
 ("serotine90-marker-forward-donor/lean/.lake/kernel-replay-ok.json","original/forward-kernel-replay-ok.json"),
 ("serotine90-marker-forward-donor/original/92af-active-verification.json","original/92af-active-verification.json"),
 ("serotine90-marker-gate5-donor/manifest.json","original/gate5-manifest.json"),
 ("serotine90-marker-gate5-donor/native_replay_ledger_binding.json","original/gate5-native-ledger-binding.json")]:
 copy(tmp/relative,name)
binding={"source_commit":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],
 "run_attempt":os.environ["GITHUB_RUN_ATTEMPT"],"files":copied,"missing":missing,
 "scope":"Actual copies only. Acceptance requires the original current canonical report and matching actual object/trace."}
(out/"artifact-bindings.json").write_text(json.dumps(binding,indent=2)+"\n")
print(json.dumps({"copied_files":len(copied),"missing":missing}))

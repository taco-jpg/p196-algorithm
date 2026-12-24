#!/usr/bin/env python3
"""Preserve actual evidence. This script never invents an object, trace, or replay key."""
import hashlib, json, os, shutil
from pathlib import Path
root = Path(".")
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
tmp = Path(os.environ["RUNNER_TEMP"])
out = tmp / "serotine90-zero-gap-evidence"
out.mkdir(parents=True, exist_ok=True)
paths = [manifest["registry_path"], ".github/workflows/research-serotine90-zero-gap-predecessor.yml",
    "lean/.lake/kernel-replay-ok.json", "lean/lean-toolchain", "lean/lakefile.toml",
    "lean/lake-manifest.json", "tools/verify.py", "tools/lean_source.py"]
for module in [manifest["source_module"], *manifest["dependencies"]]:
    rel = module.replace(".", "/")
    paths.append("lean/" + rel + ".lean")
    paths += ["lean/.lake/build/lib/lean/" + rel + s
        for s in [".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace"]]
    paths += ["lean/.lake/build/ir/" + rel + s for s in [".c", ".c.hash"]]
paths += [str(p) for p in packet.rglob("*") if p.is_file()]
copied, missing = {}, []
for name in sorted(set(paths)):
    src = root / name
    if not src.is_file():
        missing.append(name)
        continue
    dest = out / name
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src, dest)
    copied[name] = {"bytes": dest.stat().st_size, "sha256": hashlib.sha256(dest.read_bytes()).hexdigest()}
for name in ["serotine90-zero-gap-verification.json", "serotine90-zero-gap-verification.log",
    "serotine90-cache-intake.json"]:
    src = tmp / name
    if src.is_file():
        shutil.copyfile(src, out / name)
        copied[name] = {"bytes": src.stat().st_size, "sha256": hashlib.sha256(src.read_bytes()).hexdigest()}
    else:
        missing.append(name)
binding = {"source_commit": os.environ["GITHUB_SHA"], "run_id": os.environ["GITHUB_RUN_ID"],
    "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"], "files": copied, "missing": missing,
    "scope": "Actual copies only. Acceptance requires the original canonical verifier report."}
(out / "artifact-bindings.json").write_text(json.dumps(binding, indent=2)+"\n")
print(json.dumps({"copied_files": len(copied), "missing": missing}))

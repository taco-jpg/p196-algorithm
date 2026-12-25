#!/usr/bin/env python3
"""Preserve actual sixth/lookahead output and the complete original NineContinuation authority."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-sixth-continuation"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("sixth_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
out = tmp / "serotine90-two-seven-seven-seven-sixth-continuation-evidence"
out.mkdir(parents=True, exist_ok=True)
copied, missing = {}, []

def copy(source, name):
    if not source.is_file() or source.is_symlink():
        missing.append(name)
        return
    destination = out / name
    destination.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, destination)
    data = destination.read_bytes()
    copied[name] = {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}

paths = [manifest["registry_path"], manifest["workflow_path"], t.LEDGER,
         *t.CONTROLS, *manifest["ownership_files"]]
for module in [*[row["module"] for row in manifest["targets"]],
               *manifest["accepted_dependencies"]]:
    paths += [t.source_path(module), *t.build_paths(module)]
paths += [path.as_posix() for path in packet.rglob("*") if path.is_file()]
for name in sorted(set(paths)):
    copy(root / name, name)
for suffix in ("verification.json", "verification.log", "intake.json", "acceptance.json"):
    name = "serotine90-two-seven-seven-seven-sixth-continuation-" + suffix
    copy(tmp / name, name)

donor = tmp / "serotine90-two-seven-seven-seven-sixth-continuation-donor"
consumed = {}
receipt_path = tmp / "serotine90-two-seven-seven-seven-sixth-continuation-intake.json"
if receipt_path.is_file():
    receipt = json.loads(receipt_path.read_text())
    consumed = receipt.get("used_original_files", {})
    assert isinstance(consumed, dict)
original_names = {
    "artifact-bindings.json", t.LEDGER,
    t.CONTINUATION_PRODUCER["report"], t.CONTINUATION_PRODUCER["acceptance"], t.CONTINUATION_PRODUCER["intake"],
    t.CONTINUATION_PRODUCER["log"],
    *t.CONTROLS, *t.CONTINUATION_PRODUCER["fixed_files"],
}
for module in t.SIXTH_ACCEPTED_MODULES:
    original_names.update([t.source_path(module), *t.build_paths(module)])
original_names.update(consumed)
for name in sorted(original_names):
    copy(t.safe_path(donor, name), "original/continuation/" + name)
for path in sorted(donor.rglob("*")):
    if path.is_file():
        name = path.relative_to(donor).as_posix()
        copy(path, "original/continuation/" + name)
for name, identity in consumed.items():
    assert copied.get("original/continuation/" + name) == identity, (
        "Consumed original NineContinuation authority was not retained exactly", name)

binding = {
    "source_commit": os.environ["GITHUB_SHA"],
    "run_id": os.environ["GITHUB_RUN_ID"],
    "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
    "files": copied,
    "missing": sorted(set(missing)),
    "scope": "Actual copies only. Two fresh sixth/lookahead and four-marker modules, two first official SAME-object replays, and five ordered audits. Five accepted imports retain 35 original products and the genuine original NineContinuation ledger, with Foundation absent and all original producer keys retained. The complete original NineContinuation 1/1/1 packet and its PROFILE 5/5/5, NG 3/3/3, Control 1/1/1, Growth 2/3, Neighbour 3/5, and 92af Foundation custody are retained under original/continuation. Four unused PROFILE roots remain provenance only. The five endpoints keep supplied actual rows and correlated carries; one additional output nine excludes only the 2/12/4 case. The additional output-four transport gives 0/10/1 and excludes output four from the carry state after 2/12/4. No predecessor existence, indefinite propagation, automatic incoming-growth premise or actual196 occurrence is asserted.",
}
(out / "artifact-bindings.json").write_text(json.dumps(binding, indent=2) + "\n")
print(json.dumps({"copied_files": len(copied), "missing": binding["missing"]}))
pins = {}
for name in ("artifact-bindings.json", "serotine90-two-seven-seven-seven-sixth-continuation-verification.json",
             t.LEDGER, "serotine90-two-seven-seven-seven-sixth-continuation-acceptance.json"):
    path = out / name
    if path.is_file():
        data = path.read_bytes()
        pins[name] = {
            "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "computed_git_blob": hashlib.sha1(
                b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
        }
print(json.dumps({
    "status": "ORIGINAL_RECEIPT_IDENTITIES",
    "source_commit": os.environ["GITHUB_SHA"], "run_id": os.environ["GITHUB_RUN_ID"],
    "pins": pins,
}, sort_keys=True))

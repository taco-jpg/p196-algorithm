#!/usr/bin/env python3
"""Check exact candidate and original accepted inputs before the canonical gate."""
import hashlib, json, os, subprocess, sys
from pathlib import Path
root = Path(".")
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/strip"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
base = manifest["base_commit"]
sha = lambda data: hashlib.sha256(data).hexdigest()
git = lambda *args: subprocess.check_output(["git", *args], text=True).strip()
source_path = manifest["source_path"]
module = manifest["source_module"]
assert os.environ["BASE_COMMIT"] == base
assert git("rev-parse", "HEAD^") == os.environ["EXPECTED_PARENT"]
assert os.environ["EXPECTED_PARENT"] == base
changed = set(git("diff", "--name-only", base, "HEAD").splitlines())
active = {name for name in changed if name.startswith("lean/")}
assert active == {source_path, manifest["registry_path"]}, sorted(active)
for name in changed:
    assert (name in active or name == manifest["workflow_path"]
        or (name.startswith("research/checkpoints/serotine90-zero-gap-predecessor/") and not name.endswith(".lean"))), name
protected = ["tools/verify.py", "tools/lean_source.py", "lean/lakefile.lean",
    "lean/lakefile.toml", "lean/lake-manifest.json", "lean/lean-toolchain",
    "lean/registry.json", "lean/registry_policy.json", ".github/workflows/verify.yml", "AGENTS.md"]
subprocess.run(["git", "diff", "--exit-code", base, "HEAD", "--", *protected], check=True)
assert git("hash-object", source_path) == manifest["source_git_blob"]
assert (root / source_path).read_bytes() == (root / manifest["source_checkpoint_path"]).read_bytes()
imports = [x for x in (root / source_path).read_text().splitlines() if x.startswith("import ")]
assert imports == ["import " + name for name in manifest["imports"]]
reg = json.loads((root / manifest["registry_path"]).read_text())[manifest["registry_key"]]
assert reg["modules"] == reg["roots"] == [module]
assert reg["endpoints"] == manifest["endpoints"]
assert reg["endpoint_modules"] == {e: module for e in manifest["endpoints"]}
assert sha((root / "tools/verify.py").read_bytes()) == "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
assert sha((root / "tools/lean_source.py").read_bytes()) == "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"
toolchain = (root / "lean/lean-toolchain").read_text().strip()
assert toolchain == "leanprover/lean4:v4.19.0"
print("Exact one-module/two-endpoint physical-marker-output source packet; canonical controls unchanged.")

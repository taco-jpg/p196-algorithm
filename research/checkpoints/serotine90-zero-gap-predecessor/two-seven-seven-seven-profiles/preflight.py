#!/usr/bin/env python3
"""Pin five 2777 profile/fourth/control targets over three original accepted imports."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess

root = Path(".")
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-profiles"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("profiles_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
t.require_ng_producer_pins()
t.require_profile_target_pins()
base = manifest["base_commit"]
assert isinstance(base, str) and re.fullmatch(r"[0-9a-f]{40}", base)
git = lambda *args: subprocess.check_output(["git", *args], text=True).strip()
assert git("hash-object", str(packet / "restore_inputs.py")) == manifest["restorer_source_git_blob"]
assert manifest["donors"] == [t.ng_producer_metadata()]
assert manifest["accepted_dependencies"] == t.PROFILE_ACCEPTED_KEYS
assert manifest["dependency_donors"] == {m: "ng_history" for m in t.PROFILE_ACCEPTED_MODULES}
assert manifest["provenance_only_modules"] == t.PROFILE_PROVENANCE_ONLY_MODULES
assert manifest["live_ledger_donor"] == "ng_history"
assert manifest["absent_accepted_ledger_keys"] == t.PROFILE_ABSENT_IMPORTS
assert manifest["registry_key"] == t.PROFILE_PROJECT
assert manifest["registry_path"] == "lean/registry.d/" + t.PROFILE_PROJECT + ".json"
assert manifest["workflow_path"] == t.PROFILE_WORKFLOW
assert manifest["expected_fresh_modules"] == manifest["expected_fresh_replays"] == 5
assert manifest["expected_audited_endpoints"] == len(t.PROFILE_AUDITS) == 5
assert manifest["expected_imported_project_modules"] == 3
assert [row["module"] for row in manifest["targets"]] == t.PROFILE_MODULES
assert manifest["endpoints"] == t.PROFILE_AUDITS
assert len(manifest["accepted_dependencies"]) == 3
assert len(manifest["targets"]) == 5
assert os.environ["BASE_COMMIT"] == base
assert git("rev-parse", "HEAD^") == os.environ["EXPECTED_PARENT"] == base
changed = set(git("diff", "--name-only", base, "HEAD").splitlines())
active = {name for name in changed if name.startswith("lean/")}
expected = {t.source_path(module) for module in t.PROFILE_MODULES} | {manifest["registry_path"]}
assert active == expected, sorted(active)
for name in expected:
    assert subprocess.run(["git", "cat-file", "-e", base + ":" + name],
        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode != 0, name
    assert git("diff", "--name-status", base, "HEAD", "--", name).split("\t", 1)[0] == "A", name
for name in changed:
    assert (name in active or name == manifest["workflow_path"] or
        (name.startswith("research/checkpoints/serotine90-zero-gap-predecessor/")
         and not name.endswith(".lean"))), name
protected = [
    "tools/verify.py", "tools/lean_source.py", "lean/lakefile.lean", "lean/lakefile.toml",
    "lean/lake-manifest.json", "lean/lean-toolchain", "lean/registry.json",
    "lean/registry_policy.json", ".github/workflows/verify.yml", "AGENTS.md",
]
subprocess.run(["git", "diff", "--exit-code", base, "HEAD", "--", *protected], check=True)
assert manifest["ownership_file_blobs"] == t.PROFILE_OWNER_PINS
assert set(manifest["ownership_files"]) == set(t.PROFILE_OWNER_PINS)
assert len(t.PROFILE_OWNER_PINS) == 2
for name, blob in t.PROFILE_OWNER_PINS.items():
    assert git("hash-object", name) == blob, name
for target in manifest["targets"]:
    module = target["module"]
    assert target == {
        "module": module, "source_path": t.source_path(module),
        "source_git_blob": t.PROFILE_BLOBS[module],
        "source_checkpoint_path": t.PROFILE_PACKET + "/" + module.rsplit(".", 1)[1] + ".lean.txt",
        "imports": t.PROFILE_IMPORTS[module],
        "endpoints": t.PROFILE_ENDPOINTS[module],
    }
    assert git("hash-object", target["source_path"]) == target["source_git_blob"]
    source = (root / target["source_path"]).read_bytes()
    assert source == (root / target["source_checkpoint_path"]).read_bytes()
    assert [line for line in source.decode().splitlines() if line.startswith("import ")] == [
        "import " + name for name in t.PROFILE_IMPORTS[module]]
    audit_names = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$",
                             source.decode(), re.MULTILINE)
    assert [name if name.startswith(module + ".") else module + "." + name
            for name in audit_names] == t.PROFILE_ENDPOINTS[module]
registry = json.loads((root / manifest["registry_path"]).read_text())
assert list(registry) == [t.PROFILE_PROJECT]
entry = registry[t.PROFILE_PROJECT]
assert entry["roots"] == entry["modules"] == t.PROFILE_MODULES
assert entry["endpoints"] == t.PROFILE_AUDITS
assert entry["endpoint_modules"] == {name: module for module in t.PROFILE_MODULES
                                     for name in t.PROFILE_ENDPOINTS[module]}
for name, digest in t.CONTROL_PINS.items():
    assert hashlib.sha256((root / name).read_bytes()).hexdigest() == digest
assert (root / "lean/lean-toolchain").read_text().strip() == t.TOOLCHAIN
print("Exact 2777 profile/fourth/control5/5/5 gate; three original imports; fresh paths absent in direct base.")

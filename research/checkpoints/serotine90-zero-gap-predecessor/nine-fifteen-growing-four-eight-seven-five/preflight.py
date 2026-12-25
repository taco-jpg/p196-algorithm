#!/usr/bin/env python3
"""Pin one uniform4875 target, two full parameterized audits and three accepted imports; retain eleven originals."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess

root = Path(".")
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-growing-four-eight-seven-five"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("uniform4875_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
t.require_zero_control_producer_pins()
t.require_incoming_target_pins()
base = manifest["base_commit"]
assert isinstance(base, str) and re.fullmatch(r"[0-9a-f]{40}", base)
git = lambda *args: subprocess.check_output(["git", *args], text=True).strip()
assert git("hash-object", str(packet / "restore_inputs.py")) == manifest["restorer_source_git_blob"]
assert manifest["donors"] == [t.zero_control_producer_metadata()]
assert manifest["accepted_dependencies"] == t.INCOMING_ACCEPTED_KEYS
assert manifest["imported_dependencies"] == t.INCOMING_IMPORTED_KEYS
assert len(t.INCOMING_IMPORTED_MODULES) == len(t.INCOMING_IMPORTED_KEYS) == 3
assert manifest["dependency_donors"] == {m: "zero_control" for m in t.INCOMING_ACCEPTED_MODULES}
assert manifest["provenance_only_modules"] == t.INCOMING_PROVENANCE_ONLY_MODULES
assert manifest["live_ledger_donor"] == "zero_control"
assert manifest["absent_accepted_ledger_keys"] == t.INCOMING_ABSENT_IMPORTS
assert manifest["registry_key"] == t.INCOMING_PROJECT
assert manifest["registry_path"] == "lean/registry.d/" + t.INCOMING_PROJECT + ".json"
assert manifest["workflow_path"] == t.INCOMING_WORKFLOW
assert manifest["expected_fresh_modules"] == manifest["expected_fresh_replays"] == 1
assert manifest["expected_audited_endpoints"] == len(t.INCOMING_AUDITS) == 2
assert manifest["expected_imported_project_modules"] == 3
assert manifest["expected_restored_project_modules"] == 11
assert [row["module"] for row in manifest["targets"]] == t.INCOMING_MODULES
assert manifest["endpoints"] == t.INCOMING_AUDITS
assert len(manifest["accepted_dependencies"]) == 11
assert len(manifest["targets"]) == 1
assert os.environ["BASE_COMMIT"] == base
assert git("rev-parse", "HEAD^") == os.environ["EXPECTED_PARENT"] == base
changed = set(git("diff", "--name-only", base, "HEAD").splitlines())
active = {name for name in changed if name.startswith("lean/")}
expected = {t.source_path(module) for module in t.INCOMING_MODULES} | {manifest["registry_path"]}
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
assert manifest["ownership_file_blobs"] == t.INCOMING_OWNER_PINS
assert set(manifest["ownership_files"]) == set(t.INCOMING_OWNER_PINS)
assert len(t.INCOMING_OWNER_PINS) == 7
for name, blob in t.INCOMING_OWNER_PINS.items():
    assert git("hash-object", name) == blob, name
for target in manifest["targets"]:
    module = target["module"]
    assert target == {
        "module": module, "source_path": t.source_path(module),
        "source_git_blob": t.INCOMING_BLOBS[module],
        "source_checkpoint_path": t.INCOMING_PACKET + "/" + module.rsplit(".", 1)[1] + ".lean.txt",
        "imports": t.INCOMING_IMPORTS[module],
        "endpoints": t.INCOMING_ENDPOINTS[module],
    }
    assert git("hash-object", target["source_path"]) == target["source_git_blob"]
    source = (root / target["source_path"]).read_bytes()
    t.require_nine_control_audit_contract(manifest, source)
    assert source == (root / target["source_checkpoint_path"]).read_bytes()
    assert [line for line in source.decode().splitlines() if line.startswith("import ")] == [
        "import " + name for name in t.INCOMING_IMPORTS[module]]
    audit_names = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$",
                             source.decode(), re.MULTILINE)
    assert [name if name.startswith(module + ".") else module + "." + name
            for name in audit_names] == t.INCOMING_ENDPOINTS[module]
registry = json.loads((root / manifest["registry_path"]).read_text())
assert list(registry) == [t.INCOMING_PROJECT]
entry = registry[t.INCOMING_PROJECT]
assert entry["roots"] == entry["modules"] == t.INCOMING_MODULES
assert entry["endpoints"] == t.INCOMING_AUDITS
assert entry["endpoint_modules"] == {name: module for module in t.INCOMING_MODULES
                                     for name in t.INCOMING_ENDPOINTS[module]}
for name, digest in t.CONTROL_PINS.items():
    assert hashlib.sha256((root / name).read_bytes()).hexdigest() == digest
assert (root / "lean/lean-toolchain").read_text().strip() == t.TOOLCHAIN
print("Exact uniform4875 1/1/2 gate; three actual accepted imports and eleven restored originals; full19/20-argument types retained.")

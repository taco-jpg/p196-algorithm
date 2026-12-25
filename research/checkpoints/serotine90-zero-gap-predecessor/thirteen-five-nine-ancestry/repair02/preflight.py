#!/usr/bin/env python3
"""Pin four thirteen-five-nine modules with two actual imports and fourteen restored originals."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess

root = Path(".")
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/thirteen-five-nine-ancestry"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("uniform_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
t.require_bc77_producer_pins()
t.require_uniform_target_pins()
base = manifest["base_commit"]
assert isinstance(base, str) and re.fullmatch(r"[0-9a-f]{40}", base)
git = lambda *args: subprocess.check_output(["git", *args], text=True).strip()
assert git("hash-object", str(packet / "restore_inputs.py")) == manifest["restorer_source_git_blob"]
assert manifest["donors"] == [t.bc77_producer_metadata()]
assert manifest["accepted_dependencies"] == t.UNIFORM_ACCEPTED_KEYS
assert manifest["imported_dependencies"] == t.UNIFORM_IMPORTED_KEYS
assert len(t.UNIFORM_IMPORTED_MODULES) == len(t.UNIFORM_IMPORTED_KEYS) == 2
assert manifest["dependency_donors"] == {m: "bc77" for m in t.UNIFORM_ACCEPTED_MODULES}
assert manifest["provenance_only_modules"] == t.UNIFORM_PROVENANCE_ONLY_MODULES
assert manifest["live_ledger_donor"] == "bc77"
assert manifest["absent_accepted_ledger_keys"] == t.UNIFORM_ABSENT_IMPORTS
assert manifest["registry_key"] == t.UNIFORM_PROJECT
assert manifest["registry_path"] == "lean/registry.d/" + t.UNIFORM_PROJECT + ".json"
assert manifest["workflow_path"] == t.UNIFORM_WORKFLOW
assert manifest["expected_fresh_modules"] == manifest["expected_fresh_replays"] == 4
assert manifest["expected_audited_endpoints"] == len(t.UNIFORM_AUDITS) == 8
assert manifest["expected_imported_project_modules"] == 2
assert manifest["expected_restored_project_modules"] == 14
assert [row["module"] for row in manifest["targets"]] == t.UNIFORM_MODULES
assert manifest["endpoints"] == t.UNIFORM_AUDITS
assert len(manifest["accepted_dependencies"]) == 14
assert len(manifest["targets"]) == 4
assert os.environ["BASE_COMMIT"] == base
assert git("rev-parse", "HEAD^") == os.environ["EXPECTED_PARENT"] == base
changed = set(git("diff", "--name-only", base, "HEAD").splitlines())
active = {name for name in changed if name.startswith("lean/")}
expected = {t.source_path(module) for module in t.UNIFORM_MODULES} | {manifest["registry_path"]}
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
assert manifest["ownership_file_blobs"] == t.UNIFORM_OWNER_PINS
assert set(manifest["ownership_files"]) == set(t.UNIFORM_OWNER_PINS)
assert len(t.UNIFORM_OWNER_PINS) == 9
for name, blob in t.UNIFORM_OWNER_PINS.items():
    assert git("hash-object", name) == blob, name
for target in manifest["targets"]:
    module = target["module"]
    assert target == {
        "module": module, "source_path": t.source_path(module),
        "source_git_blob": t.UNIFORM_BLOBS[module],
        "source_checkpoint_path": t.UNIFORM_PACKET + "/" + module.rsplit(".", 1)[1] + ".lean.txt",
        "imports": t.UNIFORM_IMPORTS[module],
        "endpoints": t.UNIFORM_ENDPOINTS[module],
    }
    assert git("hash-object", target["source_path"]) == target["source_git_blob"]
    source = (root / target["source_path"]).read_bytes()
    t.require_uniform_audit_contract(manifest, module, source)
    assert source == (root / target["source_checkpoint_path"]).read_bytes()
    assert [line for line in source.decode().splitlines() if line.startswith("import ")] == [
        "import " + name for name in t.UNIFORM_IMPORTS[module]]
    audit_names = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$",
                             source.decode(), re.MULTILINE)
    assert [name if name.startswith(module + ".") else module + "." + name
            for name in audit_names] == t.UNIFORM_ENDPOINTS[module]
registry = json.loads((root / manifest["registry_path"]).read_text())
assert list(registry) == [t.UNIFORM_PROJECT]
entry = registry[t.UNIFORM_PROJECT]
assert entry["roots"] == entry["modules"] == t.UNIFORM_MODULES
assert entry["endpoints"] == t.UNIFORM_AUDITS
assert entry["endpoint_modules"] == {name: module for module in t.UNIFORM_MODULES
                                     for name in t.UNIFORM_ENDPOINTS[module]}
for name, digest in t.CONTROL_PINS.items():
    assert hashlib.sha256((root / name).read_bytes()).hexdigest() == digest
assert (root / "lean/lean-toolchain").read_text().strip() == t.TOOLCHAIN
print("Exact thirteen-five-nine 4/4/8 gate; two actual imports and fourteen restored originals; complete 8/13,9/8/24/0,23,0/full58 types; fresh paths absent in direct base.")

#!/usr/bin/env python3
"""Pin two actual1359 modules with seven actual imports and eighteen restored originals."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess

root = Path(".")
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/actual-thirteen-five-nine-second-predecessor"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("actual1359_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
t.require_generic1359_producer_pins()
t.require_actual1359_target_pins()
base = manifest["base_commit"]
assert isinstance(base, str) and re.fullmatch(r"[0-9a-f]{40}", base)
git = lambda *args: subprocess.check_output(["git", *args], text=True).strip()
assert git("hash-object", str(packet / "restore_inputs.py")) == manifest["restorer_source_git_blob"]
assert manifest["donors"] == [t.generic1359_producer_metadata()]
assert manifest["accepted_dependencies"] == t.ACTUAL1359_ACCEPTED_KEYS
assert manifest["imported_dependencies"] == t.ACTUAL1359_IMPORTED_KEYS
assert len(t.ACTUAL1359_IMPORTED_MODULES) == len(t.ACTUAL1359_IMPORTED_KEYS) == 7
assert manifest["dependency_donors"] == {m: "generic1359" for m in t.ACTUAL1359_ACCEPTED_MODULES}
assert manifest["provenance_only_modules"] == t.ACTUAL1359_PROVENANCE_ONLY_MODULES
assert manifest["live_ledger_donor"] == "generic1359"
assert manifest["absent_accepted_ledger_keys"] == t.ACTUAL1359_ABSENT_IMPORTS
assert manifest["registry_key"] == t.ACTUAL1359_PROJECT
assert manifest["registry_path"] == "lean/registry.d/" + t.ACTUAL1359_PROJECT + ".json"
assert manifest["workflow_path"] == t.ACTUAL1359_WORKFLOW
assert manifest["expected_fresh_modules"] == manifest["expected_fresh_replays"] == 2
assert manifest["expected_audited_endpoints"] == len(t.ACTUAL1359_AUDITS) == 5
assert manifest["expected_imported_project_modules"] == 7
assert manifest["expected_restored_project_modules"] == 18
assert [row["module"] for row in manifest["targets"]] == t.ACTUAL1359_MODULES
assert manifest["endpoints"] == t.ACTUAL1359_AUDITS
assert len(manifest["accepted_dependencies"]) == 18
assert len(manifest["targets"]) == 2
assert os.environ["BASE_COMMIT"] == base
assert git("rev-parse", "HEAD^") == os.environ["EXPECTED_PARENT"] == base
changed = set(git("diff", "--name-only", base, "HEAD").splitlines())
active = {name for name in changed if name.startswith("lean/")}
expected = {t.source_path(module) for module in t.ACTUAL1359_MODULES} | {manifest["registry_path"]}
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
assert manifest["ownership_file_blobs"] == t.ACTUAL1359_OWNER_PINS
assert set(manifest["ownership_files"]) == set(t.ACTUAL1359_OWNER_PINS)
assert len(t.ACTUAL1359_OWNER_PINS) == 10
for name, blob in t.ACTUAL1359_OWNER_PINS.items():
    assert git("hash-object", name) == blob, name
for target in manifest["targets"]:
    module = target["module"]
    assert target == {
        "module": module, "source_path": t.source_path(module),
        "source_git_blob": t.ACTUAL1359_BLOBS[module],
        "source_checkpoint_path": t.ACTUAL1359_PACKET + "/" + module.rsplit(".", 1)[1] + ".lean.txt",
        "imports": t.ACTUAL1359_IMPORTS[module],
        "endpoints": t.ACTUAL1359_ENDPOINTS[module],
    }
    assert git("hash-object", target["source_path"]) == target["source_git_blob"]
    source = (root / target["source_path"]).read_bytes()
    t.require_actual1359_audit_contract(manifest, module, source)
    assert source == (root / target["source_checkpoint_path"]).read_bytes()
    assert [line for line in source.decode().splitlines() if line.startswith("import ")] == [
        "import " + name for name in t.ACTUAL1359_IMPORTS[module]]
    audit_names = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$",
                             source.decode(), re.MULTILINE)
    assert [name if name.startswith(module + ".") else module + "." + name
            for name in audit_names] == t.ACTUAL1359_ENDPOINTS[module]
registry = json.loads((root / manifest["registry_path"]).read_text())
assert list(registry) == [t.ACTUAL1359_PROJECT]
entry = registry[t.ACTUAL1359_PROJECT]
assert entry["roots"] == entry["modules"] == t.ACTUAL1359_MODULES
assert entry["endpoints"] == t.ACTUAL1359_AUDITS
assert entry["endpoint_modules"] == {name: module for module in t.ACTUAL1359_MODULES
                                     for name in t.ACTUAL1359_ENDPOINTS[module]}
for name, digest in t.CONTROL_PINS.items():
    assert hashlib.sha256((root / name).read_bytes()).hexdigest() == digest
assert (root / "lean/lean-toolchain").read_text().strip() == t.TOOLCHAIN
print("Exact actual1359 2/2/5 gate; seven actual imports and eighteen restored originals; complete 10/10/10/16/17 types; fresh paths absent in direct base.")

#!/usr/bin/env python3
"""Pin two 2777 zero-marker/control targets with eight imports and nine restored original modules."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess

root = Path(".")
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-zero-marker-control"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("lookahead_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
t.require_exit_producer_pins()
t.require_lookahead_target_pins()
base = manifest["base_commit"]
assert isinstance(base, str) and re.fullmatch(r"[0-9a-f]{40}", base)
git = lambda *args: subprocess.check_output(["git", *args], text=True).strip()
assert git("hash-object", str(packet / "restore_inputs.py")) == manifest["restorer_source_git_blob"]
assert manifest["donors"] == [t.exit_producer_metadata()]
assert manifest["accepted_dependencies"] == t.LOOKAHEAD_ACCEPTED_KEYS
assert manifest["imported_dependencies"] == t.LOOKAHEAD_IMPORTED_KEYS
assert len(t.LOOKAHEAD_IMPORTED_MODULES) == len(t.LOOKAHEAD_IMPORTED_KEYS) == 8
assert manifest["dependency_donors"] == {m: "exit" for m in t.LOOKAHEAD_ACCEPTED_MODULES}
assert manifest["provenance_only_modules"] == t.LOOKAHEAD_PROVENANCE_ONLY_MODULES
assert manifest["live_ledger_donor"] == "exit"
assert manifest["absent_accepted_ledger_keys"] == t.LOOKAHEAD_ABSENT_IMPORTS
assert manifest["registry_key"] == t.LOOKAHEAD_PROJECT
assert manifest["registry_path"] == "lean/registry.d/" + t.LOOKAHEAD_PROJECT + ".json"
assert manifest["workflow_path"] == t.LOOKAHEAD_WORKFLOW
assert manifest["expected_fresh_modules"] == manifest["expected_fresh_replays"] == 2
assert manifest["expected_audited_endpoints"] == len(t.LOOKAHEAD_AUDITS) == 3
assert manifest["expected_imported_project_modules"] == 8
assert manifest["expected_restored_project_modules"] == 9
assert [row["module"] for row in manifest["targets"]] == t.LOOKAHEAD_MODULES
assert manifest["endpoints"] == t.LOOKAHEAD_AUDITS
assert len(manifest["accepted_dependencies"]) == 9
assert len(manifest["targets"]) == 2
assert os.environ["BASE_COMMIT"] == base
assert git("rev-parse", "HEAD^") == os.environ["EXPECTED_PARENT"] == base
changed = set(git("diff", "--name-only", base, "HEAD").splitlines())
active = {name for name in changed if name.startswith("lean/")}
expected = {t.source_path(module) for module in t.LOOKAHEAD_MODULES} | {manifest["registry_path"]}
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
assert manifest["ownership_file_blobs"] == t.LOOKAHEAD_OWNER_PINS
assert set(manifest["ownership_files"]) == set(t.LOOKAHEAD_OWNER_PINS)
assert len(t.LOOKAHEAD_OWNER_PINS) == 6
for name, blob in t.LOOKAHEAD_OWNER_PINS.items():
    assert git("hash-object", name) == blob, name
for target in manifest["targets"]:
    module = target["module"]
    assert target == {
        "module": module, "source_path": t.source_path(module),
        "source_git_blob": t.LOOKAHEAD_BLOBS[module],
        "source_checkpoint_path": t.LOOKAHEAD_PACKET + "/" + module.rsplit(".", 1)[1] + ".lean.txt",
        "imports": t.LOOKAHEAD_IMPORTS[module],
        "endpoints": t.LOOKAHEAD_ENDPOINTS[module],
    }
    assert git("hash-object", target["source_path"]) == target["source_git_blob"]
    source = (root / target["source_path"]).read_bytes()
    assert source == (root / target["source_checkpoint_path"]).read_bytes()
    assert [line for line in source.decode().splitlines() if line.startswith("import ")] == [
        "import " + name for name in t.LOOKAHEAD_IMPORTS[module]]
    audit_names = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$",
                             source.decode(), re.MULTILINE)
    assert [name if name.startswith(module + ".") else module + "." + name
            for name in audit_names] == t.LOOKAHEAD_ENDPOINTS[module]
registry = json.loads((root / manifest["registry_path"]).read_text())
assert list(registry) == [t.LOOKAHEAD_PROJECT]
entry = registry[t.LOOKAHEAD_PROJECT]
assert entry["roots"] == entry["modules"] == t.LOOKAHEAD_MODULES
assert entry["endpoints"] == t.LOOKAHEAD_AUDITS
assert entry["endpoint_modules"] == {name: module for module in t.LOOKAHEAD_MODULES
                                     for name in t.LOOKAHEAD_ENDPOINTS[module]}
for name, digest in t.CONTROL_PINS.items():
    assert hashlib.sha256((root / name).read_bytes()).hexdigest() == digest
assert (root / "lean/lean-toolchain").read_text().strip() == t.TOOLCHAIN
print("Exact 2777 zero-marker/control 2/2/3 gate; eight actual imports and nine restored originals; fresh paths absent in direct base.")

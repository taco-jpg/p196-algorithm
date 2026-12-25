#!/usr/bin/env python3
"""Pin four central-one modules, complete23/17/26/13 types, and two original authority chains."""
import ast
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess

root = Path(".")
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-one-ancestry"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("actual_ancestry_application_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
t.require_application_target_pins()
base = manifest["base_commit"]
assert isinstance(base, str) and re.fullmatch(r"[0-9a-f]{40}", base)
git = lambda *args: subprocess.check_output(["git", *args], text=True).strip()
assert git("hash-object", str(packet / "restore_inputs.py")) == manifest["restorer_source_git_blob"]
assert manifest == t.expected_manifest(manifest["restorer_source_git_blob"], base)
assert manifest["donors"] == [t.producer_metadata(tag) for tag in t.PRODUCER_TAGS]
assert t.PRODUCER_TAGS == ["uniform", "history"]
assert manifest["accepted_dependencies"] == t.APPLICATION_ACCEPTED_KEYS
assert manifest["imported_dependencies"] == t.APPLICATION_IMPORTED_KEYS
assert len(t.APPLICATION_ACCEPTED_MODULES) == 30 and len(t.APPLICATION_IMPORTED_MODULES) == 22
assert manifest["dependency_donors"] == t.APPLICATION_MODULE_DONORS
assert manifest["live_ledger_donor"] == "uniform"
assert manifest["known_absent_accepted_ledger_keys"] == t.APPLICATION_KNOWN_ABSENT_KEYS
assert manifest["additional_ledger_membership"] == "OBSERVE_AUTHENTICATED_ORIGINAL_LEDGER_NO_INSERTION"
assert manifest["expected_fresh_modules"] == manifest["expected_fresh_replays"] == 4
assert manifest["expected_audited_endpoints"] == len(t.APPLICATION_AUDITS) == 4
assert manifest["audit_explicit_argument_counts"] == t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS
assert list(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values()) == [23, 17, 26, 13]
assert manifest["expected_imported_project_modules"] == 22
assert manifest["expected_restored_project_modules"] == 30
assert manifest["expected_original_product_count"] == 210
assert manifest["expected_installed_file_count"] == 211
assert [row["module"] for row in manifest["targets"]] == t.APPLICATION_MODULES
assert len(manifest["targets"]) == 4
assert os.environ["BASE_COMMIT"] == base
assert git("rev-parse", "HEAD^") == os.environ["EXPECTED_PARENT"] == base
changed = set(git("diff", "--name-only", base, "HEAD").splitlines())
active = {name for name in changed if name.startswith("lean/")}
expected = {t.source_path(module) for module in t.APPLICATION_MODULES} | {manifest["registry_path"]}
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
assert manifest["ownership_file_blobs"] == t.APPLICATION_OWNER_PINS
assert set(manifest["ownership_files"]) == set(t.APPLICATION_OWNER_PINS)
assert len(t.APPLICATION_OWNER_PINS) == 20
assert sum(name.endswith(".lean") for name in t.APPLICATION_OWNER_PINS) == 0
assert sum(name.endswith(".json") for name in t.APPLICATION_OWNER_PINS) == 20
for name, blob in t.APPLICATION_OWNER_PINS.items():
    assert git("hash-object", name) == blob, name
assert manifest["ownership_file_donors"] == t.APPLICATION_OWNER_DONORS
assert manifest["support_file_blobs"] == t.APPLICATION_SUPPORT_FILES
assert manifest["authority_helper_blobs"] == {
    row["path"]: row["git_blob"] for row in t.APPLICATION_AUTHORITY_HELPERS.values()}
for name, blob in t.APPLICATION_SUPPORT_FILES.items():
    assert git("hash-object", name) == blob, name
for row in t.APPLICATION_AUTHORITY_HELPERS.values():
    assert git("hash-object", row["path"]) == row["git_blob"], row["path"]
python_paths = [packet / name for name in
                ("restore_inputs.py", "preflight.py", "check_result.py", "collect_evidence.py")]
python_paths += [root / row["path"] for row in t.APPLICATION_AUTHORITY_HELPERS.values()]
python_paths += [root / name for name in t.APPLICATION_SUPPORT_FILES]
for path in python_paths:
    ast.parse(path.read_text(), filename=str(path))
for target in manifest["targets"]:
    module = target["module"]
    assert target == {
        "module": module, "source_path": t.source_path(module),
        "source_git_blob": t.APPLICATION_BLOBS[module],
        "source_checkpoint_path": t.APPLICATION_PACKET + "/" + module.rsplit(".", 1)[1] + ".lean.txt",
        "imports": t.APPLICATION_IMPORTS[module],
        "endpoints": t.APPLICATION_ENDPOINTS[module],
    }
    assert git("hash-object", target["source_path"]) == target["source_git_blob"]
    source = (root / target["source_path"]).read_bytes()
    assert source == (root / target["source_checkpoint_path"]).read_bytes()
    t.require_application_audit_contract(manifest, module, source)
    assert [line for line in source.decode().splitlines() if line.startswith("import ")] == [
        "import " + name for name in t.APPLICATION_IMPORTS[module]]
    audit_names = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$",
                             source.decode(), re.MULTILINE)
    assert [name if name.startswith(module + ".") else module + "." + name
            for name in audit_names] == t.APPLICATION_SOURCE_AUDITS[module]
registry = json.loads((root / manifest["registry_path"]).read_text())
assert list(registry) == [t.APPLICATION_PROJECT]
entry = registry[t.APPLICATION_PROJECT]
assert entry["roots"] == entry["modules"] == t.APPLICATION_MODULES
assert entry["endpoints"] == t.APPLICATION_AUDITS
assert entry["endpoint_modules"] == {name: module for module in t.APPLICATION_MODULES
                                     for name in t.APPLICATION_ENDPOINTS[module]}
for name, digest in t.CONTROL_PINS.items():
    assert hashlib.sha256((root / name).read_bytes()).hexdigest() == digest
assert (root / "lean/lean-toolchain").read_text().strip() == t.TOOLCHAIN
print("Exact central-one4/4/4 gate; full23/17/26/13 types;22 imports/30 restored/210 products; original uniform5937 ledger and complete history authority required.")

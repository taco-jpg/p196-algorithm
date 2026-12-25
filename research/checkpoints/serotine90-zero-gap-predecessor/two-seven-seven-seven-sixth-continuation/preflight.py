#!/usr/bin/env python3
"""Pin two 2777 sixth/lookahead and four-marker targets over five original accepted imports."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess

root = Path(".")
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-sixth-continuation"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("sixth_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
t.require_continuation_producer_pins()
t.require_sixth_target_pins()
base = manifest["base_commit"]
assert isinstance(base, str) and re.fullmatch(r"[0-9a-f]{40}", base)
git = lambda *args: subprocess.check_output(["git", *args], text=True).strip()
assert git("hash-object", str(packet / "restore_inputs.py")) == manifest["restorer_source_git_blob"]
assert manifest["donors"] == [t.continuation_producer_metadata()]
assert manifest["accepted_dependencies"] == t.SIXTH_ACCEPTED_KEYS
assert manifest["dependency_donors"] == {m: "continuation" for m in t.SIXTH_ACCEPTED_MODULES}
assert manifest["provenance_only_modules"] == t.SIXTH_PROVENANCE_ONLY_MODULES
assert manifest["live_ledger_donor"] == "continuation"
assert manifest["absent_accepted_ledger_keys"] == t.SIXTH_ABSENT_IMPORTS
assert manifest["registry_key"] == t.SIXTH_PROJECT
assert manifest["registry_path"] == "lean/registry.d/" + t.SIXTH_PROJECT + ".json"
assert manifest["workflow_path"] == t.SIXTH_WORKFLOW
assert manifest["expected_fresh_modules"] == manifest["expected_fresh_replays"] == 2
assert manifest["expected_audited_endpoints"] == len(t.SIXTH_AUDITS) == 5
assert manifest["expected_imported_project_modules"] == 5
assert [row["module"] for row in manifest["targets"]] == t.SIXTH_MODULES
assert manifest["endpoints"] == t.SIXTH_AUDITS
assert len(manifest["accepted_dependencies"]) == 5
assert len(manifest["targets"]) == 2
assert os.environ["BASE_COMMIT"] == base
assert git("rev-parse", "HEAD^") == os.environ["EXPECTED_PARENT"] == base
changed = set(git("diff", "--name-only", base, "HEAD").splitlines())
active = {name for name in changed if name.startswith("lean/")}
expected = {t.source_path(module) for module in t.SIXTH_MODULES} | {manifest["registry_path"]}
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
assert manifest["ownership_file_blobs"] == t.SIXTH_OWNER_PINS
assert set(manifest["ownership_files"]) == set(t.SIXTH_OWNER_PINS)
assert len(t.SIXTH_OWNER_PINS) == 4
for name, blob in t.SIXTH_OWNER_PINS.items():
    assert git("hash-object", name) == blob, name
for target in manifest["targets"]:
    module = target["module"]
    assert target == {
        "module": module, "source_path": t.source_path(module),
        "source_git_blob": t.SIXTH_BLOBS[module],
        "source_checkpoint_path": t.SIXTH_PACKET + "/" + module.rsplit(".", 1)[1] + ".lean.txt",
        "imports": t.SIXTH_IMPORTS[module],
        "endpoints": t.SIXTH_ENDPOINTS[module],
    }
    assert git("hash-object", target["source_path"]) == target["source_git_blob"]
    source = (root / target["source_path"]).read_bytes()
    assert source == (root / target["source_checkpoint_path"]).read_bytes()
    assert [line for line in source.decode().splitlines() if line.startswith("import ")] == [
        "import " + name for name in t.SIXTH_IMPORTS[module]]
    audit_names = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$",
                             source.decode(), re.MULTILINE)
    assert [name if name.startswith(module + ".") else module + "." + name
            for name in audit_names] == t.SIXTH_ENDPOINTS[module]
registry = json.loads((root / manifest["registry_path"]).read_text())
assert list(registry) == [t.SIXTH_PROJECT]
entry = registry[t.SIXTH_PROJECT]
assert entry["roots"] == entry["modules"] == t.SIXTH_MODULES
assert entry["endpoints"] == t.SIXTH_AUDITS
assert entry["endpoint_modules"] == {name: module for module in t.SIXTH_MODULES
                                     for name in t.SIXTH_ENDPOINTS[module]}
for name, digest in t.CONTROL_PINS.items():
    assert hashlib.sha256((root / name).read_bytes()).hexdigest() == digest
assert (root / "lean/lean-toolchain").read_text().strip() == t.TOOLCHAIN
print("Exact 2777 sixth/lookahead and four-marker 2/2/5 gate; five original imports; fresh paths absent in direct base.")

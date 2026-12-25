#!/usr/bin/env python3
"""Pin one prefix-structure target with four original accepted imports before the canonical gate."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess

root = Path(".")
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-growth-prefix-structure"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("growth_prefix_structure_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
t.require_precursor_producer_pins()
t.require_prefix_target_pins()
base = manifest["base_commit"]
assert isinstance(base, str) and re.fullmatch(r"[0-9a-f]{40}", base)
git = lambda *args: subprocess.check_output(["git", *args], text=True).strip()
assert git("hash-object", str(packet / "restore_inputs.py")) == manifest["restorer_source_git_blob"]
assert manifest["donors"] == [t.precursor_producer_metadata()]
assert manifest["accepted_dependencies"] == t.PREFIX_ACCEPTED_KEYS
assert manifest["dependency_donors"] == {m: "precursor" for m in t.PREFIX_ACCEPTED_MODULES}
assert manifest["provenance_only_modules"] == t.PREFIX_PROVENANCE_ONLY_MODULES
assert manifest["registry_key"] == t.PREFIX_PROJECT
assert manifest["registry_path"] == "lean/registry.d/" + t.PREFIX_PROJECT + ".json"
assert manifest["workflow_path"] == t.PREFIX_WORKFLOW
assert manifest["expected_fresh_modules"] == manifest["expected_fresh_replays"] == 1
assert manifest["expected_audited_endpoints"] == 2
assert manifest["expected_imported_project_modules"] == 4
assert [row["module"] for row in manifest["targets"]] == t.PREFIX_MODULES
assert manifest["endpoints"] == t.PREFIX_AUDITS
assert len(manifest["accepted_dependencies"]) == 4
assert len(manifest["targets"]) == 1
assert os.environ["BASE_COMMIT"] == base
assert git("rev-parse", "HEAD^") == os.environ["EXPECTED_PARENT"] == base
changed = set(git("diff", "--name-only", base, "HEAD").splitlines())
active = {name for name in changed if name.startswith("lean/")}
expected = {t.source_path(t.PREFIX_MODULE), manifest["registry_path"]}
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
assert manifest["ownership_file_blobs"] == t.PREFIX_OWNER_PINS
assert set(manifest["ownership_files"]) == set(t.PREFIX_OWNER_PINS)
assert len(t.PREFIX_OWNER_PINS) == 4
for name, blob in t.PREFIX_OWNER_PINS.items():
    assert git("hash-object", name) == blob, name
target = manifest["targets"][0]
assert target == {
    "module": t.PREFIX_MODULE,
    "source_path": t.source_path(t.PREFIX_MODULE),
    "source_git_blob": t.PREFIX_BLOBS[t.PREFIX_MODULE],
    "source_checkpoint_path": t.PREFIX_PACKET + "/ZeroGapSevenEightGrowthPrefixStructure.lean.txt",
    "imports": [t.PRECURSOR_MODULE], "endpoints": t.PREFIX_AUDITS,
}
assert git("hash-object", target["source_path"]) == target["source_git_blob"]
source = (root / target["source_path"]).read_bytes()
assert source == (root / target["source_checkpoint_path"]).read_bytes()
assert [line for line in source.decode().splitlines() if line.startswith("import ")] == [
    "import " + t.PRECURSOR_MODULE]
audit_names = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$",
                         source.decode(), re.MULTILINE)
assert [name if name.startswith(t.PREFIX_MODULE + ".") else t.PREFIX_MODULE + "." + name
        for name in audit_names] == t.PREFIX_AUDITS
registry = json.loads((root / manifest["registry_path"]).read_text())
assert list(registry) == [t.PREFIX_PROJECT]
entry = registry[t.PREFIX_PROJECT]
assert entry["roots"] == entry["modules"] == t.PREFIX_MODULES
assert entry["endpoints"] == t.PREFIX_AUDITS
assert entry["endpoint_modules"] == {name: t.PREFIX_MODULE for name in t.PREFIX_AUDITS}
for name, digest in t.CONTROL_PINS.items():
    assert hashlib.sha256((root / name).read_bytes()).hexdigest() == digest
assert (root / "lean/lean-toolchain").read_text().strip() == t.TOOLCHAIN
print("Exact prefix-structure1/1/2 gate; four original imports; fresh paths absent in direct base.")

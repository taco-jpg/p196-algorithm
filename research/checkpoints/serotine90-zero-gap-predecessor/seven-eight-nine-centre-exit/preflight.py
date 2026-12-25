#!/usr/bin/env python3
"""Pin one CentreExit module and three audits before the unchanged canonical gate."""
import hashlib
import importlib.util
import json
import os
import re
import subprocess
from pathlib import Path

root = Path(".")
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-nine-centre-exit"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("nine_centre_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
t.require_producer_acceptance_pins()
t.require_structure_acceptance_pins()
t.require_target_source_pin()
t.require_alternation_acceptance_pins()
t.require_seven_target_pins()
t.require_seven_acceptance_pins()
t.require_next_nine_target_pins()
t.require_next_nine_acceptance_pins()
t.require_centre_producer_pins()
t.require_nine_centre_target_pins()
base = manifest["base_commit"]
targets = manifest["targets"]
assert isinstance(base, str) and re.fullmatch("[0-9a-f]{40}", base)
assert manifest["donors"] == [t.centre_producer_metadata("nearest"), t.centre_producer_metadata("strip")]
assert manifest["accepted_dependencies"] == t.NINE_CENTRE_KEYS
assert manifest["dependency_donors"] == t.NINE_CENTRE_MODULE_DONORS
assert len(manifest["accepted_dependencies"]) == 37
assert manifest["live_ledger_donor"] == "nearest" and manifest["provenance_only_modules"] == []
assert [row["module"] for row in targets] == t.NINE_CENTRE_MODULES
assert manifest["endpoints"] == t.NINE_CENTRE_AUDITS
assert len(targets) == 1 and len(manifest["endpoints"]) == 3
assert manifest["expected_fresh_modules"] == manifest["expected_fresh_replays"] == 1
assert manifest["expected_audited_endpoints"] == 3
assert manifest["expected_imported_project_modules"] == 37
assert manifest["ownership_file_blobs"] == t.NINE_CENTRE_OWNER_PINS
assert set(manifest["ownership_files"]) == set(t.NINE_CENTRE_OWNER_PINS)
assert len(t.NINE_CENTRE_OWNER_PINS) == 30
assert {m for m, d in manifest["dependency_donors"].items() if d == "nearest"} == set(t.NEAREST_COMPLETE_MODULES)
assert {m for m, d in manifest["dependency_donors"].items() if d == "strip"} == {t.NEXT_NINE, t.SEVEN_EIGHT_NINE_STRIP}

git = lambda *args: subprocess.check_output(["git", *args], text=True).strip()
sha = lambda data: hashlib.sha256(data).hexdigest()
assert os.environ["BASE_COMMIT"] == base
assert git("rev-parse", "HEAD^") == os.environ["EXPECTED_PARENT"] == base
changed = set(git("diff", "--name-only", base, "HEAD").splitlines())
active = {name for name in changed if name.startswith("lean/")}
expected = {row["source_path"] for row in targets} | {manifest["registry_path"]}
assert active == expected, sorted(active)
for name in expected:
    assert subprocess.run(["git", "cat-file", "-e", base + ":" + name],
                          stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode != 0, name
    assert git("diff", "--name-status", base, "HEAD", "--", name).split("\t", 1)[0] == "A", name
for name in changed:
    assert (name in active or name == manifest["workflow_path"]
            or (name.startswith("research/checkpoints/serotine90-zero-gap-predecessor/")
                and not name.endswith(".lean"))), name
protected = [
    "tools/verify.py", "tools/lean_source.py", "lean/lakefile.lean", "lean/lakefile.toml",
    "lean/lake-manifest.json", "lean/lean-toolchain", "lean/registry.json",
    "lean/registry_policy.json", ".github/workflows/verify.yml", "AGENTS.md",
]
subprocess.run(["git", "diff", "--exit-code", base, "HEAD", "--", *protected], check=True)
for name, blob in t.NINE_CENTRE_OWNER_PINS.items():
    assert git("hash-object", name) == blob, ("Original ownership changed", name)
for row in targets:
    module, name = row["module"], row["source_path"]
    assert row["source_git_blob"] == t.NINE_CENTRE_BLOBS[module]
    assert row["imports"] == t.NINE_CENTRE_IMPORTS[module]
    assert row["endpoints"] == t.NINE_CENTRE_ENDPOINTS[module]
    assert git("hash-object", name) == row["source_git_blob"]
    source = (root / name).read_bytes()
    assert source == (root / row["source_checkpoint_path"]).read_bytes()
    assert [line for line in source.decode().splitlines() if line.startswith("import ")] == [
        "import " + module for module in row["imports"]
    ]
assert manifest["registry_key"] == t.NINE_CENTRE_PROJECT
registry = json.loads((root / manifest["registry_path"]).read_text())
assert list(registry) == [t.NINE_CENTRE_PROJECT]
entry = registry[t.NINE_CENTRE_PROJECT]
assert entry["roots"] == entry["modules"] == t.NINE_CENTRE_MODULES
assert entry["endpoints"] == t.NINE_CENTRE_AUDITS
assert entry["endpoint_modules"] == {
    endpoint: row["module"] for row in targets for endpoint in row["endpoints"]
}
assert sha((root / "tools/verify.py").read_bytes()) == "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
assert sha((root / "tools/lean_source.py").read_bytes()) == "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"
assert (root / "lean/lean-toolchain").read_text().strip() == "leanprover/lean4:v4.19.0"
print("Exact CentreExit one-module/three-audit packet;37 original imports; canonical controls unchanged.")

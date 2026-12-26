#!/usr/bin/env python3
"""Require exact native9 activation before the single original247 intake."""
import ast
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True
root = Path.cwd().resolve(strict=True)
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/ten-four-eighteen-nine-nine-source"
spec = importlib.util.spec_from_file_location("native9_preflight_input", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
manifest_raw = t.regular_bytes(packet, "candidate-inputs.json")
manifest = t.parse_json(manifest_raw, "native9 exact manifest")
base = manifest["base_commit"]
assert isinstance(base, str) and re.fullmatch(r"[0-9a-f]{40}", base)
core_raw = t.regular_bytes(packet, "restore_inputs.py")
core_blob = t.git_blob(core_raw)
assert manifest["restorer_source_git_blob"] == core_blob
assert manifest == t.expected_manifest(core_blob, base)
t.require_application_target_pins()
t.validate_packet_sources(root)
t.validate_checkout_sources(root)
assert t.APPLICATION_PACKET == packet.relative_to(root).as_posix()
assert t.APPLICATION_RUNTIME == "serotine90-ten-four-eighteen-nine-nine-source"
assert t.APPLICATION_PROJECT == "serotine90_ten_four_eighteen_nine_nine_source"
assert len(t.APPLICATION_MODULES) == len(set(t.APPLICATION_MODULES)) == 9
assert len(t.APPLICATION_ACCEPTED_MODULES) == len(set(t.APPLICATION_ACCEPTED_MODULES)) == 64
assert not set(t.APPLICATION_MODULES) & set(t.APPLICATION_ACCEPTED_MODULES)
assert len(t.APPLICATION_AUDITS) == len(set(t.APPLICATION_AUDITS)) == 11
arguments = [8, 0, 10, 10, 23, 9, 9, 9, 9, 24, 9]
assert [t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e] for e in t.APPLICATION_AUDITS] == arguments
assert sum(arguments) == 120
assert t.git_blob(t.regular_bytes(packet, "target_constants.py")) == "cf66d36a6a97bd5049bbe5f817e8ae3ab233dee7"
assert manifest["targets"] == t.APPLICATION_SOURCE_INPUTS
assert manifest["imported_audit_inputs"] == t.APPLICATION_IMPORTED_AUDIT_INPUTS
assert [r["module"] for r in manifest["targets"]] == t.APPLICATION_MODULES
assert [r["module"] for r in manifest["imported_audit_inputs"]] == t.APPLICATION_MODULES
assert manifest["registry_key"] == t.APPLICATION_PROJECT
assert manifest["registry_path"] == "lean/registry.d/" + t.APPLICATION_PROJECT + ".json"
assert manifest["workflow_path"] == t.APPLICATION_WORKFLOW
limits = manifest["resource_limits"]
assert limits["imported_audit_wall_seconds"] == 900 and limits["audit_file_wall_seconds"] == 60
assert manifest["original247"]["original247"]["artifact"]["id"] == 17912231020
assert manifest["original247"]["original247"]["source_commit"] == "d3a1649978f0afca30ead04b031c5ae56405f620"
assert manifest["original239_acquisitions"] == 0 and manifest["current247_acquisitions"] == 1
assert manifest["original423_provider_acquisitions"] == manifest["original423_git_blob_acquisitions"] == 0

def git(*args):
    return subprocess.check_output(["git", *args], cwd=root, text=True).strip()

head = git("rev-parse", "HEAD")
assert head == os.environ["GITHUB_SHA"]
assert git("rev-list", "--parents", "-n", "1", "HEAD").split() == [head, base]
manifest_path = (packet / "candidate-inputs.json").relative_to(root).as_posix()
fresh_paths = {r["canonical_path"] for r in manifest["targets"]} | {manifest["registry_path"]}
assert len(fresh_paths) == 10
exact_paths = fresh_paths | {manifest_path, manifest["workflow_path"]}
assert len(exact_paths) == 12
changed = set(git("diff", "--name-only", base, "HEAD").splitlines())
assert changed == exact_paths, sorted(changed ^ exact_paths)
for path in fresh_paths | {manifest["workflow_path"]}:
    assert subprocess.run(["git", "cat-file", "-e", base + ":" + path],
                          cwd=root, stdout=subprocess.DEVNULL,
                          stderr=subprocess.DEVNULL).returncode != 0, path
    assert git("diff", "--name-status", base, "HEAD", "--", path).split("\t", 1)[0] == "A", path
old_manifest = json.loads(git("show", base + ":" + manifest_path))
comparison = dict(manifest)
comparison["base_commit"] = None
assert old_manifest == comparison and old_manifest["base_commit"] is None
protected = [
    "tools/verify.py", "tools/lean_source.py", "lean/lakefile.lean", "lean/lakefile.toml",
    "lean/lake-manifest.json", "lean/lean-toolchain", "lean/registry.json",
    "lean/registry_policy.json", ".github/workflows/verify.yml", "AGENTS.md",
]
subprocess.run(["git", "diff", "--exit-code", base, "HEAD", "--", *protected],
               cwd=root, check=True)
for path, digest in t.CONTROL_PINS.items():
    assert re.fullmatch(r"[0-9a-f]{64}", digest)
    assert hashlib.sha256(t.regular_bytes(root, path)).hexdigest() == digest, path
helpers = manifest["helper_blobs"]
assert isinstance(helpers, dict) and "preflight.py" in helpers and "run_imported_audits.py" in helpers
for name, blob in helpers.items():
    raw = t.regular_bytes(packet, name)
    assert t.git_blob(raw) == blob, name
    if name.endswith(".py"):
        ast.parse(raw.decode("utf-8"), filename=name)
ast.parse(core_raw.decode("utf-8"), filename="restore_inputs.py")
for row in manifest["targets"]:
    module = row["module"]
    assert set(row) == {"module", "path", "canonical_path", "git_blob", "bytes"}
    assert row["canonical_path"] == t.source_path(module)
    source = t.regular_bytes(root, row["canonical_path"])
    assert source == t.regular_bytes(root, row["path"])
    assert len(source) == row["bytes"] and t.git_blob(source) == row["git_blob"] == t.APPLICATION_BLOBS[module]
    assert [line for line in source.decode("utf-8").splitlines() if line.startswith("import ")] == [
        "import " + name for name in t.APPLICATION_IMPORTS[module]]
    for endpoint in t.APPLICATION_ENDPOINTS[module]:
        assert source.decode("utf-8").count(t.APPLICATION_PUBLIC_TYPES[endpoint] + " := by") == 1, endpoint
    for path in t.build_paths(module):
        assert not (root / path).exists() and not (root / path).is_symlink(), path
for row in manifest["imported_audit_inputs"]:
    raw = t.regular_bytes(root, row["path"])
    assert len(raw) == row["bytes"] and t.git_blob(raw) == row["git_blob"]
    source = raw.decode("utf-8")
    assert len(re.findall(r"^example\b", source, re.MULTILINE)) == len(row["endpoints"])
    assert len(row["full_example_headers"]) == len(row["endpoints"]) == len(row["explicit_arguments"])
    for endpoint, header in zip(row["endpoints"], row["full_example_headers"]):
        expected = re.sub(r"^theorem\s+[A-Za-z0-9_]+", "example", t.APPLICATION_PUBLIC_TYPES[endpoint], count=1)
        assert header == expected and source.count(header + " := by") == 1, endpoint
registry_raw = t.regular_bytes(root, manifest["registry_path"])
assert t.git_blob(registry_raw) == "d50adf71c456631fdd17ad57ab93c56072a39f2a"
registry = t.parse_json(registry_raw, "native9 exact registry")
assert list(registry) == [t.APPLICATION_PROJECT]
entry = registry[t.APPLICATION_PROJECT]
assert entry["roots"] == entry["modules"] == t.APPLICATION_MODULES
assert entry["endpoints"] == t.APPLICATION_AUDITS
assert entry["endpoint_modules"] == {e: m for m in t.APPLICATION_MODULES for e in t.APPLICATION_ENDPOINTS[m]}
print("Exact native9 activation:12 paths;9 new roots/FIRSTs;11 full statements/120 arguments;64 preserved modules448 products;final511. Original239/423 authentication is a later required gate.")

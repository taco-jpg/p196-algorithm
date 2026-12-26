#!/usr/bin/env python3
"""Require the exact25-path corridor22 activation before the sole original285 intake."""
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
assert os.environ["GITHUB_RUN_ATTEMPT"] == "1", "This original input has one intake allocation"
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-native"
spec = importlib.util.spec_from_file_location("corridor22_preflight_input", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
manifest_raw = t.regular_bytes(packet, "candidate-inputs.json")
manifest = t.parse_json(manifest_raw, "corridor22 exact manifest")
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
assert t.APPLICATION_RUNTIME == "serotine90-source35-corridor-twenty-two-source-native"
assert t.APPLICATION_PROJECT == "serotine90_source35_corridor_twenty_two"
assert len(t.APPLICATION_MODULES) == len(set(t.APPLICATION_MODULES)) == 22
assert len(t.APPLICATION_ACCEPTED_MODULES) == len(set(t.APPLICATION_ACCEPTED_MODULES)) == 15
assert not set(t.APPLICATION_MODULES) & set(t.APPLICATION_ACCEPTED_MODULES)
assert len(t.APPLICATION_AUDITS) == len(set(t.APPLICATION_AUDITS)) == 24
arguments = [24,9,22,9,10,30,13,22,20,9,20,19,9,21,9,13,11,13,20,9,24,13,20,13]
assert [t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e] for e in t.APPLICATION_AUDITS] == arguments
assert sum(arguments) == 382
assert t.git_blob(t.regular_bytes(packet, "target_constants.py")) == "c870d40938435d18cebd60da59de5ccb1a3f77a4"
assert manifest["targets"] == t.APPLICATION_SOURCE_INPUTS
assert manifest["imported_audit_inputs"] == t.APPLICATION_IMPORTED_AUDIT_INPUTS
assert [r["module"] for r in manifest["targets"]] == t.APPLICATION_MODULES
assert [r["module"] for r in manifest["imported_audit_inputs"]] == t.APPLICATION_MODULES
assert manifest["registry_key"] == t.APPLICATION_PROJECT
assert manifest["registry_path"] == "lean/registry.d/" + t.APPLICATION_PROJECT + ".json"
assert manifest["workflow_path"] == t.APPLICATION_WORKFLOW
assert t.regular_bytes(root, manifest["workflow_path"]) == t.regular_bytes(packet, "workflow.yml")
limits = manifest["resource_limits"]
assert limits["imported_audit_wall_seconds"] == 900 and limits["audit_file_wall_seconds"] == 60
t.require_bound_parent_spec()
assert manifest["old_original_provider_acquisitions"] == 0
assert manifest["current_parent_acquisitions"] == 1
assert manifest["original279_acquisitions"] == 0 and manifest["original285_acquisitions"] == 1
assert manifest["historical_semantic_controller_calls"] == 0
assert manifest["current_acquisition_carrier"] == t.SPEC["parent"]
assert manifest["current_acquisition_carrier"]["artifact"]["id"] == 17930293016

def git(*args):
    return subprocess.check_output(["git", *args], cwd=root, text=True).strip()

head = git("rev-parse", "HEAD")
assert head == os.environ["GITHUB_SHA"]
assert git("rev-list", "--parents", "-n", "1", "HEAD").split() == [head, base]
manifest_path = (packet / "candidate-inputs.json").relative_to(root).as_posix()
fresh_paths = {r["canonical_path"] for r in manifest["targets"]} | {manifest["registry_path"]}
assert len(fresh_paths) == 23
exact_paths = fresh_paths | {manifest_path, manifest["workflow_path"]}
assert len(exact_paths) == 25
changed = set(git("diff", "--name-only", base, "HEAD").splitlines())
assert changed == exact_paths, sorted(changed ^ exact_paths)
for path in fresh_paths | {manifest["workflow_path"]}:
    assert subprocess.run(["git", "cat-file", "-e", base + ":" + path],
                          cwd=root, stdout=subprocess.DEVNULL,
                          stderr=subprocess.DEVNULL).returncode != 0, path
    assert git("diff", "--name-status", base, "HEAD", "--", path).split("\t", 1)[0] == "A", path
for module, pin in t.APPLICATION_ACCEPTED_SOURCES.items():
    path = t.source_path(module)
    raw = t.regular_bytes(root, path)
    assert t.git_blob(raw) == pin["git_blob"] and len(raw) == pin["bytes"], module
    assert git("rev-parse", base + ":" + path) == pin["git_blob"], module
for pin in t.APPLICATION_OWNER_PINS:
    raw = t.regular_bytes(root, pin["path"])
    assert t.git_blob(raw) == pin["git_blob"]
    assert git("rev-parse", base + ":" + pin["path"]) == pin["git_blob"]
    owner = t.parse_json(raw, "Preserved accepted owner")
    entry = owner["projects"][pin["project"]] if pin["central"] else owner[pin["project"]]
    assert set(pin["modules"]) <= set(entry["modules"])
    for module in entry["modules"]:
        path = t.source_path(module)
        current = t.regular_bytes(root, path)
        assert git("rev-parse", base + ":" + path) == t.git_blob(current), path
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
    assert git("rev-parse", base + ":" + manifest["packet"] + "/" + name) == blob, name
    if name.endswith(".py"):
        ast.parse(raw.decode("utf-8"), filename=name)
ast.parse(core_raw.decode("utf-8"), filename="restore_inputs.py")
assert manifest["genuine_current279_baseline_ledger"]["bytes"] == 11937
assert manifest["retained_accepted_keys"][t.FIVE_TWO] == t.FIVE_TWO_KEY
assert manifest["expected_retained_products"] == 105 and manifest["expected_final_products"] == 259
assert manifest["expected_compiled_cache_modules"] == 21 and manifest["expected_compiled_cache_products"] == 147
assert manifest["expected_protected_modules"] == 36 and manifest["expected_protected_products"] == 252
assert manifest["expected_installed_files_including_genuine_ledger"] == 253
assert manifest["expected_new_builds"] == 1 and manifest["expected_new_build_products"] == 7
assert manifest["expected_first_replays"] == 22
assert manifest["compiled_cache_modules"] == t.APPLICATION_COMPILE_CACHE_MODULES
assert manifest["compiled_cache_product_paths"] == t.APPLICATION_COMPILE_CACHE_PRODUCT_PATHS
assert manifest["new_build_modules"] == t.APPLICATION_NEW_BUILD_MODULES
assert len(t.APPLICATION_COMPILE_CACHE_MODULES) == 21 and len(t.APPLICATION_COMPILE_CACHE_PRODUCT_PATHS) == 147
assert len(t.APPLICATION_NEW_BUILD_MODULES) == 1 and len(t.APPLICATION_NEW_BUILD_PRODUCT_PATHS) == 7
assert len(t.APPLICATION_PROTECTED_MODULES) == 36 and len(t.APPLICATION_PROTECTED_PRODUCT_PATHS) == 252
assert manifest["source_repair_index"] == t.SOURCE_REPAIR_INDEX
assert manifest["source_repair_peer_index"] == t.SOURCE_REPAIR_PEER_INDEX
for row in manifest["targets"]:
    module = row["module"]
    assert set(row) == {"module", "path", "canonical_path", "git_blob", "bytes"}
    assert row["canonical_path"] == t.source_path(module)
    source = t.regular_bytes(root, row["canonical_path"])
    assert source == t.regular_bytes(root, row["path"])
    assert git("rev-parse", base + ":" + row["path"]) == row["git_blob"], row["path"]
    assert len(source) == row["bytes"] and t.git_blob(source) == row["git_blob"] == t.APPLICATION_BLOBS[module]
    assert [line for line in source.decode("utf-8").splitlines() if line.startswith("import ")] == [
        "import " + name for name in t.APPLICATION_IMPORTS[module]]
    for endpoint in t.APPLICATION_ENDPOINTS[module]:
        assert source.decode("utf-8").count(t.APPLICATION_PUBLIC_TYPES[endpoint] + t.APPLICATION_SOURCE_DELIMITERS[endpoint]) == 1, endpoint
    for path in t.build_paths(module):
        assert not (root / path).exists() and not (root / path).is_symlink(), path
for row in manifest["imported_audit_inputs"]:
    raw = t.regular_bytes(root, row["path"])
    assert len(raw) == row["bytes"] and t.git_blob(raw) == row["git_blob"]
    assert git("rev-parse", base + ":" + row["path"]) == row["git_blob"], row["path"]
    source = raw.decode("utf-8")
    assert len(re.findall(r"^example\b", source, re.MULTILINE)) == len(row["endpoints"])
    assert len(row["full_example_headers"]) == len(row["endpoints"]) == len(row["explicit_arguments"])
    for endpoint, header, delimiter in zip(row["endpoints"], row["full_example_headers"],
                                           row["proof_delimiters"], strict=True):
        expected = re.sub(r"^theorem\s+[A-Za-z0-9_]+", "example", t.APPLICATION_PUBLIC_TYPES[endpoint], count=1)
        assert header == expected and delimiter == t.APPLICATION_AUDIT_DELIMITERS[endpoint]
        assert source.count(header + delimiter) == 1, endpoint
registry_raw = t.regular_bytes(root, manifest["registry_path"])
assert t.git_blob(registry_raw) == "70794ade0c79891d5177c8f703eba0b1626d659f"
registry = t.parse_json(registry_raw, "corridor22 exact registry")
assert list(registry) == [t.APPLICATION_PROJECT]
entry = registry[t.APPLICATION_PROJECT]
assert entry["roots"] == entry["modules"] == t.APPLICATION_MODULES
assert entry["endpoints"] == t.APPLICATION_AUDITS
assert entry["endpoint_modules"] == {e: m for m in t.APPLICATION_MODULES for e in t.APPLICATION_ENDPOINTS[m]}
print("Corridor22 recovery activation:25 paths;one repaired build;22 FIRSTs;24 full statements/382 arguments;105 accepted plus147 compiled-only products;252 protected before/final259. Whole original285 custody, unchanged accepted279 authority and genuine11937-byte ledger remain required.")

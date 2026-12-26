#!/usr/bin/env python3
"""Require the exact12-path next9 activation before the sole bound future-parent intake."""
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
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/source35-correlated-zero-prefix-nine-source-native"
spec = importlib.util.spec_from_file_location("correlated_zero_prefix9_preflight_input", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
manifest_raw = t.regular_bytes(packet, "candidate-inputs.json")
manifest = t.parse_json(manifest_raw, "next9 exact manifest")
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
assert t.APPLICATION_RUNTIME == "serotine90-source35-correlated-zero-prefix-nine-source-native"
assert t.APPLICATION_PROJECT == "serotine90_source35_correlated_zero_prefix_nine"
assert len(t.APPLICATION_MODULES) == len(set(t.APPLICATION_MODULES)) == 9
assert len(t.APPLICATION_ACCEPTED_MODULES) == len(set(t.APPLICATION_ACCEPTED_MODULES)) == 37
assert not set(t.APPLICATION_MODULES) & set(t.APPLICATION_ACCEPTED_MODULES)
assert len(t.APPLICATION_AUDITS) == len(set(t.APPLICATION_AUDITS)) == 10
arguments = [10,9,13,24,13,24,13,11,13,13]
assert [t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e] for e in t.APPLICATION_AUDITS] == arguments
assert sum(arguments) == 143
assert t.git_blob(t.regular_bytes(packet, "target_constants.py")) == "3bb430cdb7e663421da741247bdf694b163f7bea"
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
assert manifest["old_parent_reacquisitions"] == 0
assert manifest["historical_semantic_controller_calls"] == 0
assert manifest["current_acquisition_carrier"] == t.SPEC["parent"]
assert manifest["current_acquisition_carrier"]["artifact"] == t.SPEC["parent"]["artifact"]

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
assert isinstance(manifest["genuine_parent_ledger"], dict)
assert manifest["genuine_parent_ledger"] == t.SPEC["raw_members"]["ledger"]["record"]
assert type(manifest["genuine_parent_ledger"]["bytes"]) is int and manifest["genuine_parent_ledger"]["bytes"] > 0
assert manifest["retained_accepted_keys"] == t.SPEC["measured_parent_authority"]["accepted_module_keys"]
assert isinstance(manifest["retained_accepted_keys"], dict) and len(manifest["retained_accepted_keys"]) == 37
assert all(manifest["retained_accepted_keys"][m] == key for m, key in t.HISTORICAL_ACCEPTED15_KEYS.items())
assert manifest["expected_retained_modules"] == manifest["expected_protected_modules"] == 37
assert manifest["expected_retained_products"] == manifest["expected_protected_products"] == 259
assert manifest["expected_installed_files_including_genuine_ledger"] == 260
assert manifest["expected_new_modules"] == manifest["expected_new_builds"] == manifest["expected_first_replays"] == 9
assert manifest["expected_fresh_products"] == 63 and manifest["expected_final_products"] == 322
assert manifest["expected_full_endpoints"] == 10 and manifest["expected_explicit_arguments"] == 143
assert manifest["source_assembly_index"] == t.SOURCE_ASSEMBLY_INDEX
assert manifest["source_assembly_review_index"] == t.SOURCE_ASSEMBLY_PEER
assert manifest["foundation_key_must_remain_absent"] is True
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
assert t.git_blob(registry_raw) == "019b1f96b13ce4671b88523ecc26ab6ddb6d2f0a"
registry = t.parse_json(registry_raw, "next9 exact registry")
assert list(registry) == [t.APPLICATION_PROJECT]
entry = registry[t.APPLICATION_PROJECT]
assert entry["roots"] == entry["modules"] == t.APPLICATION_MODULES
assert entry["endpoints"] == t.APPLICATION_AUDITS
assert entry["endpoint_modules"] == {e: m for m in t.APPLICATION_MODULES for e in t.APPLICATION_ENDPOINTS[m]}
print("Next9 activation:12 paths;9 builds;9 FIRSTs;10 full statements/143 arguments;37 accepted parent modules/259 protected products;322 final. The whole successful parent carrier, entire genuine measured ledger and unchanged prior sources remain required.")

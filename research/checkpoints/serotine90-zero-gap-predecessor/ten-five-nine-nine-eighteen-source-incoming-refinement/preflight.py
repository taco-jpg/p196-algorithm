#!/usr/bin/env python3
"""Pin eighteen-source full29 targets and original235 eleven-compiled admission over exact old315 custody."""
import ast
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess

root = Path(".")
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement"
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
assert len(manifest) == 39
assert manifest["acquisition_carrier"] == t.carrier_metadata()
assert manifest["source_peer_indexes"] == [*t.SOURCE_PEER_INDEXES, t.SOURCE_REPAIR_PEER, *t.CURRENT235_REPAIR_PEERS]
assert len(manifest["source_peer_indexes"]) == 16
extra_pins = {
    "admit_compiled223.py": "d3bff2e0cbbc0529031baf05108c1d4f52c07c8c",
    "resume_compiled223.py": "b88f078bfdf99218be9033de2a70abdcade19be8",
}
for name, blob in extra_pins.items():
    assert git("hash-object", str(packet / name)) == blob, name
admission_spec = importlib.util.spec_from_file_location("pinned_original235_admission_preflight",
                                                     packet / "admit_compiled223.py")
assert admission_spec is not None and admission_spec.loader is not None
admission = importlib.util.module_from_spec(admission_spec)
admission_spec.loader.exec_module(admission)
admission.require_bound_admission()
assert admission.SPEC["current_core"] == {
    "git_blob": manifest["restorer_source_git_blob"],
    "target_git_blob": t.git_blob((packet / "target_constants.py").read_bytes()),
    "registry_git_blob": t.git_blob((root / manifest["registry_path"]).read_bytes()),
}
assert admission.SPEC["modules"] == t.APPLICATION_MODULES
assert admission.SPEC["current_source_blobs"] == t.APPLICATION_BLOBS
assert len(admission.SPEC["selected_modules"]) == 11
assert len(admission.SPEC["selected_product_paths"]) == 77
assert len(admission.SPEC["rejected_partial_product_paths"]) == 2
assert admission.SPEC["future_carrier"]["native_outcomes_required"] is False
assert admission.SPEC["future_carrier"]["original231_view"] == "original/compiled231-carrier/"
assert admission.SPEC["future_carrier"]["original223_view"] == "original/compiled231-carrier/original/compiled223-carrier/"
assert admission.SPEC["future_carrier"]["original208_view"] == "original/compiled231-carrier/original/compiled223-carrier/original/compiled215-carrier/original/compiled211-carrier/original/carrier211/original/continuation202/"
for name in ("path", "target_path"):
    source_path = admission.SPEC["reader_authority"][name]
    pin_name = "git_blob" if name == "path" else "target_git_blob"
    assert git("hash-object", source_path) == admission.SPEC["reader_authority"][pin_name]
# These current-file comparisons are reachable through the immutable six-source reader.
# Check them before any archive acquisition; they are not archived-only helpers.
for name, blob in t.CONTINUATION_PRODUCER["fixed_source_files"].items():
    assert git("hash-object", name) == blob, name
assert manifest["donors"] == [t.producer_metadata(tag) for tag in t.PRODUCER_TAGS]
assert t.PRODUCER_TAGS == ["continuation202"]
assert manifest["accepted_dependencies"] == t.APPLICATION_ACCEPTED_KEYS
assert manifest["imported_dependencies"] == t.APPLICATION_IMPORTED_KEYS
assert len(t.APPLICATION_ACCEPTED_MODULES) == 45 and len(t.APPLICATION_IMPORTED_MODULES) == 3
assert manifest["dependency_donors"] == t.APPLICATION_MODULE_DONORS
assert manifest["live_ledger_donor"] == "continuation202"
assert manifest["known_absent_accepted_ledger_keys"] == t.APPLICATION_KNOWN_ABSENT_KEYS
assert manifest["additional_ledger_membership"] == "OBSERVE_AUTHENTICATED_ORIGINAL_LEDGER_NO_INSERTION"
assert manifest["expected_fresh_modules"] == manifest["expected_fresh_replays"] == 18
assert manifest["expected_audited_endpoints"] == len(t.APPLICATION_AUDITS) == 29
assert manifest["audit_explicit_argument_counts"] == t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS
assert list(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values()) == [13, 10, 10, 12, 9, 9, 23, 10, 10, 6, 11, 23, 10, 10, 8, 23, 10, 10, 5, 5, 8, 23, 10, 10, 23, 0, 0, 10, 10]
assert sum(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values()) == 321
assert manifest["expected_imported_project_modules"] == 3
assert manifest["expected_restored_project_modules"] == 45
assert manifest["expected_original_product_count"] == 315
assert manifest["expected_installed_file_count"] == 316
assert [row["module"] for row in manifest["targets"]] == t.APPLICATION_MODULES
assert len(manifest["targets"]) == 18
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
assert len(t.APPLICATION_OWNER_PINS) == 24
assert sum(name.endswith(".lean") for name in t.APPLICATION_OWNER_PINS) == 0
assert sum(name.endswith(".json") for name in t.APPLICATION_OWNER_PINS) == 24
for name, blob in t.APPLICATION_OWNER_PINS.items():
    assert git("hash-object", name) == blob, name
assert manifest["ownership_file_donors"] == t.APPLICATION_OWNER_DONORS
assert manifest["support_file_blobs"] == t.APPLICATION_SUPPORT_FILES
assert len(t.APPLICATION_AUTHORITY_HELPERS) == 12
assert manifest["authority_helper_blobs"] == {
    row["path"]: row["git_blob"] for row in t.APPLICATION_AUTHORITY_HELPERS.values()}
for name, blob in t.APPLICATION_SUPPORT_FILES.items():
    assert git("hash-object", name) == blob, name
for row in t.APPLICATION_AUTHORITY_HELPERS.values():
    assert git("hash-object", row["path"]) == row["git_blob"], row["path"]
python_paths = [packet / name for name in
                ("restore_inputs.py", "preflight.py", "check.py", "collect_evidence.py", "run_imported_audits.py",
                 "admit_compiled223.py", "resume_compiled223.py")]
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
assert manifest["imported_audit_inputs"] == t.APPLICATION_IMPORTED_AUDIT_INPUTS
assert [row["module"] for row in t.APPLICATION_IMPORTED_AUDIT_INPUTS] == t.APPLICATION_MODULES
for row in t.APPLICATION_IMPORTED_AUDIT_INPUTS:
    raw = (root / row["path"]).read_bytes()
    assert t.git_blob(raw) == row["git_blob"]
    text = raw.decode("utf-8")
    assert len(re.findall(r"^example\b",text,re.MULTILINE)) == len(row["endpoints"])
    for endpoint in row["endpoints"]:
        header = re.sub(r"^theorem\s+[A-Za-z0-9_]+","example",t.APPLICATION_PUBLIC_TYPES[endpoint],count=1)
        assert text.count(header + " := by") == 1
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
print("Exact eighteen-source10599:11 reused original235 compiled sets/7 remaining builds/18 FIRST replays/29 full endpoints/321 arguments;3 old imports/45 restored/315 accepted products plus77 pending products;392 protected before/final441; one authenticated original235 carrier with nested231/223/218/215/211/208 and genuine7514 ledger.")

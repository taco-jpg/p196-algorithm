#!/usr/bin/env python3
"""Pin thirteen full targets plus one exact213 carrier retaining original194 compiles."""
import ast
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess

root = Path(".")
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion"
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
assert t.PRODUCER_TAGS == ["uniform", "history", "centralone", "actual1359"]
assert manifest["accepted_dependencies"] == t.APPLICATION_ACCEPTED_KEYS
assert manifest["imported_dependencies"] == t.APPLICATION_IMPORTED_KEYS
assert len(t.APPLICATION_ACCEPTED_MODULES) == 38 and len(t.APPLICATION_IMPORTED_MODULES) == 29
assert manifest["dependency_donors"] == t.APPLICATION_MODULE_DONORS
assert manifest["live_ledger_donor"] == "centralone"
assert manifest["known_absent_accepted_ledger_keys"] == t.APPLICATION_KNOWN_ABSENT_KEYS
assert manifest["additional_ledger_membership"] == "OBSERVE_AUTHENTICATED_ORIGINAL_LEDGER_NO_INSERTION"
assert manifest["expected_fresh_modules"] == manifest["expected_fresh_replays"] == 13
assert manifest["expected_audited_endpoints"] == len(t.APPLICATION_AUDITS) == 20
assert manifest["audit_explicit_argument_counts"] == t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS
assert list(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values()) == [12, 23, 22, 26, 0, 30, 12, 21, 23, 26, 0, 28, 12, 19, 12, 27, 28, 28, 12, 12]
assert sum(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values()) == 373
continuation_pins = {
    "restore_inputs.py": "f18dcb2edadc2cf77ada05a39c506521bb8a01d4",
    "admit_compiled194.py": "6a3b686e780f419f8fa6d07aa9472987b4a598ac",
    "fetch_original213.py": "3e6cf870a911c86303f2e4651053e6f44426ca63",
    "validate_carrier213.py": "39f0ce33ee1e24ed800135a4e300e473a1598965",
    "resume_compiled213.py": "f3a2be535642f4f56c49150db682c1e19332f39f"
}
for name, pin in continuation_pins.items():
    assert git("hash-object", str(packet / name)) == pin, name
admission_spec = importlib.util.spec_from_file_location("original194_source_scope", packet / "admit_compiled194.py")
assert admission_spec is not None and admission_spec.loader is not None
admission = importlib.util.module_from_spec(admission_spec)
admission_spec.loader.exec_module(admission)
assert admission.SPEC["source_commit"] == "0a6e30063abfc331bfc95bf48b8fde196e8e4e3e"
assert admission.SPEC["run_id"] == 51881813141 and admission.SPEC["run_attempt"] == 1
assert admission.SPEC["artifact"]["id"] == 17887531874
assert admission.SPEC["current_core_git_blob"] == continuation_pins["restore_inputs.py"]
assert admission.SPEC["current_targets_git_blob"] == "1e851b0cfbacb8cc3a2301cdc843719eb13851b6"
assert admission.SPEC["current_source_blobs"] == t.APPLICATION_BLOBS
carrier_spec = importlib.util.spec_from_file_location("original213_carrier_source_scope", packet / "validate_carrier213.py")
assert carrier_spec is not None and carrier_spec.loader is not None
carrier = importlib.util.module_from_spec(carrier_spec)
carrier_spec.loader.exec_module(carrier)
assert carrier.SPEC213["source_commit"] == "c2d5f8ca8374eb025298a518dc49a11cbd6a3384"
assert carrier.SPEC213["run_id"] == 51904249085 and carrier.SPEC213["run_attempt"] == 1
assert carrier.SPEC213["artifact"]["id"] == 17895183389
assert carrier.SPEC213["expected_bound_payloads"] == 18887
assert carrier.SPEC213["nested194_prefix"] == "original/compiled194/"
assert carrier.SPEC213["current_core_git_blob"] == continuation_pins["restore_inputs.py"]
assert carrier.SPEC213["current_admission_git_blob"] == continuation_pins["admit_compiled194.py"]
assert carrier.SPEC213["current_targets_git_blob"] == admission.SPEC["current_targets_git_blob"]
assert carrier.SPEC213["selected_current_source_blobs"] == t.APPLICATION_BLOBS
assert carrier.SPEC213["scope"]["before_products"] == 294
assert carrier.SPEC213["scope"]["final_products"] == 357
assert carrier.SPEC213["scope"]["first_replays"] == 13
assert carrier.SPEC213["scope"]["full_source_endpoints"] == 20
assert carrier.SPEC213["scope"]["explicit_arguments"] == 373
assert carrier.SPEC213["original_after294_claimed"] is False
assert admission.SPEC["modules"] == t.APPLICATION_MODULES
assert len(admission.SPEC["selected_modules"]) == 4
assert len(admission.SPEC["selected_product_paths"]) == 28
assert len(set(t.APPLICATION_MODULES) - set(admission.SPEC["selected_modules"])) == 9
for module in admission.SPEC["selected_modules"]:
    assert t.APPLICATION_BLOBS[module] == admission.SPEC["source_blobs"][module]
assert set(admission.SPEC["selected_product_paths"]) == {
    name for module in admission.SPEC["selected_modules"] for name in t.build_paths(module)}
assert not (set(admission.SPEC["selected_product_paths"])
            & set(admission.SPEC["rejected_partial_product_paths"]))
assert manifest["expected_imported_project_modules"] == 29
assert manifest["expected_restored_project_modules"] == 38
assert manifest["expected_original_product_count"] == 266
assert manifest["expected_installed_file_count"] == 267
assert [row["module"] for row in manifest["targets"]] == t.APPLICATION_MODULES
assert len(manifest["targets"]) == 13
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
assert len(t.APPLICATION_OWNER_PINS) == 23
assert sum(name.endswith(".lean") for name in t.APPLICATION_OWNER_PINS) == 0
assert sum(name.endswith(".json") for name in t.APPLICATION_OWNER_PINS) == 23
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
                ("restore_inputs.py", "preflight.py", "check.py", "collect_evidence.py", "run_imported_audits.py",
                 "admit_compiled194.py", "resume_compiled213.py", "fetch_original213.py",
                 "validate_carrier213.py")]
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
print("Exact outer-five13/13/20 gate;373 arguments;29 imports/38 accepted/266 products/267 files/23 owners. One original213 archive retains the complete original194 and supplies28 unchanged compiled products; only9 builds remain. All13 FIRSTs/20 full audits remain required, with294 real pre-native fingerprints and357 final imported-audit fingerprints. Genuine6535 ledger; no failed partial product admission.")

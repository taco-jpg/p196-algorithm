#!/usr/bin/env python3
"""Pin exact13 targets, one226 carrier,35 reused products and unchanged streamed limits."""
import ast
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess

root = Path(".")
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/thirteen-post220-streamed"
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
    "restore_inputs.py": "d28340f27f6269bfad577e0cb0445e0f28ee5251",
    "target_constants.py": "e1d65b4bf29c953407b1fbe92306e664f4ba0e68",
    "admit_compiled220.py": "e5fd9232a2ea94992a59b46727403a80381ac303",
    "fetch_original226.py": "6ac2b1fd48f09ed182b49390a125efcd02f75049",
    "resume_compiled220.py": "17634e767813df45aa6ed0e489d4dd74d42814d7",
    "original226-carrier-spec.json": "a6db82ad66c418d3b6fb3e939420161c1c5c8329",
    "streamed_build.py": "182eed4f2074b0cc81ffab4bcbd9a8c8957428b7"
}
for name, pin in continuation_pins.items():
    path = packet / name
    assert path.is_file() and not path.is_symlink()
    assert git("hash-object", str(path)) == pin, name
admission_spec = importlib.util.spec_from_file_location("post220_source_scope", packet / "admit_compiled220.py")
assert admission_spec is not None and admission_spec.loader is not None
admission = importlib.util.module_from_spec(admission_spec)
admission_spec.loader.exec_module(admission)
admission.require_current(t)
a = admission.SPEC
assert a["original226"]["source_commit"] == "de9abecd9236070ec56dc535d1d87af15e9f682f"
assert a["original226"]["run_id"] == 51921126532 and a["original226"]["run_attempt"] == 1
assert a["original226"]["artifact"]["id"] == 17901178292
assert a["expected226_payloads"] == 19527 and a["expected220_payloads"] == 19494
assert a["nested220_prefix"] == "original/original220/"
assert a["nested213_prefix"] == "original/compiled213/" and a["nested194_prefix"] == "original/compiled194/"
assert a["original220"]["run_id"] == 51911546745
assert a["current_core_git_blob"] == continuation_pins["restore_inputs.py"]
assert a["current_targets_git_blob"] == continuation_pins["target_constants.py"]
assert a["scope"] == {"old_modules":38,"old_imports":29,"old_products":266,"old_installed_files":267,
                      "owners":23,"reused_modules":5,"reused_products":35,"remaining_builds":8,
                      "before_products":301,"first_replays":13,"full_endpoints":20,"explicit_arguments":373,"final_products":357}
assert a["historical_after294_claimed"] is False
assert a["original220_failed_module"] is None and a["original220_compiler_location"] is None
assert [row["module"] for row in a["sources"]] == t.APPLICATION_MODULES
assert {row["module"]:row["git_blob"] for row in a["sources"]} == t.APPLICATION_BLOBS
assert {row["module"]:row["imports"] for row in a["sources"]} == t.APPLICATION_IMPORTS
assert len(admission.SELECTED) == 5 and len(admission.PRODUCT_PINS) == 35
assert set(admission.PRODUCT_PINS) == {name for module in admission.SELECTED for name in t.build_paths(module)}
assert set(a["pending_modules"]) == set(t.APPLICATION_MODULES) - set(admission.SELECTED)
assert len(a["pending_modules"]) == 8
available = set(admission.SELECTED)
for module in a["pending_modules"]:
    assert all(dep not in t.APPLICATION_MODULES or dep in available for dep in t.APPLICATION_IMPORTS[module])
    available.add(module)
stream = json.loads((packet / "streamed-build-spec.json").read_bytes())
assert stream["base_commit"] == base and stream["controller_integration_complete"] is True
unbound = dict(stream)
unbound["base_commit"] = None
assert t.git_blob((json.dumps(unbound, indent=2) + "\n").encode()) == a["stream_spec_unbound_git_blob"]
assert stream["sources"] == a["sources"] and stream["retained_product_sets"] == a["retained_product_sets"]
assert stream["pending_modules"] == a["pending_modules"] and stream["original_ledger"] == a["original_ledger"]
assert stream["resources"] == a["resources"] == {
    "overall_wall_seconds":1800,"internal_work_seconds":1790,"child_terminate_grace_seconds":5,
    "virtual_memory_kib":8388608,"lean_num_threads":1}
assert manifest["resource_limits"] == {"restore_wall_seconds":300,"native_wall_seconds":1800,
    "native_cpu_seconds":1800,"virtual_memory_kib":8388608,"imported_audit_wall_seconds":900,
    "audit_file_wall_seconds":60,"lean_num_threads":1}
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
                 "admit_compiled220.py", "resume_compiled220.py", "fetch_original226.py",
                 "streamed_build.py")]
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
print("Exact post220 13/13/20/373 gate;29 imports/38 accepted/266 products/267 files/23 owners. One original226 DATA carrier retains220/213/194 once;35 genuine compiled products remain unchanged,8 builds remain,301 real pre-native fingerprints and357 final fingerprints are required. The13 canonical paths plus registry must be absent in the bound retirement base. No compiler location or historical after snapshot is invented.")

#!/usr/bin/env python3
"""Restore only the exact accepted Foundation inputs for the six-control gate.

Run from the repository root:
  python3 -B research/checkpoints/serotine90-zero-gap-predecessor/empty-collar/restore_inputs.py DONOR RECEIPT

DONOR is the extracted serotine90-second-growth-evidence-51667518395-1
artifact (runtime directory serotine90-empty-collar-donor). This script validates
the used extracted bytes; the workflow separately pins the downloaded ZIP.
Only seven existing Foundation products and the byte-for-byte donor ledger
are installed. No source, verifier, parser, toolchain, AGENTS.md, registry,
or workflow is changed. No compiler, Lake command, or replay is invoked.
"""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import sys

sys.dont_write_bytecode = True

FOUNDATION = "P196.Foundations.LychrelDigitSums"
TARGET = "P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarControls"
ENDPOINT = TARGET + ".six_markers_have_physical_controls"
REGISTRY_KEY = "Actual196ZeroGapEmptyCollarControls"
TOOLCHAIN = "leanprover/lean4:v4.19.0"
DONOR_COMMIT = "931e8cd0ed16957f8d75c3ca447caec9a4abc021"
ORIGINAL_COMMIT = "92af573a93dc23479019fd189ca711318fb086a1"
ACCEPTED_KEY = "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7"
FOUNDATION_SOURCE_BLOB = "8a865176625283648a8a20dd2411ed77670eb0a2"
TARGET_SOURCE_BLOB = "6b382f320f878f7d81129d8164208adb7ccd4358"
FOUNDATION_SOURCE_PIN = (
    218799, "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57")
FOUNDATION_OUTPUT_PINS = [
    (13922984, "a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4"),
    (19, "685055c8ebd2028fff2c61684866d8d9cf49292e1ccb36a14e591ffa5c003323"),
    (197148, "115a7e1d0aebc045f0851b2442b12c1aa57c85486340a6f461e516e7a02bb758"),
    (19, "206174dbe6c764b73aa5e876a53115820637531e2c410a93af886b23313c1daf"),
    (24198, "9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea"),
    (531975, "a5ad3516b4bb7c824849a4afce160364bfd29167a1bdf29f2ac1d6de9502412e"),
    (20, "e129d282f01f0d4470895071d9dafb329ad1d8576a47c5acc01400e4eba21aa1"),
]
CONTROL_PINS = {
    "lean/lean-toolchain": "55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea",
    "tools/verify.py": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
    "tools/lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764",
}
CONTROLS = [
    "lean/lean-toolchain", "lean/lakefile.toml", "lean/lake-manifest.json",
    "tools/verify.py", "tools/lean_source.py",
]
LEDGER = "lean/.lake/kernel-replay-ok.json"
ORIGINAL_REPORT = "original/92af-active-verification.json"
ORIGINAL_REPORT_PIN = (
    4009636, "8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d")
CHECKPOINT = "research/checkpoints/serotine90-zero-gap-predecessor/empty-collar"
MANIFEST = CHECKPOINT + "/candidate-inputs.json"
RESTORER = CHECKPOINT + "/restore_inputs.py"
TARGET_CHECKPOINT = CHECKPOINT + "/ZeroGapEmptyCollarControls.lean.txt"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def record(data):
    return {"bytes": len(data), "sha256": sha(data)}


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def source_path(module):
    return "lean/" + module.replace(".", "/") + ".lean"


def object_stem(module):
    return "lean/.lake/build/lib/lean/" + module.replace(".", "/")


def build_paths(module):
    stem = object_stem(module)
    ir = "lean/.lake/build/ir/" + module.replace(".", "/")
    return [stem + suffix for suffix in
            (".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace")] + [
                ir + ".c", ir + ".c.hash"]


def safe_path(base, relative):
    parts = Path(relative).parts
    require(parts and not Path(relative).is_absolute(), "Invalid relative path")
    require(".." not in parts, "Parent traversal rejected")
    current = base
    for part in parts:
        current = current / part
        require(not current.is_symlink(), "Symlink rejected: " + relative)
    return current


def regular_bytes(base, relative):
    path = safe_path(base, relative)
    require(path.is_file(), "Missing regular file: " + relative)
    return path.read_bytes()


def check_pin(data, pin, label):
    size, digest = pin
    require(len(data) == size, "Size mismatch: " + label)
    require(sha(data) == digest, "SHA256 mismatch: " + label)


def check_record(data, row, label):
    require(isinstance(row, dict), "Invalid file binding: " + label)
    check_pin(data, (row["bytes"], row["sha256"]), label)


def parse_json(data, label):
    value = json.loads(data)
    require(isinstance(value, dict), "JSON object required: " + label)
    return value


def replay_key(olean, trace):
    return sha(TOOLCHAIN.encode() + olean + trace)


def validate_report(report, commit):
    require(report["schema"] == 1, "Unexpected canonical report schema")
    require(report["source_commit"] == commit, "Canonical source commit mismatch")
    require(report["toolchain"] == TOOLCHAIN, "Canonical toolchain mismatch")
    require(report["status"] == "passed", "Canonical report did not pass")
    require(report["errors"] == [], "Canonical report contains errors")
    require(set(report["allowed_axioms"]) == AXIOMS, "Canonical axiom policy mismatch")
    require(report["verification_script_sha256"] == CONTROL_PINS["tools/verify.py"],
            "Canonical verifier hash mismatch")
    require(report["verification_support_sha256"]["lean_source.py"]
            == CONTROL_PINS["tools/lean_source.py"], "Source parser hash mismatch")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        row = report["phases"][phase]
        require(row["status"] == "passed", "Canonical phase failed: " + phase)
        require(row.get("errors", []) == [], "Canonical phase errors: " + phase)
    require(report["phases"]["build"]["returncode"] == 0, "Canonical build failed")
    require(report["phases"]["kernel_replay"]["incomplete_count"] == 0,
            "Canonical replay incomplete")


def write_receipt(path, state):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".writing")
    require(not temporary.exists() and not temporary.is_symlink(),
            "Receipt temporary path already exists")
    with temporary.open("x", encoding="utf-8") as stream:
        json.dump(state, stream, indent=2, sort_keys=True)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temporary, path)


def install_exact(root, relative, data):
    dest = safe_path(root, relative)
    if dest.exists():
        require(dest.is_file() and dest.read_bytes() == data,
                "Different preexisting destination: " + relative)
    else:
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open("xb") as stream:
            stream.write(data)
    require(regular_bytes(root, relative) == data, "Installed readback mismatch: " + relative)



def manifest_target(manifest):
    require(isinstance(manifest.get("targets"), list)
            and len(manifest["targets"]) == 1, "Exactly one EmptyCollarControls target is required")
    target = manifest["targets"][0]
    require(isinstance(target, dict), "Target must be an object")
    require(target["module"] == TARGET, "Unexpected target module")
    require(target["source_path"] == source_path(TARGET), "Unexpected target source path")
    require(target["source_git_blob"] == TARGET_SOURCE_BLOB, "Unreviewed target source blob")
    require(target["source_checkpoint_path"] == TARGET_CHECKPOINT,
            "Unexpected target checkpoint path")
    require(target["imports"] == [FOUNDATION], "Target import manifest mismatch")
    require(target["endpoints"] == [ENDPOINT] and manifest["endpoints"] == [ENDPOINT],
            "Target endpoint manifest mismatch")
    require(manifest["accepted_dependencies"] == {FOUNDATION: ACCEPTED_KEY},
            "Accepted dependency manifest mismatch")
    base = manifest["base_commit"]
    require(isinstance(base, str) and len(base) == 40
            and all(c in "0123456789abcdef" for c in base), "Invalid base commit")
    for key in ("registry_path", "registry_key", "workflow_path"):
        require(isinstance(manifest[key], str) and bool(manifest[key]),
                "Missing manifest field: " + key)
    require(manifest["registry_key"] == REGISTRY_KEY, "Unexpected target registry key")
    return target


def agent_snapshots(root, file_names):
    present, absent = {}, set()
    for name in file_names:
        parent = Path(name).parent
        while True:
            relative = str(parent / "AGENTS.md")
            path = safe_path(root, relative)
            if path.exists():
                present[relative] = regular_bytes(root, relative)
            else:
                absent.add(relative)
            if parent == Path("."):
                break
            parent = parent.parent
    return present, sorted(absent)


def main():
    require(len(sys.argv) == 3, "Usage: restore_inputs.py DONOR RECEIPT")
    donor_arg, receipt = map(Path, sys.argv[1:])
    require(not donor_arg.is_symlink(), "Donor directory is a symlink")
    donor = donor_arg.resolve(strict=True)
    root = Path.cwd().resolve(strict=True)
    require(donor.is_dir(), "Extracted artifact directory required")
    receipt = receipt.absolute()
    require(not receipt.exists() and not receipt.is_symlink(), "Receipt already exists")
    state = {
        "schema": "serotine90-empty-collar-accepted-input-intake-v1",
        "status": "VALIDATING_EXTRACTED_ARTIFACT",
        "carrier_commit": os.environ.get("GITHUB_SHA"),
        "target_modules": [TARGET],
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
        "compiler_invocations": 0, "lake_build_invocations": 0,
        "kernel_replay_invocations": 0, "new_mathematical_results": 0,
        "receipt": str(receipt),
        "donor": {
            "artifact_id": 17801338631, "run_id": 51667518395, "run_attempt": 1,
            "artifact_name": "serotine90-second-growth-evidence-51667518395-1",
            "source_commit": DONOR_COMMIT,
            "expected_zip_sha256":
                "9fe23c146e0c799b8ab9fd3ed8f1a72ef87ca8e91bf5f7b2c764114a4cd70c5b",
            "expected_zip_member_count": 89, "expected_file_binding_count": 88,
        },
        "download_integrity_scope":
            "The ZIP digest and member count are provenance expectations, not checks "
            "performed by this extracted-directory reader. The workflow must verify "
            "the exact downloaded archive. This script verifies every used payload.",
    }
    write_receipt(receipt, state)
    try:
        manifest_bytes = regular_bytes(root, MANIFEST)
        manifest = parse_json(manifest_bytes, MANIFEST)
        target = manifest_target(manifest)
        state["candidate_manifest"] = {"path": MANIFEST, **record(manifest_bytes)}
        state["candidate_base_commit"] = manifest["base_commit"]
        state["registry_path"] = manifest["registry_path"]
        state["registry_key"] = manifest["registry_key"]
        state["workflow_path"] = manifest["workflow_path"]
        state["endpoints"] = [ENDPOINT]

        raw_bindings = regular_bytes(donor, "artifact-bindings.json")
        bindings = parse_json(raw_bindings, "artifact-bindings.json")
        require(bindings["source_commit"] == DONOR_COMMIT, "Wrong donor source commit")
        require(str(bindings["run_id"]) == "51667518395", "Wrong donor run")
        require(str(bindings["run_attempt"]) == "1", "Wrong donor run attempt")
        require(bindings["missing"] == [], "Donor evidence has missing files")
        require(isinstance(bindings["files"], dict) and len(bindings["files"]) == 88,
                "Unexpected donor file-binding coverage")
        state["donor"]["bindings"] = record(raw_bindings)

        build_names = build_paths(FOUNDATION)
        target_outputs = build_paths(TARGET)
        names = CONTROLS + [LEDGER, ORIGINAL_REPORT, source_path(FOUNDATION)] + build_names
        payload = {}
        for name in names:
            data = regular_bytes(donor, name)
            check_record(data, bindings["files"][name], "Donor: " + name)
            payload[name] = data
        state["donor"]["used_files"] = {name: record(data) for name, data in payload.items()}
        for name in target_outputs:
            require(name not in bindings["files"] and not safe_path(donor, name).exists(),
                    "New target output appears in donor: " + name)

        for name, wanted in CONTROL_PINS.items():
            require(sha(payload[name]) == wanted, "Protected control pin mismatch: " + name)
        require(payload["lean/lean-toolchain"].decode().strip() == TOOLCHAIN,
                "Toolchain file mismatch")
        check_pin(payload[source_path(FOUNDATION)], FOUNDATION_SOURCE_PIN, "Foundation source")
        require(git_blob(payload[source_path(FOUNDATION)]) == FOUNDATION_SOURCE_BLOB,
                "Foundation source Git blob mismatch")
        require(len(build_names) == 7 and len(FOUNDATION_OUTPUT_PINS) == 7,
                "Unexpected accepted-product count")
        for name, pin in zip(build_names, FOUNDATION_OUTPUT_PINS):
            check_pin(payload[name], pin, name)
        key = replay_key(payload[object_stem(FOUNDATION) + ".olean"],
                         payload[object_stem(FOUNDATION) + ".trace"])
        require(key == ACCEPTED_KEY, "Foundation object/trace acceptance key mismatch")

        check_pin(payload[ORIGINAL_REPORT], ORIGINAL_REPORT_PIN, "Original full 92af report")
        original = parse_json(payload[ORIGINAL_REPORT], ORIGINAL_REPORT)
        validate_report(original, ORIGINAL_COMMIT)
        require(original["mode"] == "full" and original["base"] is None,
                "Original report is not the full 92af gate")
        replay = original["phases"]["kernel_replay"]
        require(original["phases"]["build"]["selected_module_count"] == 6784
                and replay["module_count"] == 6784
                and replay["accepted_unchanged_count"] == 6321
                and replay["requested_replay_count"] == 463,
                "Original full-report verification scope mismatch")
        require(original["phases"]["axioms"]["endpoint_entries_checked"] == 12031,
                "Original full-report endpoint count mismatch")
        require(replay["accepted_module_keys"][FOUNDATION] == ACCEPTED_KEY,
                "Original accepted Foundation key mismatch")
        require(original["source_modules_sha256"][FOUNDATION]
                == sha(payload[source_path(FOUNDATION)]),
                "Original accepted Foundation source mismatch")
        ledger = parse_json(payload[LEDGER], "Original donor ledger")
        if FOUNDATION in ledger:
            require(ledger[FOUNDATION] == ACCEPTED_KEY, "Conflicting donor Foundation ledger key")
        require(TARGET not in ledger, "New target already appears in donor ledger")

        # Sources and controls must already be correct; none is installed or rewritten.
        protected = {name: payload[name] for name in CONTROLS + [source_path(FOUNDATION)]}
        for name, data in protected.items():
            require(regular_bytes(root, name) == data, "Checkout differs from accepted donor: " + name)
        protected[MANIFEST] = manifest_bytes
        for name in (RESTORER, target["source_path"], target["source_checkpoint_path"],
                     manifest["registry_path"], manifest["workflow_path"]):
            protected[name] = regular_bytes(root, name)
        target_source = protected[target["source_path"]]
        require(git_blob(target_source) == TARGET_SOURCE_BLOB, "Target source Git blob mismatch")
        require(protected[target["source_checkpoint_path"]] == target_source,
                "Target checkpoint differs from its exact Lean source")
        spec = importlib.util.spec_from_file_location(
            "serotine90_empty_collar_pinned_source_parser", safe_path(root, "tools/lean_source.py"))
        require(spec is not None and spec.loader is not None, "Pinned source parser cannot be loaded")
        parser = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(parser)
        require(parser.imports(target_source.decode()) == [FOUNDATION],
                "Target has an unexpected import closure")

        require(len(target_outputs) == 7, "Unexpected target product count")
        for name in target_outputs:
            require(not safe_path(root, name).exists(), "New target output already exists: " + name)
        install = {name: payload[name] for name in build_names + [LEDGER]}
        require(len(install) == 8, "Unexpected restoration scope")
        for name, data in install.items():
            dest = safe_path(root, name)
            if dest.exists():
                require(dest.is_file() and dest.read_bytes() == data,
                        "Conflicting preexisting destination: " + name)
        agent_files, absent_agents = agent_snapshots(
            root, list(protected) + list(install) + target_outputs)
        protected.update(agent_files)

        state["accepted_module_keys"] = {FOUNDATION: ACCEPTED_KEY}
        state["acceptance_authorities"] = {FOUNDATION: ORIGINAL_REPORT}
        state["protected_checkout_files"] = {
            name: record(data) for name, data in protected.items()}
        state["protected_absent_agents_files"] = absent_agents
        state["installed_original_files"] = {
            name: record(data) for name, data in install.items()}
        state["donor_ledger_foundation_entry_present"] = FOUNDATION in ledger
        state["status"] = "ALL_INPUTS_VALIDATED_BEFORE_INSTALLATION"
        write_receipt(receipt, state)
        for name, data in install.items():
            install_exact(root, name, data)

        for name, data in install.items():
            require(regular_bytes(root, name) == data,
                    "Restoration changed original accepted bytes: " + name)
        for name, data in protected.items():
            require(regular_bytes(root, name) == data,
                    "Restoration changed protected checkout bytes: " + name)
        for name in absent_agents:
            require(not safe_path(root, name).exists(), "Restoration created AGENTS.md: " + name)
        after_ledger = parse_json(regular_bytes(root, LEDGER), "Preserved donor ledger")
        require(after_ledger == ledger and TARGET not in after_ledger,
                "Ledger changed or contains new target")
        for name in target_outputs:
            require(not safe_path(root, name).exists(), "Restoration created target output: " + name)
        state["unchanged_original_ledger"] = record(payload[LEDGER])
        state["target_outputs_absent"] = target_outputs
        state["target_ledger_entry_absent"] = True
        state["status"] = "EXACT_ACCEPTED_EMPTY_COLLAR_IMPORT_READY"
        write_receipt(receipt, state)
        print(json.dumps({
            "status": state["status"], "receipt": str(receipt),
            "installed_files": len(install), "accepted_module_keys": {FOUNDATION: ACCEPTED_KEY},
            "compiler_invocations": 0, "lake_build_invocations": 0,
            "kernel_replay_invocations": 0,
        }, sort_keys=True))
    except BaseException as error:
        state["failed_at"] = state["status"]
        state["status"] = "FAILED_CLOSED"
        state["failure"] = {"type": type(error).__name__, "message": str(error)}
        try:
            write_receipt(receipt, state)
        except BaseException as receipt_error:
            print("Could not update failure receipt: " + str(receipt_error), file=sys.stderr)
        raise


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Restore five exact accepted imports for two independent new modules.

Run from the repository root:
  python3 -B restore_second_growth_inputs.py DONOR_DIRECTORY RECEIPT

The donor is the extracted serotine90-strip-evidence-51665750362-1 artifact.
Only 35 existing Lake products and the unchanged donor ledger are installed.
No compiler, Lake command, kernel checker, or ledger-key synthesis is used.
"""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import sys

sys.dont_write_bytecode = True

FOUNDATION = "P196.Foundations.LychrelDigitSums"
FORWARD = "P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion"
INCOMING = "P196.Foundations.IncomingCarry"
MARKER = "P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker"
STRIP = "P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput"
TARGET = "P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth"
LOW_EXIT = "P196.Actual196NongrowthAdjacency.ZeroGapMarkerLowExit"
TARGETS = (TARGET, LOW_EXIT)
TARGET_IMPORTS = {TARGET: STRIP, LOW_EXIT: FOUNDATION}
OLD_MODULES = (FOUNDATION, FORWARD, INCOMING, MARKER)
MODULES = (*OLD_MODULES, STRIP)
TOOLCHAIN = "leanprover/lean4:v4.19.0"
DONOR_COMMIT = "9d1b596ed53f8549e58026b1bf60f49b6aadd692"
MARKER_COMMIT = "98237c570a8453cef1f9d6ad6494d9a10a0cc157"
FORWARD_COMMIT = "f46095e3aba623ec68298603cc6c6733c600a839"
ORIGINAL_COMMIT = "92af573a93dc23479019fd189ca711318fb086a1"
KEYS = {
    FOUNDATION: "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7",
    FORWARD: "87cc2001a0fd0ed5616a7ed4ccfe981d8ca6e0629c2fe5e3268c2ce0f7343702",
    INCOMING: "f74c90113ace3af8e2008f1f60792860437c9b04360e9df563f691748603b290",
    MARKER: "e7b9340b961ee0a771906bb3c1466b506ca9a5016c8ef604e9e946ae594d7c1d",
    STRIP: "7a4a548d3bb1f69007db92ea302ba430225e956aeb5c5e28f0ebe88fa0df36a9",
}
SOURCE_BLOBS = {
    FOUNDATION: "8a865176625283648a8a20dd2411ed77670eb0a2",
    FORWARD: "1ca82fbf7a57cf1fe2ce35745ee26b72a8c06d97",
    INCOMING: "a0f718d9bb254a6c075c0a60ee1b4a617b0a64a8",
    MARKER: "bb5953da06f7b2a703d79a582f52a5d52e21e21d",
    STRIP: "1bc7851ebd208b73d0c59f0039e6eaebaa3109b4",
}
SOURCE_PINS = {
    FOUNDATION: (218799, "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57"),
    INCOMING: (10771, "eb64f794e7aaa4aee35069be48cb483331fffff91523945942a082834e49fa1a"),
    MARKER: (6683, "6fab3d126f778732b1f30413dc282c61e876fa76827f570ebaf6e93d6a62f5a8"),
}
INCOMING_PAIR_PINS = {
    ".olean": (642584, "ad5ab8b90a47e3979698ea02c55645ec9dc164616c9a18b28df4247157a3ff65"),
    ".trace": (1777, "6fd7b46cd3e021085765e3e470b1446ee193fbf39ce2bf27625c86af02c2fe2c"),
}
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
CURRENT_REPORT = "serotine90-strip-verification.json"
CURRENT_ACCEPTANCE = "serotine90-strip-acceptance.json"
MARKER_REPORT = "original/marker-verification.json"
FORWARD_REPORT = "original/forward-verification.json"
FORWARD_LEDGER = "original/forward-kernel-replay-ok.json"
ORIGINAL_REPORT = "original/92af-active-verification.json"
ORIGINAL_REPORT_PIN = (
    4009636, "8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d")
MARKER_ENDPOINTS = [
    MARKER + ".long_zero_gap_iff_marker",
    MARKER + ".zero_gap_iff_short_or_marker",
]
STRIP_ENDPOINTS = [
    STRIP + ".first_marker_output_strip",
    STRIP + ".long_zero_gap_has_first_high_output",
]
STRIP_OBSERVED = {
    STRIP_ENDPOINTS[0]: {"propext", "Quot.sound"},
    STRIP_ENDPOINTS[1]: {"propext", "Classical.choice", "Quot.sound"},
}
FORWARD_ENDPOINTS = [
    FORWARD + ".source_prefix_output",
    FORWARD + ".source_prefix_zero_gap_iff",
    FORWARD + ".source_prefix_fourth_of_inward_zero",
]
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



def validate_single_fresh(report, module, project, endpoints):
    require(report["mode"] == "changed", "Unexpected selected-gate mode")
    require(report["requested_build_modules"] == [module], "Selected module mismatch")
    require(report["requested_audit_projects"] == [project], "Audit project mismatch")
    require(report["phases"]["build"]["selected_module_count"] == 1,
            "Selected build count mismatch")
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == 1 and replay["requested_replay_count"] == 1
            and replay["accepted_unchanged_count"] == 0,
            "Original selected gate was not one fresh same-object replay")
    require(replay["accepted_module_keys"] == {module: KEYS[module]},
            "Actual accepted module key mismatch")
    require(report["phases"]["axioms"]["endpoint_entries_checked"] == len(endpoints),
            "Endpoint count mismatch")
    audit = report["endpoint_audits"][project]
    require(audit["requested"] == endpoints, "Exact endpoint list mismatch")
    require(set(audit["observed_axioms"]) == set(endpoints), "Endpoint audit coverage mismatch")
    for endpoint in endpoints:
        require(set(audit["observed_axioms"][endpoint]) <= AXIOMS,
                "Unapproved endpoint axiom: " + endpoint)


def main():
    require(len(sys.argv) == 3,
            "Usage: restore_second_growth_inputs.py DONOR_DIRECTORY RECEIPT")
    donor_arg, receipt = map(Path, sys.argv[1:])
    require(not donor_arg.is_symlink(), "Donor directory is a symlink")
    donor = donor_arg.resolve(strict=True)
    root = Path.cwd().resolve(strict=True)
    require(donor.is_dir(), "Extracted artifact directory required")
    receipt = receipt.absolute()
    require(not receipt.exists() and not receipt.is_symlink(), "Receipt already exists")
    state = {
        "schema": "serotine90-second-growth-accepted-input-intake-v1",
        "status": "VALIDATING_EXTRACTED_ARTIFACT",
        "carrier_commit": os.environ.get("GITHUB_SHA"),
        "target_modules": list(TARGETS),
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
        "compiler_invocations": 0, "lake_build_invocations": 0,
        "kernel_replay_invocations": 0, "new_mathematical_results": 0,
        "receipt": str(receipt),
        "donor": {
            "artifact_id": 17799733235, "run_id": 51665750362,
            "artifact_name": "serotine90-strip-evidence-51665750362-1",
            "source_commit": DONOR_COMMIT, "expected_zip_bytes": 7578210,
            "expected_zip_sha256":
                "8b9f7b464bc756a5221c6a7d7e71b89b269f776577402b98f6daf671a9d0f955",
        },
        "download_integrity_scope":
            "ZIP expectations are provenance; this script validates extracted file bytes. "
            "The workflow must download the specified immutable artifact.",
    }
    write_receipt(receipt, state)
    try:
        raw_bindings = regular_bytes(donor, "artifact-bindings.json")
        bindings = parse_json(raw_bindings, "artifact-bindings.json")
        require(bindings["source_commit"] == DONOR_COMMIT, "Wrong donor source commit")
        require(str(bindings["run_id"]) == "51665750362", "Wrong donor run")
        require(str(bindings["run_attempt"]) == "1", "Wrong donor run attempt")
        require(bindings["missing"] == [], "Donor evidence has missing files")
        require(isinstance(bindings["files"], dict) and len(bindings["files"]) == 68,
                "Unexpected donor file-binding coverage")
        state["donor"]["bindings"] = record(raw_bindings)

        names = CONTROLS + [LEDGER, CURRENT_REPORT, CURRENT_ACCEPTANCE, MARKER_REPORT,
                            FORWARD_REPORT, FORWARD_LEDGER, ORIGINAL_REPORT]
        for module in MODULES:
            names += [source_path(module)] + build_paths(module)
        payload = {}
        for name in names:
            data = regular_bytes(donor, name)
            check_record(data, bindings["files"][name], "Donor: " + name)
            payload[name] = data
        state["donor"]["used_files"] = {name: record(data) for name, data in payload.items()}

        for name, wanted in CONTROL_PINS.items():
            require(sha(payload[name]) == wanted, "Protected control pin mismatch: " + name)
        require(payload["lean/lean-toolchain"].decode().strip() == TOOLCHAIN,
                "Toolchain file mismatch")
        for module, pin in SOURCE_PINS.items():
            check_pin(payload[source_path(module)], pin, "Accepted source: " + module)
        for name, pin in zip(build_paths(FOUNDATION), FOUNDATION_OUTPUT_PINS):
            check_pin(payload[name], pin, name)
        for suffix, pin in INCOMING_PAIR_PINS.items():
            check_pin(payload[object_stem(INCOMING) + suffix], pin, "IncomingCarry" + suffix)
        for module in MODULES:
            require(git_blob(payload[source_path(module)]) == SOURCE_BLOBS[module],
                    "Accepted source Git blob mismatch: " + module)
            key = replay_key(payload[object_stem(module) + ".olean"],
                             payload[object_stem(module) + ".trace"])
            require(key == KEYS[module],
                    "Actual object/trace acceptance key mismatch: " + module)

        current = parse_json(payload[CURRENT_REPORT], CURRENT_REPORT)
        validate_report(current, DONOR_COMMIT)
        validate_single_fresh(current, STRIP, "Actual196ZeroGapMarkerOutput", STRIP_ENDPOINTS)
        strip_audit = current["endpoint_audits"]["Actual196ZeroGapMarkerOutput"]
        for endpoint, wanted_axioms in STRIP_OBSERVED.items():
            require(set(strip_audit["observed_axioms"][endpoint]) == wanted_axioms,
                    "Original strip endpoint axioms mismatch: " + endpoint)
        for module in MODULES:
            require(current["source_modules_sha256"][module] == sha(payload[source_path(module)]),
                    "Strip report binds different source: " + module)

        marker = parse_json(payload[MARKER_REPORT], MARKER_REPORT)
        validate_report(marker, MARKER_COMMIT)
        validate_single_fresh(marker, MARKER, "Actual196ZeroGapInteriorMarker", MARKER_ENDPOINTS)
        require(marker["base"] == "b6e05c169a2581d0278e2bf75fa337fab7d7d549",
                "Original marker gate base mismatch")
        for module in OLD_MODULES:
            require(marker["source_modules_sha256"][module] == sha(payload[source_path(module)]),
                    "Original marker report binds different source: " + module)

        forward = parse_json(payload[FORWARD_REPORT], FORWARD_REPORT)
        validate_report(forward, FORWARD_COMMIT)
        validate_single_fresh(
            forward, FORWARD, "Actual196ZeroGapCarryCompletion", FORWARD_ENDPOINTS)
        require(forward["base"] == "84ba139d9a826cced3ce3b255a2abb0a1a701e70",
                "Original forward gate base mismatch")
        for module in (FOUNDATION, FORWARD):
            require(forward["source_modules_sha256"][module] == sha(payload[source_path(module)]),
                    "Forward report binds different source: " + module)
        forward_ledger = parse_json(payload[FORWARD_LEDGER], FORWARD_LEDGER)
        require(forward_ledger.get(FORWARD) == KEYS[FORWARD],
                "Original forward ledger does not bind accepted Forward pair")
        require(MARKER not in forward_ledger and STRIP not in forward_ledger
                and all(module not in forward_ledger for module in TARGETS),
                "Unexpected later-module key in original forward ledger")

        check_pin(payload[ORIGINAL_REPORT], ORIGINAL_REPORT_PIN, "Original full 92af report")
        original = parse_json(payload[ORIGINAL_REPORT], ORIGINAL_REPORT)
        validate_report(original, ORIGINAL_COMMIT)
        require(original["mode"] == "full" and original["base"] is None,
                "Original report is not the full 92af gate")
        original_replay = original["phases"]["kernel_replay"]
        require(original["phases"]["build"]["selected_module_count"] == 6784
                and original_replay["module_count"] == 6784
                and original_replay["accepted_unchanged_count"] == 6321
                and original_replay["requested_replay_count"] == 463,
                "Original full-report verification scope mismatch")
        require(original["phases"]["axioms"]["endpoint_entries_checked"] == 12031,
                "Original full-report endpoint count mismatch")
        for module in (FOUNDATION, INCOMING):
            require(original_replay["accepted_module_keys"][module] == KEYS[module],
                    "Original accepted dependency key mismatch: " + module)
            require(original["source_modules_sha256"][module] == sha(payload[source_path(module)]),
                    "Original accepted dependency source mismatch: " + module)

        acceptance = parse_json(payload[CURRENT_ACCEPTANCE], CURRENT_ACCEPTANCE)
        require(acceptance["source_commit"] == DONOR_COMMIT
                and acceptance["status"] == "EXACT_NEW_MODULE_ACCEPTED",
                "Strip acceptance receipt provenance mismatch")
        require(acceptance["fresh_module"] == STRIP
                and acceptance["fresh_replay_key"] == KEYS[STRIP],
                "Strip acceptance receipt key mismatch")
        require(acceptance["audited_endpoints"] == STRIP_ENDPOINTS,
                "Strip acceptance endpoint mismatch")
        require(acceptance["unexpected_dependency_build_log_lines"] == [],
                "Strip acceptance reports dependency compilation")
        require(set(acceptance["observed_axioms"]) == set(STRIP_ENDPOINTS),
                "Strip acceptance axiom coverage mismatch")
        for endpoint, wanted_axioms in STRIP_OBSERVED.items():
            require(set(acceptance["observed_axioms"][endpoint]) == wanted_axioms,
                    "Strip acceptance axioms mismatch: " + endpoint)
        identities = acceptance["dependency_identities_unchanged"]
        require(set(identities) == set(OLD_MODULES),
                "Strip acceptance dependency coverage mismatch")
        for module, row in identities.items():
            require(row["source_sha256"] == sha(payload[source_path(module)])
                    and row["accepted_key"] == KEYS[module]
                    and row["unchanged_file_count"] == 8,
                    "Strip acceptance dependency identity mismatch: " + module)
        ledger = parse_json(payload[LEDGER], "Original donor ledger")
        require(ledger.get(STRIP) == KEYS[STRIP]
                and ledger.get(MARKER) == KEYS[MARKER]
                and ledger.get(FORWARD) == KEYS[FORWARD],
                "Donor ledger does not match accepted Strip/Marker/Forward")
        for module in (FOUNDATION, INCOMING):
            if module in ledger:
                require(ledger[module] == KEYS[module],
                        "Conflicting donor ledger key: " + module)
        require(all(module not in ledger for module in TARGETS),
                "New target already appears in donor ledger")

        # Validate checkout controls/sources without replacing them.
        protected = {name: payload[name] for name in CONTROLS}
        protected.update({source_path(module): payload[source_path(module)] for module in MODULES})
        for name, data in protected.items():
            require(regular_bytes(root, name) == data, "Checkout differs from accepted donor: " + name)
        spec = importlib.util.spec_from_file_location(
            "serotine90_pinned_source_parser", safe_path(root, "tools/lean_source.py"))
        require(spec is not None and spec.loader is not None, "Pinned source parser cannot be loaded")
        parser = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(parser)
        require(parser.imports(payload[source_path(FORWARD)].decode()) == [FOUNDATION],
                "Forward import closure mismatch")
        require(parser.imports(payload[source_path(INCOMING)].decode()) == [FOUNDATION],
                "IncomingCarry import closure mismatch")
        marker_imports = parser.imports(payload[source_path(MARKER)].decode())
        require(len(marker_imports) == 2 and set(marker_imports) == {FORWARD, INCOMING},
                "Marker import closure mismatch")
        require(parser.imports(payload[source_path(STRIP)].decode()) == [MARKER],
                "Strip import closure mismatch")
        for target in TARGETS:
            target_source_name = source_path(target)
            target_source = regular_bytes(root, target_source_name)
            require(parser.imports(target_source.decode()) == [TARGET_IMPORTS[target]],
                    "New target import mismatch: " + target)
            protected[target_source_name] = target_source
        target_outputs = [name for target in TARGETS for name in build_paths(target)]
        require(len(target_outputs) == 14, "Unexpected new-target product count")
        for name in target_outputs:
            require(not safe_path(root, name).exists(), "New target output already exists: " + name)
        build_names = [name for module in MODULES for name in build_paths(module)]
        require(len(build_names) == 35, "Unexpected accepted-product count")
        install = {name: payload[name] for name in build_names + [LEDGER]}
        for name, data in install.items():
            dest = safe_path(root, name)
            if dest.exists():
                require(dest.is_file() and dest.read_bytes() == data,
                        "Conflicting preexisting destination: " + name)

        state["accepted_module_keys"] = dict(KEYS)
        state["acceptance_authorities"] = {
            FOUNDATION: ORIGINAL_REPORT, INCOMING: ORIGINAL_REPORT,
            FORWARD: FORWARD_REPORT, MARKER: MARKER_REPORT, STRIP: CURRENT_REPORT,
        }
        state["protected_checkout_files"] = {
            name: record(data) for name, data in protected.items()}
        state["installed_original_files"] = {
            name: record(data) for name, data in install.items()}
        state["status"] = "ALL_INPUTS_VALIDATED_BEFORE_INSTALLATION"
        write_receipt(receipt, state)
        for name, data in install.items():
            install_exact(root, name, data)

        # Read back every installed byte and every protected source/control.
        for name, data in install.items():
            require(regular_bytes(root, name) == data,
                    "Restoration changed original accepted bytes: " + name)
        for name, data in protected.items():
            require(regular_bytes(root, name) == data,
                    "Restoration changed protected checkout bytes: " + name)
        after_ledger = parse_json(regular_bytes(root, LEDGER), "Preserved donor ledger")
        require(after_ledger == ledger
                and all(module not in after_ledger for module in TARGETS),
                "Ledger changed or contains new target")
        for name in target_outputs:
            require(not safe_path(root, name).exists(), "Restoration created target output: " + name)
        state["unchanged_original_ledger"] = record(payload[LEDGER])
        state["target_outputs_absent"] = target_outputs
        state["status"] = "EXACT_ACCEPTED_SECOND_GROWTH_IMPORTS_READY"
        write_receipt(receipt, state)
        print(json.dumps({
            "status": state["status"], "receipt": str(receipt),
            "installed_files": len(install), "accepted_module_keys": KEYS,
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

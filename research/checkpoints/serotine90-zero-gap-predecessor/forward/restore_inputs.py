#!/usr/bin/env python3
"""Restore one exact accepted import; never compile or manufacture replay keys."""
import hashlib
import json
import os
from pathlib import Path
import sys

FOUNDATION = "P196.Foundations.LychrelDigitSums"
TARGET = "P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion"
TOOLCHAIN = "leanprover/lean4:v4.19.0"
DONOR_COMMIT = "cd1bd530d7239813beba5a57e336c58ba12b22cf"
FOUNDATION_KEY = (
    "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7"
)

SOURCE = "lean/P196/Foundations/LychrelDigitSums.lean"
STEM = "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums"
IR = "lean/.lake/build/ir/P196/Foundations/LychrelDigitSums"
LEDGER = "lean/.lake/kernel-replay-ok.json"
TOOLCHAIN_PATH = "lean/lean-toolchain"
REPORT = "r1-direct196-verification.json"

EXPECTED = {
    SOURCE: (
        218799,
        "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    ),
    STEM + ".olean": (
        13922984,
        "a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4",
    ),
    STEM + ".olean.hash": (
        19,
        "685055c8ebd2028fff2c61684866d8d9cf49292e1ccb36a14e591ffa5c003323",
    ),
    STEM + ".ilean": (
        197148,
        "115a7e1d0aebc045f0851b2442b12c1aa57c85486340a6f461e516e7a02bb758",
    ),
    STEM + ".ilean.hash": (
        19,
        "206174dbe6c764b73aa5e876a53115820637531e2c410a93af886b23313c1daf",
    ),
    STEM + ".trace": (
        24198,
        "9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea",
    ),
    IR + ".c": (
        531975,
        "a5ad3516b4bb7c824849a4afce160364bfd29167a1bdf29f2ac1d6de9502412e",
    ),
    IR + ".c.hash": (
        20,
        "e129d282f01f0d4470895071d9dafb329ad1d8576a47c5acc01400e4eba21aa1",
    ),
    LEDGER: (
        1423,
        "287d5eddf0d1739f9a7dae3b937c2278c4d8f6bc5c500561600ed419454ef5fb",
    ),
    TOOLCHAIN_PATH: (
        25,
        "55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea",
    ),
    REPORT: (
        816672,
        "35d41c90c998fe08341e443088f507f342592ed2f84f36a9e710f6cffabe50a6",
    ),
}
BUILD_FILES = [
    STEM + ".olean",
    STEM + ".olean.hash",
    STEM + ".ilean",
    STEM + ".ilean.hash",
    STEM + ".trace",
    IR + ".c",
    IR + ".c.hash",
]
INSTALL_FILES = BUILD_FILES + [LEDGER]


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def safe_path(base, relative):
    parts = Path(relative).parts
    require(parts and not Path(relative).is_absolute(), "Invalid relative path")
    require(".." not in parts, "Parent traversal rejected")
    current = base
    for part in parts:
        current = current / part
        require(not current.is_symlink(), "Symlink rejected: " + relative)
    return current


def read_checked(base, relative):
    path = safe_path(base, relative)
    require(path.is_file(), "Missing regular file: " + relative)
    data = path.read_bytes()
    size, wanted = EXPECTED[relative]
    require(len(data) == size, "Size mismatch: " + relative)
    require(digest(data) == wanted, "SHA256 mismatch: " + relative)
    return data


def validate_original_acceptance(directory, computed_foundation_key):
    require(not directory.is_symlink(),
            "Original acceptance directory is a symlink")
    base = directory.resolve(strict=True)
    require(base.is_dir(), "Original acceptance directory is missing")
    path = safe_path(base, "p196-active-verification.json")
    require(path.is_file(), "Original acceptance report is missing")

    raw = path.read_bytes()
    wanted = (
        "8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d"
    )
    require(len(raw) == 4009636, "Original acceptance report size mismatch")
    require(digest(raw) == wanted, "Original acceptance report hash mismatch")
    original = json.loads(raw)

    require(original["schema"] == 1, "Original report schema mismatch")
    require(
        original["source_commit"]
        == "92af573a93dc23479019fd189ca711318fb086a1",
        "Original acceptance source mismatch",
    )
    require(original["toolchain"] == TOOLCHAIN, "Original toolchain mismatch")
    require(original["mode"] == "full", "Original report is not the full gate")
    require(original["status"] == "passed", "Original acceptance did not pass")
    require(original["errors"] == [], "Original acceptance contains errors")
    require(
        set(original["allowed_axioms"])
        == {"propext", "Classical.choice", "Quot.sound"},
        "Original axiom policy mismatch",
    )
    require(
        original["source_modules_sha256"][FOUNDATION] == EXPECTED[SOURCE][1],
        "Original report binds a different Foundation source",
    )

    for phase in ("rules", "build", "kernel_replay", "axioms"):
        row = original["phases"][phase]
        require(row["status"] == "passed",
                "Original acceptance phase failed: " + phase)
        require(row.get("errors", []) == [],
                "Original acceptance phase contains errors: " + phase)

    build = original["phases"]["build"]
    replay = original["phases"]["kernel_replay"]
    require(build["returncode"] == 0, "Original build failed")
    require(build["selected_module_count"] == 6784,
            "Original build scope mismatch")
    require(replay["module_count"] == 6784, "Original replay scope mismatch")
    require(replay["accepted_unchanged_count"] == 6321,
            "Original reused-key count mismatch")
    require(replay["requested_replay_count"] == 463,
            "Original replay request count mismatch")
    require(replay["incomplete_count"] == 0, "Original replay incomplete")
    require(
        replay["accepted_module_keys"][FOUNDATION]
        == computed_foundation_key
        == FOUNDATION_KEY,
        "Actual Foundation pair is not bound to its original acceptance",
    )
    require(original["phases"]["axioms"]["endpoint_entries_checked"] == 12031,
            "Original endpoint scope mismatch")

    return {
        "artifact_id": 17764252756,
        "run_id": 51571338698,
        "source_commit": original["source_commit"],
        "report_path": str(path),
        "report_bytes": len(raw),
        "report_sha256": wanted,
        "replay_key": computed_foundation_key,
        "status": "ORIGINAL_REPORT_READ_AND_EXACT_ACCEPTANCE_MATCHED",
    }


def main():
    require(
        len(sys.argv) == 5,
        "Usage: restore_inputs.py DONOR_DIRECTORY REPOSITORY_ROOT "
        "RECEIPT ORIGINAL_ACCEPTANCE_DIRECTORY",
    )
    donor_arg, root_arg, receipt, original_acceptance_arg = map(
        Path, sys.argv[1:]
    )
    require(not donor_arg.is_symlink(), "Donor directory is a symlink")
    require(not root_arg.is_symlink(), "Repository root is a symlink")
    donor = donor_arg.resolve(strict=True)
    root = root_arg.resolve(strict=True)
    require(donor.is_dir() and root.is_dir(), "Directories required")
    require(not receipt.exists() and not receipt.is_symlink(), "Receipt exists")

    # Validate every input before installing anything.
    payload = {name: read_checked(donor, name) for name in EXPECTED}
    require(
        read_checked(root, SOURCE) == payload[SOURCE],
        "Checkout Foundation source differs from donor",
    )
    require(
        read_checked(root, TOOLCHAIN_PATH) == payload[TOOLCHAIN_PATH],
        "Checkout toolchain differs from donor",
    )
    require(
        payload[TOOLCHAIN_PATH].decode().strip() == TOOLCHAIN,
        "Unexpected pinned toolchain",
    )

    report = json.loads(payload[REPORT])
    require(report["schema"] == 1, "Unexpected report schema")
    require(report["source_commit"] == DONOR_COMMIT, "Wrong donor source")
    require(report["toolchain"] == TOOLCHAIN, "Wrong donor toolchain")
    require(report["status"] == "passed", "Donor report did not pass")
    require(report["errors"] == [], "Donor report contains errors")
    require(report["mode"] == "changed", "Unexpected donor verification mode")
    require(
        report["source_modules_sha256"][FOUNDATION] == EXPECTED[SOURCE][1],
        "Report does not bind the exact Foundation source",
    )
    require(
        set(report["allowed_axioms"])
        == {"propext", "Classical.choice", "Quot.sound"},
        "Unexpected donor axiom policy",
    )
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        row = report["phases"][phase]
        require(row["status"] == "passed", "Donor phase failed: " + phase)
        require(row.get("errors", []) == [], "Donor phase errors: " + phase)

    replay = report["phases"]["kernel_replay"]
    require(report["phases"]["build"]["returncode"] == 0, "Donor build failed")
    require(report["phases"]["build"]["selected_module_count"] == 13,
            "Unexpected donor build scope")
    require(replay["module_count"] == 13, "Unexpected donor replay scope")
    require(replay["accepted_unchanged_count"] == 11, "Unexpected reused count")
    require(replay["requested_replay_count"] == 2, "Unexpected fresh count")
    require(replay["incomplete_count"] == 0, "Incomplete donor replay")
    require(report["phases"]["axioms"]["endpoint_entries_checked"] == 54,
            "Unexpected donor endpoint scope")

    ledger = json.loads(payload[LEDGER])
    require(isinstance(ledger, dict), "Invalid original ledger")
    accepted = replay["accepted_module_keys"]
    require(len(accepted) == 13, "Incomplete donor acceptance map")
    require(
        all(ledger.get(module) == key for module, key in accepted.items()),
        "Original ledger does not match the original donor report",
    )

    foundation_key = digest(
        TOOLCHAIN.encode()
        + payload[STEM + ".olean"]
        + payload[STEM + ".trace"]
    )
    require(foundation_key == FOUNDATION_KEY,
            "Foundation pair differs from its prior accepted replay key")
    original_acceptance = validate_original_acceptance(
        original_acceptance_arg, foundation_key
    )
    if FOUNDATION in ledger:
        require(ledger[FOUNDATION] == FOUNDATION_KEY,
                "Conflicting Foundation entry in original ledger")
    # Foundation need not be selected in the donor's thirteen-module gate.
    # Preserve the donor ledger verbatim; never add an inferred entry.

    target_rel = TARGET.replace(".", "/")
    target_source = safe_path(root, "lean/" + target_rel + ".lean")
    require(target_source.is_file(), "New target source is missing")
    imports = [
        line.strip()
        for line in target_source.read_text().splitlines()
        if line.strip().startswith("import ")
    ]
    require(imports == ["import " + FOUNDATION], "Unexpected target imports")
    target_object = safe_path(
        root, "lean/.lake/build/lib/lean/" + target_rel + ".olean"
    )
    require(not target_object.exists(), "Target object already exists")
    require(TARGET not in ledger, "Target appears in donor ledger")

    # Refuse to overwrite different preexisting build evidence.
    for name in INSTALL_FILES:
        dest = safe_path(root, name)
        if dest.exists():
            require(read_checked(root, name) == payload[name],
                    "Different existing destination: " + name)

    # Only seven build files and the unchanged original ledger enter .lake.
    for name in INSTALL_FILES:
        dest = safe_path(root, name)
        if not dest.exists():
            dest.parent.mkdir(parents=True, exist_ok=True)
            with dest.open("xb") as stream:
                stream.write(payload[name])
        require(read_checked(root, name) == payload[name],
                "Installed readback mismatch: " + name)

    require(not target_object.exists(), "Unexpected target object after restore")
    installed_ledger = json.loads(read_checked(root, LEDGER))
    require(TARGET not in installed_ledger, "Unexpected target acceptance")

    result = {
        "schema": "serotine90-foundation-artifact-intake-v1",
        "status": "EXACT_ACCEPTED_IMPORT_RESTORED_WITHOUT_NATIVE_EXECUTION",
        "carrier_commit": os.environ.get("GITHUB_SHA"),
        "target_module": TARGET,
        "donor": {
            "artifact_id": 17796256798,
            "run_id": 51655356793,
            "source_commit": DONOR_COMMIT,
            "report_path": str(donor / REPORT),
            "report_sha256": EXPECTED[REPORT][1],
            "original_ledger_sha256": EXPECTED[LEDGER][1],
        },
        "foundation_prior_acceptance": {
            **original_acceptance,
            "present_in_donor_ledger": FOUNDATION in ledger,
        },
        "installed": {
            name: {"bytes": EXPECTED[name][0], "sha256": EXPECTED[name][1]}
            for name in INSTALL_FILES
        },
        "source_overwrites": 0,
        "ledger_entries_synthesized": 0,
        "compiler_invocations": 0,
        "kernel_replays": 0,
    }
    receipt.parent.mkdir(parents=True, exist_ok=True)
    with receipt.open("x") as stream:
        json.dump(result, stream, indent=2)
        stream.write("\n")
    print(json.dumps({
        "status": result["status"],
        "installed_files": len(INSTALL_FILES),
        "foundation_replay_key": foundation_key,
        "receipt": str(receipt),
    }, sort_keys=True))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Authenticate and continue only the incomplete imported examples of original202.

No source compilation, canonical verifier or official replay is invoked.
The source/type/38-input authorities remain the exact original seven-target core.
All315 archived product bytes and original before315 stat facts are authenticated.
New copy fingerprints are a separate epoch; an absent original after315 is not invented.
"""
import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys

sys.dont_write_bytecode = True
SPEC = json.loads(r'''{
  "schema": "p196-original202-imported-continuation-authority-v1",
  "source_commit": "0f076d732ed86cbfed47ad161256fac0dbdc4fbe",
  "base_commit": "8e30757aefd4522d4271be331e54fbb53a14936d",
  "run_id": 51890937196,
  "job_id": 160431961069,
  "run_attempt": 1,
  "artifact": {
    "id": 17889833128,
    "name": "serotine90-actual-incoming-prefix-exclusions-evidence-51890937196-1",
    "bytes": 1523474454,
    "sha256": "a7e1d3c66fcd5b6823e0b7eaa0f59dda168f65bd2ae2bea9921d129c7d414efa"
  },
  "packet": "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions",
  "runtime": "serotine90-actual-incoming-prefix-exclusions",
  "project": "serotine90_actual_incoming_prefix_exclusions",
  "workflow": ".github/workflows/research-serotine90-actual-incoming-prefix-exclusions.yml",
  "continuation_runtime": "serotine90-actual-incoming-prefix-exclusions-original202-continuation",
  "original_core_git_blob": "6ddc03aa51c748ae7499374e3d367738414245b9",
  "original_core_path": "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/restore_inputs.py",
  "original_report": "serotine90-actual-incoming-prefix-exclusions-verification.json",
  "original_log": "serotine90-actual-incoming-prefix-exclusions-verification.log",
  "original_intake": "serotine90-actual-incoming-prefix-exclusions-intake.json",
  "original_imported_receipt": "serotine90-actual-incoming-prefix-exclusions-full-imported-audits.json",
  "original_acceptance": "serotine90-actual-incoming-prefix-exclusions-acceptance.json",
  "raw_receipt_pins": {
    "artifact-bindings.json": {
      "bytes": 6240847,
      "computed_git_blob": "9118384656555cb242a28abae4cbfcdac92ffd6e",
      "sha256": "52857620fd31998c865d0a69559ba72116e52668db09bf5c5e8446a83f3f7a27"
    },
    "lean/.lake/kernel-replay-ok.json": {
      "bytes": 7514,
      "computed_git_blob": "32788c91bf6b1744dcfbd3671b64cac0702b2ddc",
      "sha256": "1e840d022c12606d2ba7515f13d3f4f4abe9a69bca5002c7c2928525933f88ca"
    },
    "serotine90-actual-incoming-prefix-exclusions-full-imported-audits.json": {
      "bytes": 125139,
      "computed_git_blob": "889d4852dafd8b26eec2c6243372afc553357103",
      "sha256": "2311441753099265f3e574683bde59f79959fab8c92306668f811e40dd8547b2"
    },
    "serotine90-actual-incoming-prefix-exclusions-intake.json": {
      "bytes": 18754357,
      "computed_git_blob": "3f930ae7ed37a187d42806cfa2edf40f76331341",
      "sha256": "f23eda533a0e6bb82a7194143213f7f52b7befb544910c2241d5e2f628847a4d"
    },
    "serotine90-actual-incoming-prefix-exclusions-verification.json": {
      "bytes": 831527,
      "computed_git_blob": "bc0d80a5497098aa3f22468fcce6a39ba7e8df26",
      "sha256": "03fb3e6a9e36aa46f6287b54629c22966f4d170c5ec626a6ac72e9c70014d67b"
    }
  },
  "expected_bound_payloads": 18268,
  "expected_files_with_binding": 18269,
  "expected_missing": [
    "serotine90-actual-incoming-prefix-exclusions-acceptance.json"
  ],
  "view_prefixes": {
    "centralone": "original/centralone/",
    "uniform": "original/centralone/original/uniform/",
    "history": "original/centralone/original/history/",
    "actual1359": "original/actual1359/"
  },
  "original_fixed_files": {
    "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/target_constants.py": "7a12bbb62140d84b86b1e85231fe5fbc5e9c8e8a",
    "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/restore_inputs.py": "6ddc03aa51c748ae7499374e3d367738414245b9",
    "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/registry.json": "70433433d7f306f38dd5ef7f7725d09cbdb7dee2",
    "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/preflight.py": "2464f5ac537802c82a91cdc6ebf2d914702c4c07",
    "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/check.py": "1333ebaf3f1971411bb0911eabc2242e6bc81328",
    "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/collect_evidence.py": "569c234dfc2d746636ad8a2ea5ee6c3770977384",
    "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/run_imported_audits.py": "a269d6428296d62372020217caa3b11bd05a559b",
    "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/workflow.yml": "107a899e1b64566564910e9d19ce71b11f513355",
    ".github/workflows/research-serotine90-actual-incoming-prefix-exclusions.yml": "107a899e1b64566564910e9d19ce71b11f513355",
    "lean/registry.d/serotine90_actual_incoming_prefix_exclusions.json": "70433433d7f306f38dd5ef7f7725d09cbdb7dee2"
  },
  "original_imported_results": [
    {
      "command": [
        "lake",
        "env",
        "lean",
        "/home/runner/work/_temp/serotine90-actual-incoming-prefix-exclusions-full-imported-audits/Audit0.lean"
      ],
      "elapsed_seconds": 0.24373572299998614,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes.growing_ten_five_zero_impossible",
        "P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes.all_clock_ten_fourteen_nine_eighteen_impossible",
        "P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes.growing_outer_ten_eight_prefix_restriction"
      ],
      "explicit_arguments": [
        8,
        8,
        9
      ],
      "log": {
        "bytes": 451,
        "sha256": "d8a11123de35f102833133d948f122db4931281109e1e6b36879260f5efa884f"
      },
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes",
      "returncode": 0,
      "source": {
        "bytes": 2067,
        "sha256": "5a787af15d6af5ecab0ced27337558ea153f05bb1243db41db285d1600587419"
      },
      "source_git_blob": "b921d0ddaa2e5f0225c47bc504e395160b53f461"
    },
    {
      "command": [
        "lake",
        "env",
        "lean",
        "/home/runner/work/_temp/serotine90-actual-incoming-prefix-exclusions-full-imported-audits/Audit1.lean"
      ],
      "elapsed_seconds": 0.23205356300002222,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapOuterTenFourteenNineEighteenNumeric.reverse_add_ten_fourteen_nine_eighteen_impossible",
        "P196.Actual196NongrowthAdjacency.ZeroGapOuterTenFourteenNineEighteenNumeric.actual196_ten_fourteen_nine_eighteen_impossible"
      ],
      "explicit_arguments": [
        10,
        10
      ],
      "log": {
        "bytes": 2453,
        "sha256": "065b90f3086f7135a6dd0f404993512564c2938c782dd97b250a93b1ab355b62"
      },
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapOuterTenFourteenNineEighteenNumeric",
      "returncode": 0,
      "source": {
        "bytes": 1533,
        "sha256": "c3e9afa49ceabb463344fa7bbebbc0f4866049607d3aa92516a164d2f3aa4851"
      },
      "source_git_blob": "ac0ff9e4288840e0c1c0385db6d5170aed0076c5"
    },
    {
      "command": [
        "lake",
        "env",
        "lean",
        "/home/runner/work/_temp/serotine90-actual-incoming-prefix-exclusions-full-imported-audits/Audit2.lean"
      ],
      "elapsed_seconds": 0.16876564899996538,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveZeroTwoIncomingNongrowth.nongrowing_ten_five_zero_nine_zero_forces_five_two_ten_four_zero",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveZeroTwoIncomingNongrowth.nongrowing_five_two_ten_four_zero_impossible"
      ],
      "explicit_arguments": [
        10,
        10
      ],
      "log": {
        "bytes": 935,
        "sha256": "e7db758cf56d7668de62dbd3b46b4cf58753772287787964f37c245c6ef8f72e"
      },
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveZeroTwoIncomingNongrowth",
      "returncode": 1,
      "source": {
        "bytes": 1138,
        "sha256": "00fdb422e823283274d8473be4725c5f440e858031029f2e36b695afd96dfd78"
      },
      "source_git_blob": "85adccb8cdfda3894b33b307e208b325bfc85051"
    }
  ],
  "original_manifest": "semantic equality to the immutable original core expected_manifest(core, exact original base), plus complete pinned original binding",
  "original_completed_ordinals": [
    0,
    1
  ],
  "continuation_ordinals": [
    2,
    3,
    4,
    5,
    6
  ],
  "original_source_compilations": 7,
  "original_first_official_replays": 7,
  "original_source_axiom_endpoints": 20,
  "original_successful_imported_endpoints": 5,
  "current_source_compilations": 0,
  "current_first_official_replays": 0,
  "current_imported_endpoints": 15,
  "all_modules": [
    "P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes",
    "P196.Actual196NongrowthAdjacency.ZeroGapOuterTenFourteenNineEighteenNumeric",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveZeroTwoIncomingNongrowth",
    "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth",
    "P196.Actual196NongrowthAdjacency.ZeroGapFiveColumnIncomingComposition",
    "P196.Actual196NongrowthAdjacency.ZeroGapFiveColumnIncomingNumeric",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineEighteenTwoIncoming"
  ],
  "complete_endpoint_count": 20,
  "explicit_argument_total": 188,
  "product_count": 315,
  "old_product_count": 266,
  "new_original_product_count": 49,
  "original_ledger_bytes": 7514,
  "ancestor_live_ledger_bytes": 6535,
  "archived_actual1359_ledger_bytes": 6517,
  "corrected_audit": {
    "ordinal": 2,
    "old_path": "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/imported_audits/ZeroGapTenFiveZeroTwoIncomingNongrowth.lean.txt",
    "old_git_blob": "85adccb8cdfda3894b33b307e208b325bfc85051",
    "new_path": "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/continuation-audits/Audit2.lean.txt",
    "new_git_blob": "06c14a43c24dc0eadcfb570f81f43b7620c46ad8",
    "inverse_git_blob": "17ef5997009d5d4c71cdb81492004cdd142024aa"
  },
  "original_error": {
    "path": "full-imported-audits/Audit2.log",
    "bytes": 935,
    "sha256": "e7db758cf56d7668de62dbd3b46b4cf58753772287787964f37c245c6ef8f72e"
  },
  "unresolved_data_predicates": [
    "Original seven replay keys and315 product identities are not guessed or supplied externally; runtime must derive them exclusively from the fully authenticated original report, ledger, product bytes and partial imported receipt.",
    "The failed original has no after315 imported-audit map and no final acceptance. Preserve those absences; authenticate original before315 plus archived product bytes, then create a distinct new live before/after315 pair.",
    "The exact935-byte error body remains inside the pinned original archive. Runtime must authenticate, expose and retain that body before continuing."
  ],
  "resources": {
    "restore_wall_seconds": 300,
    "restore_cpu_seconds": 300,
    "imported_audit_wall_seconds": 900,
    "audit_file_wall_seconds": 60,
    "virtual_memory_kib": 8388608,
    "lean_num_threads": 1,
    "job_minutes": 60
  },
  "original_saved_log_git_blob": "02e16cd883503d43c8d2e521172c5035ab8e6c9e",
  "original_payload_acquired_during_authoring": false,
  "audit_repair_review": {
    "index": "8d8c0f167824f2d05bd46f1dc45c356b9448b774",
    "review": "c0be677bb7bc3335dfdedc6b70cc32e8eed57301",
    "mechanical": "6102e8e185e31cb77b77fbfdc99990609f3f5738"
  }
}''')
PACKET = SPEC["packet"]
RUNTIME = SPEC["continuation_runtime"]
HELPER_NAME = "continue_original202.py"
RUNNER_NAME = "continue_imported_audits.py"
MANIFEST_NAME = "continuation-inputs.json"
WORKFLOW_NAME = "continuation-workflow.yml"
# Filled only with the independently source-reviewed complete runner.
RUNNER_GIT_BLOB = "0f22befed682b47c3c3d02d3bf097646db5ab331"


RECOVERY205 = json.loads(r'''{
  "schema": "p196-original205-failed-carrier-authority-v1",
  "source_commit": "9d908cba568326b4c3e2d90ac2be5fc074889db4",
  "base_commit": "a7abfe0104273473b31460ffcb638e0719fb7001",
  "run_id": 51895353563,
  "job_id": 160446137801,
  "run_attempt": 1,
  "artifact": {
    "id": 17891790786,
    "name": "serotine90-actual-incoming-prefix-exclusions-original202-continuation-evidence-51895353563-1",
    "bytes": 1526397752,
    "sha256": "a0882ce3e7b2edd15af08e0d6f40983628f00d8cbb74c5ac7a89b2e33bece734"
  },
  "expected_bound_payloads": 18439,
  "expected_missing_count": 319,
  "expected_missing_nonproducts": [
    "lean/.lake/kernel-replay-ok.json",
    "serotine90-actual-incoming-prefix-exclusions-original202-continuation-acceptance.json",
    "serotine90-actual-incoming-prefix-exclusions-original202-continuation-full-imported-audits.json",
    "serotine90-actual-incoming-prefix-exclusions-original202-continuation-original-Audit2.log"
  ],
  "raw_receipt_pins": {
    "artifact-bindings.json": {
      "bytes": 6696931,
      "computed_git_blob": "3019ab3430219a5d5f886c3808fbc38b7318e373",
      "sha256": "07756dc8bbe876f507bb59a5f7fc0096226929c34c5857ac342935aaedd24d5e"
    },
    "serotine90-actual-incoming-prefix-exclusions-original202-continuation-intake.json": {
      "bytes": 781,
      "computed_git_blob": "72cc06e240fecca0941442e51ecd301d929ac4ae",
      "sha256": "7b588884dc3fbe2f2b049752e49d84e6cb627ca7f07d3d8c4791c5356485e536"
    }
  },
  "manifest_path": "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/continuation-inputs.json",
  "manifest_git_blob": "00fd81f083765205e7356dc4206291dec92c41f2",
  "fixed_source_files": {
    "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/continue_original202.py": "823f2884fc17961265048c7e495c955dfe137f15",
    "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/continue_imported_audits.py": "0f22befed682b47c3c3d02d3bf097646db5ab331",
    "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/continuation-workflow.yml": "860c4a66b45f25a46ed8cdafeef0e9eac0c060fe",
    "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/continuation-audits/Audit2.lean.txt": "06c14a43c24dc0eadcfb570f81f43b7620c46ad8"
  },
  "original202_view": "original/original202/",
  "status": "FAILED_BEFORE_RESTORATION_AND_BEFORE_ANY_NEW_LEAN",
  "failure": {
    "type": "RuntimeError",
    "message": "Missing regular file: AGENTS.md"
  },
  "source_module_compilations": 0,
  "kernel_replay_invocations": 0,
  "current_imported_examples": 0,
  "historical_instruction": {
    "path": "AGENTS.md",
    "source_commit": "0f076d732ed86cbfed47ad161256fac0dbdc4fbe",
    "computed_git_blob": "08af4a0f492127612e865341a43a1f9a8dc9037f",
    "bytes": 4678,
    "required_omitted_protected_paths": [
      "AGENTS.md"
    ],
    "provenance": "Exact original202 Git source plus unchanged current bytes and original authenticated intake bytes/SHA256; never represented as an archived member"
  }
}''')


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def record(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}


def identity(raw):
    return {**record(raw), "computed_git_blob": git_blob(raw)}


def checked_raw(path):
    path = Path(path)
    require(path.is_file() and not path.is_symlink(), "Missing or symlink file: " + str(path))
    return path.read_bytes()


def import_authority(checkout):
    path = Path(checkout) / SPEC["original_core_path"]
    require(git_blob(checked_raw(path)) == SPEC["original_core_git_blob"],
            "Immutable original seven-target core changed")
    spec = importlib.util.spec_from_file_location("original202_immutable_seven_target_authority", path)
    require(spec is not None and spec.loader is not None, "Original authority loader unavailable")
    t = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(t)
    require(t.__name__ != "__main__", "Original main must not execute")
    t.require_application_target_pins()
    require(t.APPLICATION_MODULES == SPEC["all_modules"] and len(t.APPLICATION_AUDITS) == 20
            and sum(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values()) == 188
            and len(t.APPLICATION_ACCEPTED_MODULES) == 38
            and len(t.APPLICATION_OWNER_PINS) == 23
            and len(t.APPLICATION_AUTHORITY_HELPERS) == 9,
            "Original seven-target scope changed")
    return t


def all_product_names(t):
    names = [name for module in t.APPLICATION_ACCEPTED_MODULES + t.APPLICATION_MODULES
             for name in t.build_paths(module)]
    require(len(names) == len(set(names)) == 315, "Exact315-product scope required")
    return names


def check_pin(raw, pin, label):
    require(isinstance(pin, dict) and identity(raw) == {
        k: pin[k] for k in ("bytes", "sha256", "computed_git_blob")},
        "Original byte/Git/SHA256 identity differs: " + label)


def check_fingerprint(t, raw, fingerprint, label):
    require(isinstance(fingerprint, dict) and set(fingerprint) == {
        "bytes", "sha256", "inode", "device", "size", "mtime_ns", "ctime_ns"},
        "Exact fingerprint fields differ: " + label)
    t.check_record(raw, fingerprint, label)
    require(fingerprint["size"] == len(raw)
            and all(type(fingerprint[k]) is int and fingerprint[k] >= 0
                    for k in ("bytes", "inode", "device", "size", "mtime_ns", "ctime_ns")),
            "Exact integer fingerprint differs: " + label)


def stream_record(path):
    path = Path(path)
    require(stat.S_ISREG(path.lstat().st_mode) and not path.is_symlink(),
            "Nonregular original archive member")
    digest, count = hashlib.sha256(), 0
    with path.open("rb") as stream:
        while True:
            chunk = stream.read(1024 * 1024)
            if not chunk:
                break
            digest.update(chunk)
            count += len(chunk)
    return {"bytes": count, "sha256": digest.hexdigest()}


def validate_archived_protected_files(checkout, directory, t, binding, intake):
    """Authenticate the sole archived instruction omission without filling it."""
    protected = intake["protected_checkout_files"]
    omitted = set(protected) - set(binding["files"])
    historical = RECOVERY205["historical_instruction"]
    require(omitted == set(historical["required_omitted_protected_paths"]) == {"AGENTS.md"},
            "Original202 protected-file omission set differs")
    evidence = {}
    for name, pin in protected.items():
        if name == "AGENTS.md":
            require(name not in binding["files"]
                    and not t.safe_path(directory, name).exists()
                    and not t.safe_path(directory, name).is_symlink(),
                    "The historical instruction omission was filled or rewritten")
            raw = t.regular_bytes(checkout, name)
            require(git_blob(raw) == historical["computed_git_blob"]
                    and len(raw) == historical["bytes"]
                    and historical["source_commit"] == SPEC["source_commit"],
                    "Historical/current immutable AGENTS source differs")
            t.check_record(raw, pin, "Original202 authenticated instruction identity")
            evidence[name] = {
                "archive_member_present": False,
                "historical_source_commit": historical["source_commit"],
                "historical_source_git_blob": historical["computed_git_blob"],
                "original_intake_identity": copy.deepcopy(pin),
                "current_unchanged_identity": identity(raw),
                "resolution": "EXACT_HISTORICAL_SOURCE_AND_AUTHENTICATED_INTAKE_IDENTITY",
            }
        else:
            t.check_record(t.regular_bytes(directory, name), pin,
                           "Protected original archive member: " + name)
    return evidence


def authenticate_archive(directory, checkout, t):
    directory = Path(directory)
    require(directory.is_dir() and not directory.is_symlink(),
            "Exactly one extracted original202 directory is required")
    directory = directory.resolve(strict=True)
    raw = t.regular_bytes(directory, "artifact-bindings.json")
    check_pin(raw, SPEC["raw_receipt_pins"]["artifact-bindings.json"], "complete original202 binding")
    binding = t.parse_json(raw, "Original202 complete artifact binding")
    files = binding["files"]
    require(binding["source_commit"] == SPEC["source_commit"]
            and str(binding["run_id"]) == str(SPEC["run_id"])
            and str(binding["run_attempt"]) == "1"
            and binding["missing"] == SPEC["expected_missing"]
            and binding["custody_errors"] == []
            and binding["preserved_original_view_prefixes"] == SPEC["view_prefixes"]
            and isinstance(files, dict) and len(files) == SPEC["expected_bound_payloads"]
            and "artifact-bindings.json" not in files
            and SPEC["original_acceptance"] not in files,
            "Original202 identity/inventory/incomplete status differs")
    disk = set()
    for path in directory.rglob("*"):
        require(not path.is_symlink(), "Symlink in original202 artifact")
        if path.is_file():
            disk.add(path.relative_to(directory).as_posix())
        else:
            require(path.is_dir(), "Special original202 member")
    require(disk == set(files) | {"artifact-bindings.json"},
            "Unbound, missing or extra original202 member")
    for name, pin in sorted(files.items()):
        require(isinstance(name, str) and name == Path(name).as_posix()
                and not Path(name).is_absolute() and ".." not in Path(name).parts
                and isinstance(pin, dict) and set(pin) == {"bytes", "sha256"},
                "Noncanonical original202 member record")
        require(stream_record(t.safe_path(directory, name)) == pin,
                "Original202 member bytes differ: " + name)
    for name, pin in SPEC["raw_receipt_pins"].items():
        check_pin(t.regular_bytes(directory, name), pin, name)
    for name, blob in SPEC["original_fixed_files"].items():
        require(git_blob(t.regular_bytes(directory, name)) == blob,
                "Original202 pinned source/controller differs: " + name)
    for name in t.CONTROLS:
        require(t.regular_bytes(directory, name) == t.regular_bytes(checkout, name),
                "Current canonical control differs: " + name)
    return directory, binding


def authenticate_recovery_carrier(directory, checkout, t):
    """Authenticate original205 completely and select its untouched original202 view."""
    directory = Path(directory)
    require(directory.is_dir() and not directory.is_symlink(),
            "Exactly one extracted original205 carrier is required")
    directory = directory.resolve(strict=True)
    raw = t.regular_bytes(directory, "artifact-bindings.json")
    check_pin(raw, RECOVERY205["raw_receipt_pins"]["artifact-bindings.json"],
              "Complete original205 carrier binding")
    binding = t.parse_json(raw, "Original205 complete carrier binding")
    expected_missing = sorted(all_product_names(t) + RECOVERY205["expected_missing_nonproducts"])
    files = binding["files"]
    require(len(expected_missing) == RECOVERY205["expected_missing_count"] == 319
            and binding["schema"] == "p196-original202-continuation-artifact-binding-v1"
            and binding["source_commit"] == RECOVERY205["source_commit"]
            and str(binding["run_id"]) == str(RECOVERY205["run_id"])
            and str(binding["run_attempt"]) == "1"
            and binding["missing"] == expected_missing and binding["custody_errors"] == []
            and binding["original_source_commit"] == SPEC["source_commit"]
            and binding["original_run_id"] == SPEC["run_id"]
            and binding["original_artifact"] == SPEC["artifact"]
            and binding["original_view_prefix"] == RECOVERY205["original202_view"]
            and isinstance(files, dict) and len(files) == 18439
            and "artifact-bindings.json" not in files
            and not (set(expected_missing) & set(files)),
            "Original205 identity/inventory/exact stopped stage differs")
    disk = set()
    for path in directory.rglob("*"):
        require(not path.is_symlink(), "Symlink in original205 carrier")
        if path.is_file():
            disk.add(path.relative_to(directory).as_posix())
        else:
            require(path.is_dir(), "Special original205 carrier member")
    require(disk == set(files) | {"artifact-bindings.json"},
            "Unbound, missing or extra original205 carrier member")
    for name, pin in sorted(files.items()):
        require(isinstance(name, str) and name == Path(name).as_posix()
                and not Path(name).is_absolute() and ".." not in Path(name).parts
                and isinstance(pin, dict) and set(pin) == {"bytes", "sha256"},
                "Noncanonical original205 member record")
        require(stream_record(t.safe_path(directory, name)) == pin,
                "Original205 member bytes differ: " + name)
    for name, pin in RECOVERY205["raw_receipt_pins"].items():
        check_pin(t.regular_bytes(directory, name), pin, "Original205 pinned raw receipt: " + name)
    manifest_raw = t.regular_bytes(directory, RECOVERY205["manifest_path"])
    require(git_blob(manifest_raw) == RECOVERY205["manifest_git_blob"],
            "Original205 bound manifest source differs")
    original_manifest = t.parse_json(manifest_raw, "Original205 manifest")
    historical_expected = expected_manifest(t, "823f2884fc17961265048c7e495c955dfe137f15",
                                           RECOVERY205["base_commit"])
    del historical_expected["recovery_carrier205"]
    del historical_expected["protected_instruction_omission"]
    require(original_manifest == historical_expected, "Original205 complete manifest differs")
    for name, blob in RECOVERY205["fixed_source_files"].items():
        require(git_blob(t.regular_bytes(directory, name)) == blob,
                "Original205 continuation source differs: " + name)
    require(t.regular_bytes(directory, SPEC["workflow"]) ==
            t.regular_bytes(directory, PACKET + "/" + WORKFLOW_NAME),
            "Original205 active/archive workflow differs")
    failure_name = RUNTIME + "-intake.json"
    failure = t.parse_json(t.regular_bytes(directory, failure_name), "Original205 actual failure intake")
    recorded_directory = Path(failure["original_directory"])
    require(recorded_directory.is_absolute()
            and str(recorded_directory.parent).startswith("/home/runner/work/")
            and recorded_directory.name == RUNTIME + "-original202-donor",
            "Original205 historical download path differs")
    require(failure == {
        "schema": "p196-original202-continuation-intake-v1",
        "status": "FAILED_CLOSED", "source_commit": RECOVERY205["source_commit"],
        "manifest": identity(manifest_raw), "base_commit": RECOVERY205["base_commit"],
        "original_directory": str(recorded_directory),
        "source_module_compilations": 0, "kernel_replay_invocations": 0,
        "ledger_entries_synthesized": 0, "failed_at": "VALIDATING_ORIGINAL202",
        "error": copy.deepcopy(RECOVERY205["failure"])},
        "Original205 was not the exact pre-restoration/pre-import failure")
    prefix = RECOVERY205["original202_view"]
    nested = directory / "original" / "original202"
    nested_raw = t.regular_bytes(nested, "artifact-bindings.json")
    check_pin(nested_raw, SPEC["raw_receipt_pins"]["artifact-bindings.json"],
              "Unchanged nested original202 binding")
    nested_binding = t.parse_json(nested_raw, "Unchanged nested original202 binding")
    expected_names = set(nested_binding["files"]) | {"artifact-bindings.json"}
    require({name[len(prefix):] for name in files if name.startswith(prefix)} == expected_names,
            "Original205 does not retain original202 exactly once and in full")
    for name, pin in nested_binding["files"].items():
        require(files[prefix + name] == pin, "Nested original202 binding differs: " + name)
    require(files[prefix + "artifact-bindings.json"] == record(nested_raw),
            "Nested original202 binding bytes differ")
    return directory, binding, failure


def recovery_carrier_context(directory, binding, failure, t):
    return {
        "source_commit": RECOVERY205["source_commit"],
        "run_id": RECOVERY205["run_id"], "job_id": RECOVERY205["job_id"], "run_attempt": 1,
        "artifact": copy.deepcopy(RECOVERY205["artifact"]),
        "raw_receipt_pins": copy.deepcopy(RECOVERY205["raw_receipt_pins"]),
        "actual_failure": copy.deepcopy(failure),
        "status": RECOVERY205["status"],
        "copied_payloads": len(binding["files"]), "missing_count": len(binding["missing"]),
        "source_module_compilations": 0, "kernel_replay_invocations": 0,
        "imported_examples_executed": 0,
        "original202_view": RECOVERY205["original202_view"],
    }


def validate_original_imported_receipt(directory, t):
    raw = t.regular_bytes(directory, SPEC["original_imported_receipt"])
    check_pin(raw, SPEC["raw_receipt_pins"][SPEC["original_imported_receipt"]],
              "Original incomplete imported-example receipt")
    receipt = t.parse_json(raw, "Original202 incomplete imported examples")
    require(receipt["schema"] == "p196-actual-incoming-prefix-exclusions-full-imported-audits-v1"
            and receipt["status"] == "FAILED_CLOSED"
            and receipt["source_commit"] == SPEC["source_commit"]
            and receipt["inputs"] == t.APPLICATION_IMPORTED_AUDIT_INPUTS
            and len(receipt["results"]) == 3
            and receipt["accepted_input_compilations"] == 0
            and receipt["kernel_replay_invocations"] == 0
            and receipt["error"] == {"type": "AssertionError", "message": t.APPLICATION_MODULES[2]},
            "Original202 imported completion/error scope differs")
    require("all315_product_fingerprints_after" not in receipt
            and "ledger_after" not in receipt and "full_example_count" not in receipt,
            "An absent original completion receipt was invented")
    require(set(receipt["all315_product_fingerprints_before"]) == set(all_product_names(t)),
            "Original before315 fingerprint coverage differs")
    ledger_raw = t.regular_bytes(directory, t.LEDGER)
    require(receipt["ledger_before"] == record(ledger_raw)
            and len(ledger_raw) == SPEC["original_ledger_bytes"],
            "Original imported-audit ledger differs")
    audit_dir = directory / "full-imported-audits"
    require(audit_dir.is_dir() and not audit_dir.is_symlink(), "Original audit directory absent")
    expected = {"Audit" + str(i) + ext for i in range(3) for ext in (".lean", ".log")}
    require({p.name for p in audit_dir.iterdir()} == expected,
            "Original imported work has unexpected files or object outputs")
    for i, row in enumerate(receipt["results"]):
        expected_row = SPEC["original_imported_results"][i]
        for field in ("module", "source", "source_git_blob", "endpoints",
                      "explicit_arguments", "command", "returncode", "log"):
            require(row[field] == expected_row[field], "Original imported outcome differs: " + field)
        require(type(row["elapsed_seconds"]) in (int, float)
                and 0 <= row["elapsed_seconds"] <= 60, "Original imported elapsed bound differs")
        source = t.regular_bytes(audit_dir, "Audit" + str(i) + ".lean")
        log = t.regular_bytes(audit_dir, "Audit" + str(i) + ".log")
        require(identity(source)["computed_git_blob"] == row["source_git_blob"]
                and record(source) == row["source"] and record(log) == row["log"]
                and source == t.regular_bytes(directory, t.APPLICATION_IMPORTED_AUDIT_INPUTS[i]["path"]),
                "Original imported source/log bytes differ")
    require(record(t.regular_bytes(directory, SPEC["original_error"]["path"])) == {
        k: SPEC["original_error"][k] for k in ("bytes", "sha256")},
        "Exact original935-byte Audit2 diagnostic differs")
    return receipt


def validate_original202_content(checkout, directory, t, binding):
    """The complete original checker authority prefix, with explicit archived context."""
    root, tmp = directory, directory
    packet = directory / PACKET
    manifest = t.parse_json(t.regular_bytes(packet, "candidate-inputs.json"), "Original202 candidate manifest")
    require(manifest["base_commit"] == SPEC["base_commit"], "Original202 base differs")
    full_audits = validate_original_imported_receipt(directory, t)
    t.require_application_target_pins()
    assert manifest["restorer_source_git_blob"] == t.git_blob((packet / "restore_inputs.py").read_bytes())
    assert manifest == t.expected_manifest(manifest["restorer_source_git_blob"], manifest["base_commit"])
    assert isinstance(manifest["base_commit"], str) and re.fullmatch(r"[0-9a-f]{40}", manifest["base_commit"])
    assert manifest["accepted_dependencies"] == t.APPLICATION_ACCEPTED_KEYS
    assert manifest["imported_dependencies"] == t.APPLICATION_IMPORTED_KEYS
    assert manifest["expected_imported_project_modules"] == 1
    assert manifest["expected_restored_project_modules"] == 38
    assert len(t.APPLICATION_IMPORTED_MODULES) == 1 and len(t.APPLICATION_ACCEPTED_MODULES) == 38
    assert manifest["dependency_donors"] == t.APPLICATION_MODULE_DONORS
    assert manifest["donors"] == [t.producer_metadata(tag) for tag in t.PRODUCER_TAGS]
    assert t.PRODUCER_TAGS == ["uniform", "history", "centralone", "actual1359"]
    assert t.APPLICATION_SHARED_DONOR_TAGS == ["uniform", "history", "centralone"]
    assert manifest["live_ledger_donor"] == "centralone"
    assert manifest["known_absent_accepted_ledger_keys"] == t.APPLICATION_KNOWN_ABSENT_KEYS
    assert manifest["expected_original_product_count"] == 266
    assert manifest["expected_installed_file_count"] == 267
    assert manifest["expected_fresh_modules"] == manifest["expected_fresh_replays"] == 7
    assert manifest["expected_audited_endpoints"] == 20
    assert [row["module"] for row in manifest["targets"]] == t.APPLICATION_MODULES
    assert manifest["endpoints"] == t.APPLICATION_AUDITS
    assert manifest["audit_explicit_argument_counts"] == t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS
    assert list(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values()) == [8, 8, 9, 10, 10, 10, 10, 7, 9, 9, 11, 11, 11, 11, 9, 9, 8, 8, 10, 10]
    assert sum(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values()) == 188
    assert len(t.APPLICATION_MODULES) == 7 and len(t.APPLICATION_AUDITS) == 20
    report = json.loads((tmp / "serotine90-actual-incoming-prefix-exclusions-verification.json").read_text())
    t.validate_report(report, SPEC["source_commit"])
    assert report["mode"] == "changed" and report["base"] == manifest["base_commit"]
    assert report["requested_build_modules"] == sorted(t.APPLICATION_MODULES)
    assert report["requested_audit_projects"] == [t.APPLICATION_PROJECT]
    assert report["phases"]["build"]["selected_module_count"] == 7
    assert report["phases"]["axioms"]["endpoint_entries_checked"] == len(t.APPLICATION_AUDITS) == 20
    replay = report["phases"]["kernel_replay"]
    assert replay["module_count"] == replay["requested_replay_count"] == 7
    assert replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
    assert set(replay["accepted_module_keys"]) == set(t.APPLICATION_MODULES)
    audit = report["endpoint_audits"][t.APPLICATION_PROJECT]
    assert audit["requested"] == t.APPLICATION_AUDITS
    assert set(audit["observed_axioms"]) == set(t.APPLICATION_AUDITS)
    for axioms in audit["observed_axioms"].values():
        assert isinstance(axioms, list) and set(axioms) <= t.AXIOMS

    intake = json.loads((tmp / "serotine90-actual-incoming-prefix-exclusions-intake.json").read_text())
    assert intake["schema"] == "p196-actual-incoming-prefix-exclusions-application"
    assert intake["status"] == t.APPLICATION_SUCCESS
    assert intake["carrier_commit"] == SPEC["source_commit"]
    assert intake["candidate_base_commit"] == manifest["base_commit"]
    assert intake["candidate_manifest"] == t.record((packet / "candidate-inputs.json").read_bytes())
    assert intake["target_modules"] == t.APPLICATION_MODULES
    assert intake["requested_new_audits"] == t.APPLICATION_AUDITS
    assert intake["explicit_endpoint_argument_counts"] == t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS
    assert intake["complete_source_public_types"] == t.APPLICATION_PUBLIC_TYPES
    assert intake["public_result_types"] == t.APPLICATION_RESULT_TYPES
    assert intake["retained_not_imported_modules"] == t.APPLICATION_RETAINED_NOT_IMPORTED_MODULES
    assert intake["accepted_module_keys"] == t.APPLICATION_ACCEPTED_KEYS
    assert intake["imported_module_keys"] == t.APPLICATION_IMPORTED_KEYS
    assert intake["dependency_donors"] == t.APPLICATION_MODULE_DONORS
    assert intake["target_ledger_entry_absent"] is True
    assert intake["known_absent_accepted_ledger_keys"] == t.APPLICATION_KNOWN_ABSENT_KEYS
    assert intake["producers"] == {tag: t.producer_receipt(tag) for tag in t.PRODUCER_TAGS}
    for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                    "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
        assert intake[counter] == 0
    assert intake["provenance_only_modules"] == manifest["provenance_only_modules"] == t.APPLICATION_PROVENANCE_ONLY_MODULES
    assert intake["acceptance_authorities"] == t.APPLICATION_ACCEPTANCE_AUTHORITIES
    assert set(intake["used_original_files"]) == set(intake["original_producer_histories"]) == set(t.PRODUCER_TAGS)
    assert set(intake["original_bindings"]) == set(intake["original_raw_receipts"]) == set(t.PRODUCER_TAGS)
    centralone_directory = directory / "original" / "centralone"
    actual1359_directory = directory / "original" / "actual1359"
    donors = {"uniform": centralone_directory / "original" / "uniform",
              "history": centralone_directory / "original" / "history",
              "centralone": centralone_directory,
              "actual1359": actual1359_directory}
    assert set(donors) == set(t.PRODUCER_TAGS)
    assert len({path.resolve(strict=True) for path in donors.values()}) == 4
    bindings, histories, raw_receipts, bundles, original_results = {}, {}, {}, {}, {}
    authorities = t.load_authorities(checkout)
    original_parser = t.load_pinned_parser(checkout)
    check_state = {"used_original_files": {tag: {} for tag in t.PRODUCER_TAGS}}
    for tag in t.PRODUCER_TAGS:
        original = t.PRODUCERS[tag]
        bundles[tag] = t.read_original_producer(
            tag, donors[tag], root, authorities, original_parser, check_state)
        original_results[tag] = t.validate_original_producer(
            tag, bundles[tag], authorities, original_parser)
        bindings[tag] = bundles[tag]["binding"]
        histories[tag] = original_results[tag]["history"]
        payload = bundles[tag]["payload"]
        raw_receipts[tag] = {name:t.record(payload[name])
                             for name in original["raw_receipt_pins"]}
        assert intake["original_bindings"][tag] == t.record(payload["artifact-bindings.json"])
        assert intake["used_original_files"][tag] == check_state["used_original_files"][tag]
        assert intake["original_raw_receipts"][tag] == raw_receipts[tag]
        assert intake["original_producer_histories"][tag] == histories[tag]
        for name in t.CONTROLS:
            assert t.regular_bytes(root,name) == payload[name]
    selected_originals = t.validate_selected_inputs(bundles, original_results, original_parser)
    assert len(selected_originals) == 38
    assert len(bindings["centralone"]["files"]) == 15809
    assert len(bundles["centralone"]["payload"]) == 15810
    assert len(bindings["actual1359"]["files"]) == 1976
    assert len(bundles["actual1359"]["payload"]) == 1977
    extra_modules = [m for m in t.APPLICATION_ACCEPTED_MODULES
                     if t.APPLICATION_MODULE_DONORS[m] == "actual1359"]
    old_modules = [m for m in t.APPLICATION_ACCEPTED_MODULES
                   if t.APPLICATION_MODULE_DONORS[m] != "actual1359"]
    assert len(extra_modules) == 4 and len(old_modules) == 34
    extra = original_results["actual1359"]["admission"]
    assert extra["receipt"]["selected_modules"] == extra_modules
    assert set(extra["selected_sources"]) == {t.source_path(m) for m in extra_modules}
    assert set(extra["selected_products"]) == {
        name for m in extra_modules for name in t.build_paths(m)}
    assert len(extra["selected_products"]) == 28
    extra_owners = {name for name, tag in t.APPLICATION_OWNER_DONORS.items()
                    if tag == "actual1359"}
    assert set(extra["owner_files"]) == extra_owners and len(extra_owners) == 2
    assert extra["receipt"]["used_original_files"] == check_state["used_original_files"]["actual1359"]
    assert extra["receipt"]["selected_module_keys"] == {
        m: t.APPLICATION_ACCEPTED_KEYS[m] for m in extra_modules}
    assert extra["receipt"]["archived_ledger"]["bytes"] == 6517
    assert extra["receipt"]["archived_ledger"]["installed"] is False
    assert extra["receipt"]["archived_ledger"]["merged"] is False
    assert extra["receipt"]["live_ledger_baseline"]["donor"] == "centralone"
    assert extra["receipt"]["live_ledger_baseline"]["bytes"] == 6535
    assert extra["receipt"]["live_ledger_baseline"]["entries_synthesized"] == 0
    assert original_results["actual1359"]["ledger"] == extra["archived_ledger"]
    expected_helpers = {}
    assert len(t.APPLICATION_AUTHORITY_HELPERS) == 9
    for tag, row in t.APPLICATION_AUTHORITY_HELPERS.items():
        data = t.regular_bytes(root, row["path"])
        assert t.git_blob(data) == row["git_blob"]
        expected_helpers[tag] = {**row, **t.record(data)}
    assert intake["authority_helpers"] == expected_helpers
    for name, blob in t.APPLICATION_SUPPORT_FILES.items():
        data = t.regular_bytes(root, name)
        assert t.git_blob(data) == blob
        assert data == t.regular_bytes(donors["uniform"], name)
    assert manifest["ownership_file_blobs"] == t.APPLICATION_OWNER_PINS
    assert len(t.APPLICATION_OWNER_PINS) == 23
    for name, blob in t.APPLICATION_OWNER_PINS.items():
        data = t.regular_bytes(root, name)
        assert t.git_blob(data) == blob
        assert data == t.regular_bytes(donors[t.APPLICATION_OWNER_DONORS[name]], name)
    shared = {}
    for module in t.APPLICATION_SHARED_MODULES:
        files = {}
        for name in [t.source_path(module), *t.build_paths(module)]:
            left = t.regular_bytes(donors["uniform"], name)
            right = t.regular_bytes(donors["history"], name)
            assert left == right == t.regular_bytes(donors["centralone"], name), (
                "Original shared source/product identity differs", name)
            files[name] = t.record(left)
        shared[module] = {"donors": list(t.APPLICATION_SHARED_DONOR_TAGS), "files": files}
    assert intake["shared_original_source_product_sets"] == shared
    assert intake["preserved_original_ledgers"] == {
        tag: {"path": t.LEDGER, **t.record(t.regular_bytes(donors[tag], t.LEDGER)),
              "installed_live": tag == "centralone"}
        for tag in t.PRODUCER_TAGS
    }
    target_products = {name for module in t.APPLICATION_MODULES for name in t.build_paths(module)}
    assert set(intake["target_products_absent"]) == target_products
    assert len(intake["target_products_absent"]) == len(target_products) == 49
    products = {name for module in t.APPLICATION_ACCEPTED_MODULES for name in t.build_paths(module)}
    assert len(products) == 266
    assert set(intake["installed_original_files"]) == products | {t.LEDGER}
    assert intake["validated_install_plan"] == intake["installed_original_files"]
    assert len(intake["installed_original_files"]) == 267
    assert set(intake["installed_dependency_fingerprints"]) == products
    for name in products:
        assert full_audits["all315_product_fingerprints_before"][name] == intake["installed_dependency_fingerprints"][name], (
            "A restored original product changed or was regenerated", name)
        t.check_record(t.regular_bytes(root, name), intake["installed_original_files"][name],
                       "Original restored product: " + name)
    instruction_omissions = validate_archived_protected_files(checkout, directory, t, binding, intake)
    for name in intake["protected_absent_agents_files"]:
        assert not t.safe_path(root, name).exists(), ("Unexpected instruction file", name)

    records = {}
    expected_maps = {}
    parser = t.load_pinned_parser(checkout)
    for module in t.APPLICATION_ACCEPTED_MODULES:
        source = t.regular_bytes(root, t.source_path(module))
        assert t.git_blob(source) == t.APPLICATION_ACCEPTED_SOURCE_BLOBS[module]
        assert parser.imports(source.decode()) == t.APPLICATION_ACCEPTED_IMPORTS[module]
        stem = t.object_stem(module)
        key = t.replay_key(t.regular_bytes(root, stem + ".olean"),
                           t.regular_bytes(root, stem + ".trace"))
        assert key == t.APPLICATION_ACCEPTED_KEYS[module]
        if module in t.APPLICATION_IMPORTED_MODULES:
            assert report["source_modules_sha256"][module] == t.sha(source)
        tag = t.APPLICATION_MODULE_DONORS[module]
        expected_paths = {
            name: t.application_input_path(module, name)
            for name in [t.source_path(module), *t.build_paths(module)]
        }
        expected_maps[module] = expected_paths
        for name, original_name in expected_paths.items():
            data = t.regular_bytes(root, name)
            assert data == selected_originals[module][name]
            assert data == t.regular_bytes(donors[tag], original_name)
            if tag != "actual1359":
                assert data == bundles["centralone"]["payload"][name]
                t.check_record(data, bindings["centralone"]["files"][name],
                               "Original central-one selected34 member: " + name)
            else:
                extra_map = extra["selected_sources"] if name == t.source_path(module) else extra["selected_products"]
                assert data == extra_map[name]
            t.check_record(data, bindings[tag]["files"][original_name],
                           "Original restored source/product custody: " + tag + "/" + original_name)
        authority = t.APPLICATION_ACCEPTANCE_AUTHORITIES[module]
        assert authority["donor"] == tag
        accepted_report = t.parse_json(t.regular_bytes(donors[tag], authority["path"]),
                                      "Original selected acceptance report: " + module)
        assert accepted_report["status"] == "passed"
        assert accepted_report["source_modules_sha256"][module] == t.sha(source)
        assert accepted_report["phases"]["kernel_replay"]["accepted_module_keys"].get(module) == key
        records[module] = {
            "source_sha256": t.sha(source), "accepted_key": key,
            "donor": tag, "unchanged_file_count": 8,
        }
    assert intake["dependency_original_files"] == expected_maps

    ledger = t.parse_json(t.regular_bytes(root, t.LEDGER), "Current ledger")
    original_raw = t.regular_bytes(donors["centralone"], t.LEDGER)
    t.check_record(original_raw, t.producer_metadata("centralone")["ledger_pin"], "Original genuine central-one ledger")
    original_ledger = t.parse_json(original_raw, "Original genuine central-one ledger")
    assert len(original_raw) == 6535
    archived_extra_raw = t.regular_bytes(donors["actual1359"], t.LEDGER)
    assert len(archived_extra_raw) == 6517
    assert t.parse_json(archived_extra_raw, "Archived actual1359 ledger") == extra["archived_ledger"]
    t.check_record(archived_extra_raw, extra["receipt"]["archived_ledger"],
                   "Separate original actual1359 ledger")
    t.check_record(original_raw, extra["receipt"]["live_ledger_baseline"],
                   "Extra admission authenticated genuine central-one baseline")
    t.check_record(original_raw, intake["installed_original_files"][t.LEDGER], "Installed original ledger")
    assert intake["live_ledger"] == {
        "donor": "centralone", "path": t.LEDGER, **t.record(original_raw), "entries_synthesized": 0,
    }
    membership = t.observed_ledger_membership(original_ledger)
    absent = [m for m in t.APPLICATION_ACCEPTED_MODULES if not membership[m]["present"]]
    assert intake["observed_ledger_membership"] == membership
    assert intake["absent_accepted_ledger_keys"] == absent
    assert intake["separately_accepted_keys_absent_from_live_ledger"] == {
        m: t.APPLICATION_ACCEPTED_KEYS[m] for m in absent}
    assert intake["known_absent_accepted_ledger_keys"] == t.APPLICATION_KNOWN_ABSENT_KEYS
    assert len(t.APPLICATION_KNOWN_ABSENT_KEYS) == 1
    assert intake["foundation_entry_present_in_original_ledger"] is False
    assert t.FOUNDATION not in original_ledger
    for module in t.APPLICATION_KNOWN_ABSENT_KEYS:
        assert module not in original_ledger

    new_keys = {}
    new_products = {}
    for target in manifest["targets"]:
        module = target["module"]
        source = t.regular_bytes(root, target["source_path"])
        assert t.git_blob(source) == target["source_git_blob"] == t.APPLICATION_BLOBS[module]
        assert source == t.regular_bytes(root, target["source_checkpoint_path"])
        assert parser.imports(source.decode()) == t.APPLICATION_IMPORTS[module]
        assert t.declared_audits(module, source) == t.APPLICATION_SOURCE_AUDITS[module]
        t.require_application_audit_contract(manifest, module, source)
        assert report["source_modules_sha256"][module] == t.sha(source)
        assert module not in original_ledger
        stem = t.object_stem(module)
        key = t.replay_key(t.regular_bytes(root, stem + ".olean"),
                           t.regular_bytes(root, stem + ".trace"))
        assert replay["accepted_module_keys"][module] == key == ledger[module]
        new_keys[module] = key
        for name in t.build_paths(module):
            assert name not in new_products
            new_products[name] = t.record(t.regular_bytes(root, name))
    assert set(new_keys) == set(t.APPLICATION_MODULES) and len(new_keys) == 7
    assert set(new_products) == target_products and len(new_products) == 49
    assert ledger == {**original_ledger, **new_keys}
    assert t.observed_ledger_membership(ledger) == membership
    log = (tmp / "serotine90-actual-incoming-prefix-exclusions-verification.log").read_text()
    unexpected = [line for line in log.splitlines()
                  if any(re.search(r"(?<![A-Za-z0-9_.])" + re.escape(module) +
                                   r"(?![A-Za-z0-9_.])", line)
                         for module in t.APPLICATION_ACCEPTED_MODULES)
                  and any(word in line for word in ("Built ", "Rebuilt ", "Building ", "Compiling "))]
    assert not unexpected, unexpected

    all_products = all_product_names(t)
    for name in all_products:
        raw = t.regular_bytes(directory, name)
        check_fingerprint(t, raw, full_audits["all315_product_fingerprints_before"][name], name)
        require(record(raw) == binding["files"][name], "Original archived product differs")
    require(set(full_audits["all315_product_fingerprints_before"]) == set(all_products),
            "Original315 coverage differs")
    return {"report": report, "intake": intake, "manifest": manifest,
            "partial_imported": full_audits, "ledger": ledger, "new_keys": new_keys,
            "new_products": new_products, "dependency_records": records,
            "original_membership": membership, "source_axioms": audit["observed_axioms"],
            "all_products": all_products, "binding": binding, "directory": directory,
            "instruction_omissions": instruction_omissions}


def current_audit_inputs(t):
    rows = copy.deepcopy(t.APPLICATION_IMPORTED_AUDIT_INPUTS)
    require(len(rows) == 7 and rows[2]["git_blob"] == SPEC["corrected_audit"]["old_git_blob"]
            and rows[2]["path"] == SPEC["corrected_audit"]["old_path"],
            "Original Audit2 source contract differs")
    rows[2]["git_blob"] = SPEC["corrected_audit"]["new_git_blob"]
    rows[2]["path"] = SPEC["corrected_audit"]["new_path"]
    return rows


def validate_audit_source(t, row, raw):
    require(git_blob(raw) == row["git_blob"], "Imported-example source hash differs")
    text = raw.decode("utf-8")
    require(len(re.findall(r"^example\b", text, re.MULTILINE)) == len(row["endpoints"]),
            "Imported-example count differs")
    require(row["endpoints"] == t.APPLICATION_ENDPOINTS[row["module"]]
            and row["explicit_arguments"] == [
                t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e] for e in row["endpoints"]],
            "Complete imported endpoint/argument scope differs")
    for endpoint in row["endpoints"]:
        public = t.APPLICATION_PUBLIC_TYPES[endpoint]
        header = re.sub(r"^theorem\s+[A-Za-z0-9_]+", "example", public, count=1)
        require(text.count(header + " := by") == 1
                and public.rstrip().endswith(t.APPLICATION_RESULT_TYPES[endpoint].rstrip()),
                "Complete imported header/result differs: " + endpoint)


def expected_manifest(t, helper_blob, base):
    return {
        "schema": "p196-original202-imported-continuation-manifest-v1",
        "recovery_carrier205": copy.deepcopy(RECOVERY205),
        "protected_instruction_omission": copy.deepcopy(RECOVERY205["historical_instruction"]),
        "base_commit": base,
        "packet": PACKET, "runtime": RUNTIME, "workflow_path": SPEC["workflow"],
        "continuation_source_git_blob": helper_blob,
        "imported_runner_git_blob": RUNNER_GIT_BLOB,
        "original": copy.deepcopy(SPEC),
        "original_core_git_blob": SPEC["original_core_git_blob"],
        "source_modules": list(t.APPLICATION_MODULES),
        "source_git_blobs": dict(t.APPLICATION_BLOBS),
        "audited_endpoints": list(t.APPLICATION_AUDITS),
        "explicit_argument_counts": dict(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS),
        "complete_public_types": dict(t.APPLICATION_PUBLIC_TYPES),
        "complete_result_types": dict(t.APPLICATION_RESULT_TYPES),
        "imported_audit_inputs": current_audit_inputs(t),
        "preserved_original_imported_ordinals": [0, 1],
        "current_imported_ordinals": [2, 3, 4, 5, 6],
        "scope": {"original_compiled_modules": 7, "original_first_replays": 7,
                  "original_source_axiom_endpoints": 20, "preserved_original_imported_endpoints": 5,
                  "current_source_module_compilations": 0, "current_kernel_replays": 0,
                  "current_imported_example_files": 5, "current_imported_endpoints": 15,
                  "complete_imported_endpoints": 20, "explicit_arguments": 188,
                  "restored_product_count": 315, "installed_files_with_ledger": 316,
                  "accepted_older_modules": 38, "older_products": 266, "owners": 23},
        "authority_helper_blobs": {row["path"]: row["git_blob"]
                                   for row in t.APPLICATION_AUTHORITY_HELPERS.values()},
        "resource_limits": copy.deepcopy(SPEC["resources"]),
    }


def checked_context(root):
    root = Path(root).resolve(strict=True)
    packet = root / PACKET
    require(Path(__file__).resolve(strict=True) == packet / HELPER_NAME,
            "Wrong fixed continuation helper path")
    t = import_authority(root)
    raw = t.regular_bytes(packet, MANIFEST_NAME)
    manifest = t.parse_json(raw, "Continuation candidate manifest")
    base = manifest["base_commit"]
    require(isinstance(base, str) and re.fullmatch(r"[0-9a-f]{40}", base),
            "Continuation base is still unbound")
    require(manifest == expected_manifest(t, git_blob(checked_raw(packet / HELPER_NAME)), base),
            "Exact continuation manifest/source/scope differs")
    require(git_blob(checked_raw(packet / RUNNER_NAME)) == RUNNER_GIT_BLOB,
            "Exact remaining-audit runner differs")
    for row in current_audit_inputs(t):
        validate_audit_source(t, row, t.regular_bytes(root, row["path"]))
    return t, manifest


def protected_current_files(root, t):
    names = set(t.CONTROLS) | set(t.APPLICATION_OWNER_PINS) | set(t.APPLICATION_SUPPORT_FILES)
    names.update(row["path"] for row in t.APPLICATION_AUTHORITY_HELPERS.values())
    names.update(t.source_path(m) for m in t.APPLICATION_ACCEPTED_MODULES + t.APPLICATION_MODULES)
    names.update(row["path"] for row in current_audit_inputs(t))
    names.update(name for name in SPEC["original_fixed_files"] if name != SPEC["workflow"])
    names.update({PACKET + "/" + name for name in (HELPER_NAME, RUNNER_NAME, MANIFEST_NAME, WORKFLOW_NAME)})
    names.add(SPEC["workflow"])
    return {name: record(t.regular_bytes(root, name)) for name in sorted(names)}


def preflight(root):
    t, manifest = checked_context(root)
    require(os.environ.get("GITHUB_REF_NAME") == "research/serotine90-zero-gap-predecessor-20261224",
            "Wrong fixed research branch")
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    parent = subprocess.check_output(["git", "rev-parse", "HEAD^"], text=True).strip()
    require(head == os.environ.get("GITHUB_SHA") and parent == manifest["base_commit"]
            and head != SPEC["source_commit"], "Continuation head/base differs")
    allowed = {PACKET + "/" + name for name in (HELPER_NAME, RUNNER_NAME, MANIFEST_NAME, WORKFLOW_NAME)}
    allowed.update({SPEC["corrected_audit"]["new_path"], SPEC["workflow"]})
    changed = subprocess.check_output(["git", "diff", "--name-only", parent, head], text=True).splitlines()
    require(set(changed) <= allowed, "Unexpected continuation changes: " + repr(sorted(set(changed) - allowed)))
    require(t.regular_bytes(root, SPEC["workflow"]) == t.regular_bytes(root, PACKET + "/" + WORKFLOW_NAME),
            "Active/archive continuation workflow bodies differ")
    for name, blob in SPEC["original_fixed_files"].items():
        if name != SPEC["workflow"]:
            require(git_blob(t.regular_bytes(root, name)) == blob,
                    "Immutable original202 controller/source changed: " + name)
    for module in t.APPLICATION_ACCEPTED_MODULES + t.APPLICATION_MODULES:
        expected = (t.APPLICATION_ACCEPTED_SOURCE_BLOBS if module in t.APPLICATION_ACCEPTED_MODULES
                    else t.APPLICATION_BLOBS)[module]
        require(git_blob(t.regular_bytes(root, t.source_path(module))) == expected,
                "Canonical source differs: " + module)
    for name in all_product_names(t) + [t.LEDGER]:
        require(not t.safe_path(root, name).exists() and not t.safe_path(root, name).is_symlink(),
                "Continuation requires original315 objects/ledger to be materialized only from the pinned donor")
    instruction_raw = t.regular_bytes(root, "AGENTS.md")
    require(git_blob(instruction_raw) == RECOVERY205["historical_instruction"]["computed_git_blob"]
            and len(instruction_raw) == RECOVERY205["historical_instruction"]["bytes"],
            "Historical instruction source changed in current checkout")
    require(os.environ.get("LEAN_NUM_THREADS") == "1", "Serial Lean execution is required")
    print(json.dumps({"status": "ORIGINAL202_CONTINUATION_PREFLIGHT_PASSED",
                      "original_source_modules": 7, "original_first_replays": 7,
                      "preserved_imported_examples": 5, "current_imported_examples": 15,
                      "current_source_compilations": 0, "current_kernel_replays": 0,
                      "products": 315, "argument_total": 188}, sort_keys=True))


def original_context(validated, directory, t):
    return {
        "source_commit": SPEC["source_commit"], "run_id": SPEC["run_id"],
        "job_id": SPEC["job_id"], "run_attempt": 1, "artifact": copy.deepcopy(SPEC["artifact"]),
        "raw_receipt_pins": copy.deepcopy(SPEC["raw_receipt_pins"]),
        "original_manifest": identity(t.regular_bytes(directory / PACKET, "candidate-inputs.json")),
        "original_imported_status": "FAILED_CLOSED",
        "original_after315_record_present": False,
        "original_final_acceptance_present": False,
        "original_first_replay_keys": dict(validated["new_keys"]),
        "original_source_axioms": copy.deepcopy(validated["source_axioms"]),
        "original_before315": copy.deepcopy(validated["partial_imported"]["all315_product_fingerprints_before"]),
        "original_older266_stat_comparison": "original intake snapshot equals original imported before315 subset",
        "original_completed_imported_results": copy.deepcopy(validated["partial_imported"]["results"][:2]),
        "original_failed_imported_result": copy.deepcopy(validated["partial_imported"]["results"][2]),
        "original_error": copy.deepcopy(SPEC["original_error"]),
        "original_protected_instruction_omissions": copy.deepcopy(validated["instruction_omissions"]),
    }


def prepare(root, directory, tmp):
    t, manifest = checked_context(root)
    expected_carrier = tmp / (RUNTIME + "-original205-donor")
    expected_directory = expected_carrier / "original" / "original202"
    require(Path(directory).absolute() == expected_carrier,
            "Continuation downloads only the fixed original205 carrier")
    receipt_path = tmp / (RUNTIME + "-intake.json")
    require(not receipt_path.exists() and not receipt_path.is_symlink(),
            "Continuation intake already exists")
    state = {"schema": "p196-original202-continuation-intake-v1",
             "status": "VALIDATING_ORIGINAL202", "source_commit": os.environ["GITHUB_SHA"],
             "manifest": identity(t.regular_bytes(root / PACKET, MANIFEST_NAME)),
             "base_commit": manifest["base_commit"],
             "original_directory": str(expected_directory),
             "carrier_directory": str(expected_carrier),
             "source_module_compilations": 0, "kernel_replay_invocations": 0,
             "ledger_entries_synthesized": 0}
    t.write_receipt(receipt_path, state)
    try:
        carrier, carrier_binding, failure = authenticate_recovery_carrier(directory, root, t)
        directory, binding = authenticate_archive(carrier / "original" / "original202", root, t)
        validated = validate_original202_content(root, directory, t, binding)
        state["recovery_carrier"] = recovery_carrier_context(carrier, carrier_binding, failure, t)
        protected = protected_current_files(root, t)
        for name, pin in validated["intake"]["protected_checkout_files"].items():
            if Path(name).name == "AGENTS.md":
                t.check_record(t.regular_bytes(root, name), pin, "Original/current instruction file: " + name)
                protected[name] = pin
        absent_agents = list(validated["intake"]["protected_absent_agents_files"])
        for name in absent_agents:
            require(not t.safe_path(root, name).exists(), "New instruction file in original protected scope: " + name)
        for module in t.APPLICATION_ACCEPTED_MODULES + t.APPLICATION_MODULES:
            name = t.source_path(module)
            require(t.regular_bytes(root, name) == t.regular_bytes(directory, name),
                    "Current/source-original canonical bytes differ: " + module)
        for name in t.APPLICATION_OWNER_PINS:
            require(t.regular_bytes(root, name) == t.regular_bytes(directory, name),
                    "Current/source-original ownership bytes differ: " + name)
        products = all_product_names(t)
        install = products + [t.LEDGER]
        require(len(install) == 316, "Exact315 products plus original ledger are required")
        for name in install:
            require(not t.safe_path(root, name).exists() and not t.safe_path(root, name).is_symlink(),
                    "A preexisting build product or ledger is not an original202 restoration: " + name)
        state["original"] = original_context(validated, directory, t)
        state["validated_install_plan"] = {name: record(t.regular_bytes(directory, name)) for name in install}
        state["protected_checkout_files"] = protected
        state["protected_absent_agents_files"] = absent_agents
        state["status"] = "ORIGINAL202_VALIDATED_BEFORE_INSTALLATION"
        t.write_receipt(receipt_path, state)
        error_raw = t.regular_bytes(directory, SPEC["original_error"]["path"])
        error_copy = tmp / (RUNTIME + "-original-Audit2.log")
        require(not error_copy.exists() and not error_copy.is_symlink(), "Original error copy exists")
        error_copy.write_bytes(error_raw)
        print(json.dumps({"status": "ORIGINAL202_AUTHENTICATED_AUDIT2_ERROR",
                          "original_run_id": SPEC["run_id"], "identity": identity(error_raw),
                          "diagnostic": error_raw.decode("utf-8")}, sort_keys=True))
        for name in install:
            t.install_exact(root, name, t.regular_bytes(directory, name))
        before = {name: t.installed_file_fingerprint(root, name) for name in products}
        for name in install:
            require(t.regular_bytes(root, name) == t.regular_bytes(directory, name),
                    "Restored original202 bytes differ: " + name)
        for name, pin in protected.items():
            t.check_record(t.regular_bytes(root, name), pin, "Protected continuation checkout: " + name)
        state["installed315_fingerprints"] = before
        state["ledger"] = identity(t.regular_bytes(root, t.LEDGER))
        require(state["ledger"] == SPEC["raw_receipt_pins"][t.LEDGER],
                "Original202 live ledger was modified or synthesized")
        state["status"] = "EXACT_ORIGINAL202_PRODUCTS_READY_FOR_REMAINING_IMPORTED_EXAMPLES"
        t.write_receipt(receipt_path, state)
        print(json.dumps({"status": state["status"], "products": 315, "installed_files": 316,
                          "ledger": state["ledger"], "original_first_replay_keys": validated["new_keys"],
                          "preserved_imported_examples": 5, "remaining_imported_examples": 15,
                          "source_module_compilations": 0, "kernel_replay_invocations": 0}, sort_keys=True))
    except BaseException as error:
        state["failed_at"] = state["status"]
        state["status"] = "FAILED_CLOSED"
        state["error"] = {"type": type(error).__name__, "message": str(error)}
        t.write_receipt(receipt_path, state)
        raise


def read_prepared(root, tmp, t, manifest):
    receipt = t.parse_json(t.regular_bytes(tmp, RUNTIME + "-intake.json"),
                           "Current continuation intake")
    require(receipt["schema"] == "p196-original202-continuation-intake-v1"
            and receipt["status"] == "EXACT_ORIGINAL202_PRODUCTS_READY_FOR_REMAINING_IMPORTED_EXAMPLES"
            and receipt["source_commit"] == os.environ["GITHUB_SHA"]
            and receipt["base_commit"] == manifest["base_commit"]
            and receipt["manifest"] == identity(t.regular_bytes(root / PACKET, MANIFEST_NAME))
            and receipt["carrier_directory"] == str(tmp / (RUNTIME + "-original205-donor"))
            and receipt["original_directory"] == str(tmp / (RUNTIME + "-original205-donor") / "original" / "original202")
            and receipt["source_module_compilations"] == receipt["kernel_replay_invocations"]
                == receipt["ledger_entries_synthesized"] == 0,
            "Current continuation preparation identity differs")
    require(receipt["original"]["source_commit"] == SPEC["source_commit"]
            and receipt["original"]["run_id"] == SPEC["run_id"]
            and receipt["original"]["raw_receipt_pins"] == SPEC["raw_receipt_pins"]
            and receipt["original"]["original_imported_status"] == "FAILED_CLOSED"
            and receipt["original"]["original_after315_record_present"] is False
            and receipt["original"]["original_final_acceptance_present"] is False,
            "Historical incomplete status changed")
    require(receipt["recovery_carrier"]["source_commit"] == RECOVERY205["source_commit"]
            and receipt["recovery_carrier"]["run_id"] == RECOVERY205["run_id"]
            and receipt["recovery_carrier"]["raw_receipt_pins"] == RECOVERY205["raw_receipt_pins"]
            and receipt["recovery_carrier"]["source_module_compilations"]
                == receipt["recovery_carrier"]["kernel_replay_invocations"]
                == receipt["recovery_carrier"]["imported_examples_executed"] == 0,
            "Original205 failed-carrier context changed")
    products = all_product_names(t)
    require(set(receipt["installed315_fingerprints"]) == set(products)
            and set(receipt["validated_install_plan"]) == set(products) | {t.LEDGER},
            "Current315 preservation coverage differs")
    for name in products:
        require(t.installed_file_fingerprint(root, name) == receipt["installed315_fingerprints"][name],
                "A restored product changed or was regenerated: " + name)
        t.check_record(t.regular_bytes(root, name), receipt["validated_install_plan"][name], name)
    check_pin(t.regular_bytes(root, t.LEDGER), SPEC["raw_receipt_pins"][t.LEDGER],
              "Unchanged original202 real ledger")
    require(receipt["ledger"] == SPEC["raw_receipt_pins"][t.LEDGER],
            "Prepared ledger identity differs")
    for name, pin in receipt["protected_checkout_files"].items():
        t.check_record(t.regular_bytes(root, name), pin, "Protected continuation checkout: " + name)
    for name in receipt["protected_absent_agents_files"]:
        require(not t.safe_path(root, name).exists(), "Instruction file appeared during continuation: " + name)
    return receipt


def check_completion(root, tmp):
    t, manifest = checked_context(root)
    prepared = read_prepared(root, tmp, t, manifest)
    carrier, carrier_binding, failure = authenticate_recovery_carrier(Path(prepared["carrier_directory"]), root, t)
    require(prepared["recovery_carrier"] == recovery_carrier_context(carrier, carrier_binding, failure, t),
            "Original205 failed-carrier identity changed after preparation")
    require(Path(prepared["original_directory"]) == carrier / "original" / "original202",
            "Original202 must remain the exact nested carrier view")
    directory, binding = authenticate_archive(Path(prepared["original_directory"]), root, t)
    validated = validate_original202_content(root, directory, t, binding)
    require(prepared["original"] == original_context(validated, directory, t),
            "Prepared original context differs from authenticated original202")
    current_raw = t.regular_bytes(tmp, RUNTIME + "-full-imported-audits.json")
    current = t.parse_json(current_raw, "Completed imported continuation")
    expected_inputs = current_audit_inputs(t)
    require(current["schema"] == "p196-original202-imported-continuation-v1"
            and current["status"] == "ALL_TWENTY_FULL_IMPORTED_EXAMPLES_COMPLETED_ACROSS_ORIGINAL202_AND_CONTINUATION"
            and current["source_commit"] == os.environ["GITHUB_SHA"]
            and current["original_source_commit"] == SPEC["source_commit"]
            and current["original_run_id"] == SPEC["run_id"]
            and current["inputs"] == expected_inputs
            and current["original_partial_receipt"] == SPEC["raw_receipt_pins"][SPEC["original_imported_receipt"]]
            and current["original_failed_audit2"] == SPEC["original_error"]
            and current["retained_original_ordinals"] == [0, 1]
            and current["current_ordinals"] == [2, 3, 4, 5, 6]
            and current["source_module_compilations"] == current["kernel_replay_invocations"] == 0
            and current["retained_original_imported_examples"] == 5
            and current["new_imported_example_file_invocations"] == 5
            and current["current_full_example_count"] == 15
            and current["full_example_count"] == 20
            and len(current["new_results"]) == 5 and len(current["results"]) == 7,
            "Complete current/imported-original scope differs")
    original_results = validated["partial_imported"]["results"][:2]
    require(current["retained_original_results"] == original_results
            and current["results"][:2] == original_results
            and [row["ordinal"] for row in current["new_results"]] == [2, 3, 4, 5, 6]
            and current["results"][2:] == [row["outcome"] for row in current["new_results"]],
            "Successful original audits were changed or a current audit was omitted")
    work = tmp / (RUNTIME + "-full-imported-audits")
    require(work.is_dir() and not work.is_symlink(), "Current imported work directory absent")
    expected_names = {"Audit" + str(i) + ext for i in range(7) for ext in (".lean", ".log")}
    require({p.name for p in work.iterdir()} == expected_names
            and all(p.is_file() and not p.is_symlink() for p in work.iterdir()),
            "Imported examples produced unexpected files or output objects")
    for i, (row, outcome) in enumerate(zip(expected_inputs, current["results"])):
        raw = t.regular_bytes(root, row["path"])
        validate_audit_source(t, row, raw)
        local_name, log_name = "Audit" + str(i) + ".lean", "Audit" + str(i) + ".log"
        require(t.regular_bytes(work, local_name) == raw
                and outcome["module"] == row["module"]
                and outcome["source_git_blob"] == row["git_blob"]
                and outcome["source"] == record(raw)
                and outcome["endpoints"] == row["endpoints"]
                and outcome["explicit_arguments"] == row["explicit_arguments"]
                and outcome["returncode"] == 0
                and outcome["log"] == record(t.regular_bytes(work, log_name)),
                "Complete imported outcome/source/log differs: " + str(i))
        if i < 2:
            require(outcome == original_results[i]
                    and t.regular_bytes(work, log_name) == t.regular_bytes(directory / "full-imported-audits", log_name),
                    "Original successful imported evidence was rewritten")
        else:
            require(outcome["command"] == ["lake", "env", "lean", str(work / local_name)]
                    and outcome["timed_out"] is False
                    and type(outcome["elapsed_seconds"]) in (int, float)
                    and 0 <= outcome["elapsed_seconds"] <= 61,
                    "Current command/elapsed scope differs")
    products = all_product_names(t)
    after = {name: t.installed_file_fingerprint(root, name) for name in products}
    require(after == prepared["installed315_fingerprints"]
            == current["all315_product_fingerprints_before"]
            == current["all315_product_fingerprints_after"],
            "A reused product changed or was regenerated")
    ledger_raw = t.regular_bytes(root, t.LEDGER)
    require(current["ledger_before"] == current["ledger_after"] == identity(ledger_raw)
            == SPEC["raw_receipt_pins"][t.LEDGER]
            and ledger_raw == t.regular_bytes(directory, t.LEDGER),
            "Original202 real ledger changed or was supplemented")
    for name in products:
        require(t.regular_bytes(root, name) == t.regular_bytes(directory, name),
                "A continued product differs from the original archive")
    for module, key in validated["new_keys"].items():
        stem = t.object_stem(module)
        require(t.replay_key(t.regular_bytes(root, stem + ".olean"),
                             t.regular_bytes(root, stem + ".trace")) == key,
                "Current SAME-object original replay key differs")
    error_copy = t.regular_bytes(tmp, RUNTIME + "-original-Audit2.log")
    require(error_copy == t.regular_bytes(directory, SPEC["original_error"]["path"]),
            "Original935-byte diagnostic was not retained exactly")
    result = {
        "schema": "p196-original202-completed-imported-continuation-acceptance-v1",
        "status": "EXACT_ORIGINAL202_SOURCE_REPLAYS_AND_TWENTY_FULL_IMPORTED_EXAMPLES_ACCEPTED",
        "source_commit": os.environ["GITHUB_SHA"], "base_commit": manifest["base_commit"],
        "original_source_commit": SPEC["source_commit"], "original_run_id": SPEC["run_id"],
        "original_job_id": SPEC["job_id"], "original_run_attempt": 1,
        "original_artifact": copy.deepcopy(SPEC["artifact"]),
        "recovery_carrier205": copy.deepcopy(prepared["recovery_carrier"]),
        "original_instruction_omissions": copy.deepcopy(validated["instruction_omissions"]),
        "source_modules": list(t.APPLICATION_MODULES),
        "original_first_replay_keys": dict(validated["new_keys"]),
        "original_source_module_compilations": 7,
        "original_first_official_replays": 7, "original_source_axiom_endpoints": 20,
        "current_source_module_compilations": 0, "current_kernel_replay_invocations": 0,
        "preserved_original_imported_examples": 5, "current_imported_example_files": 5,
        "current_imported_examples": 15, "complete_imported_examples": 20,
        "audited_endpoints": list(t.APPLICATION_AUDITS),
        "explicit_endpoint_argument_counts": dict(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS),
        "complete_source_public_types": dict(t.APPLICATION_PUBLIC_TYPES),
        "public_result_types": dict(t.APPLICATION_RESULT_TYPES),
        "observed_source_axioms": copy.deepcopy(validated["source_axioms"]),
        "original_raw_receipt_pins": copy.deepcopy(SPEC["raw_receipt_pins"]),
        "original_intake_authority_path": "original/original205/original/original202/" + SPEC["original_intake"],
        "original_intake_authority": copy.deepcopy(SPEC["raw_receipt_pins"][SPEC["original_intake"]]),
        "original_older38_authorities_validated": True,
        "original_dependency_identities": copy.deepcopy(validated["dependency_records"]),
        "original_incomplete_imported_receipt": copy.deepcopy(SPEC["raw_receipt_pins"][SPEC["original_imported_receipt"]]),
        "original_imported_after315_existed": False,
        "original_final_acceptance_existed": False,
        "original_before315_fingerprints": copy.deepcopy(validated["partial_imported"]["all315_product_fingerprints_before"]),
        "continuation_intake": identity(t.regular_bytes(tmp, RUNTIME + "-intake.json")),
        "continuation_imported_receipt": identity(current_raw),
        "all315_product_fingerprints_before": copy.deepcopy(prepared["installed315_fingerprints"]),
        "all315_product_fingerprints_after": after,
        "all315_original_bytes_and_continuation_stats_unchanged": True,
        "live_ledger": identity(ledger_raw), "ledger_entries_synthesized": 0,
        "known_absent_accepted_keys": dict(t.APPLICATION_KNOWN_ABSENT_KEYS),
        "observed_older_ledger_membership": copy.deepcopy(validated["original_membership"]),
        "original_error": {**copy.deepcopy(SPEC["original_error"]), "preserved_exact": True},
        "evidence_limit": "The seven source compilations, FIRST official SAME-object replays and20 source-axiom endpoints occurred only in original202. This continuation compiles only15 previously incomplete imported examples in files2..6, retains five successful original examples, and preserves315 reused product bytes/current stat identities plus the authentic7514-byte ledger. The original failed imported status and absent original final acceptance/after315 are never rewritten.",
    }
    path = tmp / (RUNTIME + "-acceptance.json")
    require(not path.exists() and not path.is_symlink(), "Continuation acceptance already exists")
    t.write_receipt(path, result)
    compact = {
        "schema": "COMPACT_ORIGINAL202_CONTINUATION_ACCEPTANCE_V1",
        "status": result["status"], "source_commit": result["source_commit"],
        "original_source_commit": SPEC["source_commit"], "original_run_id": SPEC["run_id"],
        "original_first_replay_keys": validated["new_keys"],
        "original_source_compilations": 7, "original_first_replays": 7,
        "original_source_audits": 20, "current_source_compilations": 0, "current_replays": 0,
        "preserved_original_imported_examples": 5, "current_imported_examples": 15,
        "complete_imported_examples": 20, "explicit_arguments": 188,
        "all315_products_unchanged": True, "genuine_ledger": identity(ledger_raw),
        "acceptance": identity(t.regular_bytes(tmp, RUNTIME + "-acceptance.json")),
        "imported_audits": identity(current_raw),
        "intake": identity(t.regular_bytes(tmp, RUNTIME + "-intake.json")),
        "original_diagnostic": identity(error_copy),
    }
    stdout = json.dumps(compact, sort_keys=True)
    require(len(stdout.encode("utf-8")) < 200000, "Compact acceptance exceeds200KB")
    print(stdout)


def collect_evidence(root, tmp):
    """Preserve the original artifact once; copy checked live products separately."""
    t = import_authority(root)
    output = tmp / (RUNTIME + "-evidence")
    require(not output.exists() and not output.is_symlink(), "Continuation evidence already exists")
    output.mkdir()
    copied, missing, custody_errors = {}, [], []
    def copy_file(source, name, original=False):
        source = Path(source)
        if source.is_symlink() or not source.is_file():
            missing.append(name)
            return
        destination = t.safe_path(output, name)
        destination.parent.mkdir(parents=True, exist_ok=True)
        require(not destination.exists() and not destination.is_symlink(), "Evidence destination collision")
        if original:
            os.link(source, destination)
        else:
            shutil.copyfile(source, destination)
        copied[name] = stream_record(destination)
    names = set(all_product_names(t)) | {t.LEDGER, "AGENTS.md"} | set(t.CONTROLS)
    names.update(t.source_path(m) for m in t.APPLICATION_ACCEPTED_MODULES + t.APPLICATION_MODULES)
    names.update(t.APPLICATION_OWNER_PINS)
    names.update(t.APPLICATION_SUPPORT_FILES)
    names.update(row["path"] for row in t.APPLICATION_AUTHORITY_HELPERS.values())
    names.add(SPEC["workflow"])
    names.add("lean/registry.d/" + SPEC["project"] + ".json")
    names.update(path.relative_to(root).as_posix() for path in (root / PACKET).rglob("*")
                 if path.is_file() and not path.is_symlink())
    for name in sorted(names):
        copy_file(t.safe_path(root, name), name)
    for suffix in ("intake.json", "full-imported-audits.json", "acceptance.json",
                   "original-Audit2.log", "host-boundary.json"):
        name = RUNTIME + "-" + suffix
        copy_file(tmp / name, name)
    work = tmp / (RUNTIME + "-full-imported-audits")
    if work.is_dir() and not work.is_symlink():
        for path in sorted(work.iterdir()):
            if path.is_file() and not path.is_symlink():
                copy_file(path, "full-imported-audits/" + path.name)
    directory = tmp / (RUNTIME + "-original205-donor")
    original_binding = None
    if directory.is_dir() and not directory.is_symlink():
        for path in sorted(directory.rglob("*")):
            require(not path.is_symlink(), "Symlink in original donor during collection")
            if path.is_file():
                name = path.relative_to(directory).as_posix()
                copy_file(path, "original/original205/" + name, original=True)
            else:
                require(path.is_dir(), "Special original member during collection")
        original_binding_raw = t.regular_bytes(directory, "artifact-bindings.json")
        check_pin(original_binding_raw, RECOVERY205["raw_receipt_pins"]["artifact-bindings.json"],
                  "Original205 binding during collection")
        original_binding = t.parse_json(original_binding_raw, "Original205 collection binding")
        for name, pin in original_binding["files"].items():
            if copied.get("original/original205/" + name) != pin:
                custody_errors.append({"path": name, "expected": pin,
                                       "actual": copied.get("original/original205/" + name)})
        expected_original = set(original_binding["files"]) | {"artifact-bindings.json"}
        actual_original = {name[len("original/original205/"):] for name in copied
                           if name.startswith("original/original205/")}
        if expected_original != actual_original:
            custody_errors.append({"error": "original205_complete_inventory_differs"})
    else:
        missing.append("original/original205/artifact-bindings.json")
    binding = {
        "schema": "p196-original202-continuation-artifact-binding-v1",
        "source_commit": os.environ["GITHUB_SHA"], "run_id": os.environ["GITHUB_RUN_ID"],
        "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
        "files": copied, "missing": sorted(set(missing)), "custody_errors": custody_errors,
        "original_source_commit": SPEC["source_commit"], "original_run_id": SPEC["run_id"],
        "original_artifact": copy.deepcopy(SPEC["artifact"]),
        "original_view_prefix": "original/original205/original/original202/",
        "recovery_carrier205": copy.deepcopy(RECOVERY205),
        "recovery_carrier_prefix": "original/original205/",
        "historical_instruction_archive_omissions": ["AGENTS.md"],
        "scope": "One exact failed original205 carrier is preserved once, including its untouched nested original202 archive. Original205 stopped before restoration or any new Lean; original202 supplies seven compiled/FIRST-replayed objects and completed imported0/1. Only corrected imported2 plus3..6 execute now. Historical AGENTS archive omission is explicit, checked against original Git source and authenticated intake without filling that archive. Original missing final acceptance/after315 remain historical; current315 byte/stat before+after and genuine7514 ledger remain distinct.",
    }
    (output / "artifact-bindings.json").write_text(json.dumps(binding, indent=2) + "\n")
    pins = {}
    for name in ["artifact-bindings.json", t.LEDGER, *[RUNTIME + "-" + suffix for suffix in
                 ("intake.json", "full-imported-audits.json", "acceptance.json", "original-Audit2.log")]]:
        path = output / name
        if path.is_file() and not path.is_symlink():
            pins[name] = identity(path.read_bytes())
    print(json.dumps({"status": "ORIGINAL202_CONTINUATION_RECEIPT_IDENTITIES",
                      "source_commit": os.environ["GITHUB_SHA"], "run_id": os.environ["GITHUB_RUN_ID"],
                      "pins": pins, "copied_files": len(copied),
                      "missing": binding["missing"], "custody_errors": custody_errors}, sort_keys=True))
    require(not custody_errors, "Original202 retained custody differs")


def main():
    require(len(sys.argv) >= 2, "Usage: continue_original202.py preflight|prepare|check|collect [ORIGINAL_DIRECTORY]")
    root = Path.cwd().resolve(strict=True)
    tmp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    mode = sys.argv[1]
    if mode == "preflight":
        require(len(sys.argv) == 2, "Unexpected preflight arguments")
        preflight(root)
    elif mode == "prepare":
        require(len(sys.argv) == 3, "Exactly one original202 directory is required")
        prepare(root, Path(sys.argv[2]), tmp)
    elif mode == "check":
        require(len(sys.argv) == 2, "Unexpected final-check arguments")
        check_completion(root, tmp)
    elif mode == "collect":
        require(len(sys.argv) == 2, "Unexpected collection arguments")
        collect_evidence(root, tmp)
    else:
        raise RuntimeError("Unknown continuation mode")


if __name__ == "__main__":
    main()

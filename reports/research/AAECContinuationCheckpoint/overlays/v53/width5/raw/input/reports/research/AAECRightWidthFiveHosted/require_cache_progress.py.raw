#!/usr/bin/env python3
"""Authenticate genuine retained cache progress without building or editing it."""
import hashlib
import json
import os
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
PACKAGE = ROOT / "reports/research/AAECRightWidthFiveHosted"
MANIFEST = PACKAGE / "input_manifest.json"
CACHE_KEY = "lake-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-de85ec56b38c8e931d2b02fdb7e6572c21e5b538-51765149747-1"
SOURCE_COMMIT = "de85ec56b38c8e931d2b02fdb7e6572c21e5b538"
SOURCE_RUN = 51765149747
MODULES = ["P196.UniformCapGluing.RightWidthFive","P196.UniformCapGluing.RightWidthFiveLiteral"]
PINS = {
    "lean/P196/UniformCapGluing/RightWidthFive.lean": {
        "sha256": "9e7b59001ea0a28a14d600cfa59efaaeaf7acdb19bf3c3a72fee44bbe030a255",
        "bytes": 6067
    },
    "lean/P196/UniformCapGluing/RightWidthFiveLiteral.lean": {
        "sha256": "30e71b81c3b603d102b260224bbe921ea2e6ee73d9a4a6c0d163fe67e6a0148e",
        "bytes": 53466
    },
    "lean/.lake/build/lib/lean/P196/UniformCapGluing/RightWidthFiveLiteral.olean": {
        "sha256": "5d6c1de8a3bf9406cd6f9ee8daabc30ea068f8f8443da4996e6a153eca23750a",
        "bytes": 743608
    },
    "lean/.lake/build/lib/lean/P196/UniformCapGluing/RightWidthFiveLiteral.trace": {
        "sha256": "8ac3166021bf481c6b82fb1f43574665b70b98980b4bcc3001bcf20e0fcef00d",
        "bytes": 710
    },
    "lean/.lake/build/lib/lean/P196/UniformCapGluing/RightWidthFiveLiteral.ilean": {
        "sha256": "ebc7dc799f987fa9643cad0a108fe95afbb0ac25e9c3fe7304c44c0f35bb7570",
        "bytes": 264077
    },
    "lean/.lake/kernel-replay-ok.json": {
        "sha256": "4f779e379be85da5955540bd37fe4647bd3ebb7c4d5b07b1ddfa484b7a01f961",
        "bytes": 5165
    }
}
ABSENT = ["lean/.lake/build/lib/lean/P196/UniformCapGluing/RightWidthFive." + suffix
          for suffix in ("olean", "trace", "ilean")]
RECEIPT = "reports/research/AAECRightWidthFiveHosted/history/attempt01/canonical_receipt.json.raw"

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def pin(rel, expected, observations):
    path = ROOT / rel
    require(path.is_file() and not path.is_symlink(), "Missing regular file: " + rel)
    raw = path.read_bytes()
    observed = {"sha256": hashlib.sha256(raw).hexdigest(), "bytes": len(raw)}
    observations[rel] = observed
    require(observed == expected, "Exact bytes differ: " + rel)
    return raw

def main():
    result = {
        "schema": "P196_AAEC_WIDTH5_GENUINE_CACHE_PROGRESS_PREFLIGHT",
        "status": "FAILED_OR_INCOMPLETE",
        "original_run_id": SOURCE_RUN, "original_input_commit": SOURCE_COMMIT,
        "original_status": "WHOLE_INVOCATION_WALL_LIMIT_ZERO_ACCEPTANCE",
        "expected_cache_key": CACHE_KEY,
        "actual_cache_matched_key": os.environ.get("AAEC_CACHE_MATCHED_KEY", ""),
        "actual_exact_cache_hit": os.environ.get("AAEC_CACHE_HIT", ""),
        "checked_files": {}, "checked_absent_paths": [], "selected_ledger_entries": {},
        "dependency_cache_members_individually_inventoried": False,
        "proof_build_calls": 0, "official_replay_calls": 0, "cache_or_ledger_writes": 0,
        "accepted_targets": 0, "fresh_official_replays_still_required": 2,
        "accepted_unchanged_replays_allowed": 0,
        "scope": "Cache provenance only; canonical Lake checks and two fresh official replays remain mandatory.",
    }
    output = Path(os.environ["RUNNER_TEMP"]) / "aaec-right-width-five-setup/CACHE_PROGRESS_PREFLIGHT.json"
    require(not output.exists() and not output.is_symlink(), "Cache preflight output already exists")
    try:
        raw = MANIFEST.read_bytes()
        require(hashlib.sha256(raw).hexdigest() == os.environ["EXPECTED_MANIFEST_SHA256"],
                "Manifest differs from workflow pin")
        manifest = json.loads(raw)
        self_rel = str(Path(__file__).resolve().relative_to(ROOT))
        row = manifest["payload_files"][self_rel]
        pin(self_rel, {"sha256": row["sha256"], "bytes": row["bytes"]}, result["checked_files"])
        require(manifest["modules"] == MODULES
                and manifest["source_dependency_count"] == 262
                and manifest["baseline_commit"] == "4782213c957a5ec45b95be1d8bd7013005098562",
                "Original selected source or context scope differs")
        require(manifest["acceptance"]["fresh_official_replay_count"] == 2
                and manifest["acceptance"]["accepted_unchanged_replay_count"] == 0,
                "Fresh official replay contract differs")
        prior = manifest["cache_continuation"]
        require(prior["original_run_id"] == SOURCE_RUN
                and prior["original_input_commit"] == SOURCE_COMMIT
                and prior["exact_restore_key"] == CACHE_KEY,
                "Original cache provenance differs")
        require(result["actual_cache_matched_key"] == CACHE_KEY
                and result["actual_exact_cache_hit"] == "true",
                "The exact original saved cache was not restored")
        original = json.loads(pin(RECEIPT,
            {"sha256": "bbf4a2659b8221268be6e038807c3186ab9a2f672ff2b27632008d74766da386",
             "bytes": 99843}, result["checked_files"]))
        require(original["native_returncode"] == -9
                and original["watchdog_trigger"] == "WHOLE_INVOCATION_WALL_LIMIT",
                "Original incomplete invocation evidence differs")
        for rel, expected in PINS.items():
            pin(rel, expected, result["checked_files"])
        for rel in ABSENT:
            path = ROOT / rel
            require(not path.exists() and not path.is_symlink(),
                    "Unexpected unaccepted wrapper output: " + rel)
            result["checked_absent_paths"].append(rel)
        ledger = json.loads((ROOT / "lean/.lake/kernel-replay-ok.json").read_bytes())
        require(isinstance(ledger, dict), "Original ledger is not a module map")
        result["selected_ledger_entries"] = {module: ledger.get(module) for module in MODULES}
        require(all(module not in ledger for module in MODULES),
                "Unexpected selected-module replay evidence; preserve it and stop")
        result["status"] = "PASS_CACHE_PROVENANCE_ONLY"
    except Exception as exc:
        result["error"] = {"type": type(exc).__name__, "message": str(exc)}
    output.parent.mkdir(parents=True, exist_ok=True)
    encoded = (json.dumps(result, indent=2, sort_keys=True) + "\n").encode()
    with output.open("xb") as stream:
        stream.write(encoded)
    print(json.dumps({"record": "CACHE_PROGRESS_PREFLIGHT.json",
                      "sha256": hashlib.sha256(encoded).hexdigest(),
                      "value": result}, sort_keys=True), flush=True)
    return 0 if result["status"] == "PASS_CACHE_PROVENANCE_ONLY" else 1

if __name__ == "__main__":
    sys.exit(main())

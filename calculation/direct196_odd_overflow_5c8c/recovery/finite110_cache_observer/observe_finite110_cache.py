#!/usr/bin/env python3
"""Observe existing Finite110 cache bytes; never run Lean or write a ledger."""
import argparse
import hashlib
import json
import os
import stat
from pathlib import Path

MODULE = "P196.Direct196Overflow.Finite110"
SOURCE_SHA256 = "1ff4bcbec4805fd32f581a33c314c9716b6e9dded32d871882d015472542ab33"
TOOLCHAIN = "leanprover/lean4:v4.19.0"
TOOLCHAIN_SHA256 = "55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea"
REPLAY_KEY = "62ea918fb960cd3e1433fd9c78fe4868908bfcc290a61d3682f80017a5d17637"
ORIGINAL_SOURCE_COMMIT = "3be5df40d01b1b7a2583097fac19ecb983d4adf2"
ORIGINAL_REPORT_SHA256 = "1626ebe3911ec0ef2a2b30b351a4b8dc36375372e73b77d3c05214ffec7af840"
VERIFIER_SHA256 = "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"


def snapshot(st):
    return [st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns]


def within(path, parent):
    try:
        path.relative_to(parent)
        return True
    except ValueError:
        return False


def observe(root, output, relative, name, replay_digest=None):
    path = root / relative
    result = {"input": relative, "export": None}
    try:
        before = path.lstat()
    except FileNotFoundError:
        return {**result, "status": "missing"}
    except OSError as error:
        return {**result, "status": "read_error", "error": str(error)}
    if not stat.S_ISREG(before.st_mode) or not within(path.resolve(), root):
        return {**result, "status": "not_regular_within_checkout"}
    destination = output / name
    digest = hashlib.sha256()
    count = 0
    try:
        with path.open("rb") as source, destination.open("xb") as target:
            opened = os.fstat(source.fileno())
            for block in iter(lambda: source.read(1 << 20), b""):
                target.write(block)
                digest.update(block)
                if replay_digest is not None:
                    replay_digest.update(block)
                count += len(block)
            closed = os.fstat(source.fileno())
        current = path.lstat()
    except OSError as error:
        return {**result, "status": "read_error", "export": name,
                "bytes_written": count, "error": str(error)}
    stable = snapshot(before) == snapshot(opened) == snapshot(closed) == snapshot(current)
    return {**result, "status": "present" if stable else "changed_during_copy",
            "export": name, "bytes": count, "sha256": digest.hexdigest(),
            "snapshot": snapshot(current), "stable": stable}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", help="New directory strictly inside RUNNER_TEMP")
    args = parser.parse_args()
    root = Path.cwd().resolve()
    temporary = Path(os.environ["RUNNER_TEMP"]).resolve()
    output = Path(args.output_dir).resolve() if args.output_dir else temporary / "finite110-cache-observation"
    if output == temporary or not within(output, temporary):
        raise ValueError("output must be a new child directory of RUNNER_TEMP")
    if within(output, root) or within(root, output):
        raise ValueError("observation output must be outside the checkout")
    output.mkdir(parents=True, exist_ok=False)

    source_path = "lean/P196/Direct196Overflow/Finite110.lean"
    object_stem = "lean/.lake/build/lib/lean/P196/Direct196Overflow/Finite110"
    observations = {}
    observations["source"] = observe(root, output, source_path, "Finite110.lean")
    observations["toolchain"] = observe(root, output, "lean/lean-toolchain", "lean-toolchain")
    observed_toolchain = None
    tc = observations["toolchain"]
    if tc["status"] == "present" and tc["bytes"] <= 4096:
        try:
            observed_toolchain = (output / "lean-toolchain").read_text(encoding="utf-8").strip()
        except (OSError, UnicodeError) as error:
            tc["status"] = "decode_error"
            tc["error"] = str(error)
    elif tc["status"] == "present":
        tc["status"] = "oversized_toolchain"

    # Exact native replay_key formula from the unchanged verifier:
    # SHA256(toolchain.strip().encode() || object bytes || optional trace bytes).
    # This computes an observation, never an acceptance or a ledger entry.
    key = hashlib.sha256(observed_toolchain.encode()) if observed_toolchain is not None else None
    observations["object"] = observe(root, output, object_stem + ".olean", "Finite110.olean", key)
    observations["trace"] = observe(root, output, object_stem + ".trace", "Finite110.trace", key)
    for item in observations.values():
        if item["status"] == "present":
            try:
                if snapshot((root / item["input"]).lstat()) != item["snapshot"]:
                    item["status"] = "changed_after_copy"
                    item["stable"] = False
            except OSError:
                item["status"] = "changed_after_copy"
                item["stable"] = False

    computable = (key is not None and observations["object"]["status"] == "present"
                  and observations["trace"]["status"] in ("present", "missing"))
    observed_key = key.hexdigest() if computable else None
    source_matches = observations["source"].get("sha256") == SOURCE_SHA256
    toolchain_matches = (observed_toolchain == TOOLCHAIN
                         and tc.get("sha256") == TOOLCHAIN_SHA256)
    key_matches = observed_key == REPLAY_KEY
    statuses = [item["status"] for item in observations.values()]
    if all(s == "present" for s in statuses) and source_matches and toolchain_matches and key_matches:
        status = "MATCHES_PINNED_ORIGINAL_CACHE_BYTES"
    elif "missing" in statuses:
        status = "MISSING_INPUT"
    elif any(s.startswith("changed_") for s in statuses):
        status = "UNSTABLE_INPUT"
    else:
        status = "MISMATCH_OR_READ_ERROR"
    receipt = {
        "status": status,
        "kind": "READ_ONLY_CACHE_OBSERVATION_NOT_PROOF_ACCEPTANCE",
        "module": MODULE,
        "original_source_commit": ORIGINAL_SOURCE_COMMIT,
        "original_report_sha256": ORIGINAL_REPORT_SHA256,
        "original_replay_key": REPLAY_KEY,
        "expected_source_sha256": SOURCE_SHA256,
        "expected_toolchain": TOOLCHAIN,
        "expected_toolchain_file_sha256": TOOLCHAIN_SHA256,
        "replay_formula_source_verifier_sha256": VERIFIER_SHA256,
        "observed_toolchain": observed_toolchain,
        "observed_replay_key": observed_key,
        "source_matches_pin": source_matches,
        "toolchain_matches_pin": toolchain_matches,
        "replay_key_matches_pin": key_matches,
        "inputs": observations,
        "output_directory": str(output),
        "compile_or_checker_invocations": 0,
        "native_ledger_reads": 0,
        "native_ledger_writes": 0,
        "acceptance_entries_created_or_modified": False,
        "new_proof_acceptance_claimed": False,
        "network_calls": 0,
        "notes": [
            "Missing or mismatched inputs are exported only when readable, with their actual hashes.",
            "A missing trace remains explicitly missing even if the verifier's optional-trace key is computable.",
            "Exit0 means the observation receipt was written; inspect status before any independent reuse decision.",
            "No source, object, trace, verifier, toolchain, or ledger inside the checkout is modified."
        ]
    }
    (output / "receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": status, "module": MODULE,
                      "observed_replay_key": observed_key,
                      "output_directory": str(output)}, sort_keys=True))


if __name__ == "__main__":
    main()

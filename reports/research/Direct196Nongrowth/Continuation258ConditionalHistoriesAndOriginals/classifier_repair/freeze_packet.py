#!/usr/bin/env python3
"""Freeze already-created DATA artifacts into a complete portable proposal packet."""
import argparse
import hashlib
import json
from pathlib import Path


def dump(obj):
    return json.dumps(obj, ensure_ascii=False, indent=2) + "\n"


def pin(text):
    b = text.encode()
    return {"bytes": len(b), "sha256": hashlib.sha256(b).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()}


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--folder", type=Path, required=True)
    args = p.parse_args()
    root = args.folder
    output_names = ["SOURCE.lean.txt", "ImportedAudit.lean.txt", "ENDPOINTS.json", "SOURCE_PACKET.json",
                    "REPAIR.json", "AUTHOR_CHECKS.json", "SOURCE.diff"]
    files = {}
    for name in output_names:
        text = (root / "run1" / name).read_bytes().decode()
        assert text.encode() == (root / "run2" / name).read_bytes(), name
        files[name] = {**pin(text), "content": text}
    for name in ["build_proposal.py", "collect_inputs.py", "freeze_packet.py", "INPUTS.json", "DATA_REPLAY_RECEIPT.json"]:
        text = (root / name).read_bytes().decode()
        files[name] = {**pin(text), "content": text}
    reproduction = {
        "schema": "p196-complete-source-proposal-reproduction-v1",
        "status": "TWO_ACTUAL_DATA_RUNS_MATCH_NO_NATIVE",
        "command": ["python", "build_proposal.py", "--inputs", "INPUTS.json", "--out", "replay"],
        "builder": {k: files["build_proposal.py"][k] for k in ("bytes", "sha256", "git_blob")},
        "complete_inputs": {k: files["INPUTS.json"][k] for k in ("bytes", "sha256", "git_blob")},
        "expected_outputs": {name: {k: files[name][k] for k in ("bytes", "sha256", "git_blob")} for name in output_names},
        "qualification": "Python standard-library DATA only. Do not run Lean or the original driver as part of this reproduction. All complete input bodies are in INPUTS.json; absolute origin paths are provenance only.",
    }
    text = dump(reproduction)
    (root / "REPRODUCTION.json").write_bytes(text.encode())
    files["REPRODUCTION.json"] = {**pin(text), "content": text}
    source = files["SOURCE.lean.txt"]
    audit = files["ImportedAudit.lean.txt"]
    report = json.loads(files["AUTHOR_CHECKS.json"]["content"])
    packet = {
        "schema": "p196-complete-proof-scope-repair-proposal-v1",
        "status": "SOURCE_ONLY_UNCOMPILED_PROPOSAL",
        "author": "direct196_frontier; Root334 owns repair coordination",
        "module": report["module"], "endpoint": report["endpoint"], "argument_count": 9,
        "full_endpoint_count": 1, "all_six_rows_retained": True,
        "source": {k: source[k] for k in ("bytes", "sha256", "git_blob")},
        "audit": {k: audit[k] for k in ("bytes", "sha256", "git_blob")},
        "imports": ["P196.Foundations.LychrelDigitSums"],
        "adapter_folder_after_unpack": ".", "source_path": "SOURCE.lean.txt", "audit_path": "ImportedAudit.lean.txt",
        "original_failed_source": "8365a45421f3f4a6541142c290f9c481a202d458",
        "original_source_owner": "67ca4ff7122e8ffa17efd40968f283d309a225e5",
        "original_activation": "80a14a5e8d4717aa5dc66270dc06e1309bd3ff22",
        "original_failure": "One compile, exit -9 after 28.735116752002796 seconds, empty log; cause unknown, no object/replay/audit credit.",
        "private_helper_source": "16e3f8085ab69721ce82af089fa87f31c7fc8fd4",
        "prior_review_bindings": {
            "original_full9": "54c239b90dd4d4b9f805207da284441c2fd39b21",
            "helper_source_full11": "adf655c8b9070c096fbcafba2696cd3d868f7ebe",
        },
        "author_data_checks": report["checks_passed"], "author_findings": report["findings_count"],
        "two_data_runs_byte_identical": True,
        "native_actions": 0, "provider_original_acquisitions": 0, "ref_actions": 0,
        "custody_qualification": "This packet embeds complete UTF-8 files and computed identities. Genuine member creation/readbacks and packet creation/readback are separate operations recorded by the publication receipt. Embedded input records are complete preserved data, not claims that every embedded nested member was newly published individually.",
        "files": files,
    }
    text = dump(packet)
    (root / "PROPOSAL_PACKET.json").write_bytes(text.encode())
    print(dump({"packet": pin(text), "file_count": len(files), "source": packet["source"], "audit": packet["audit"],
                "author_checks": packet["author_data_checks"], "findings": packet["author_findings"]}), end="")


if __name__ == "__main__":
    main()

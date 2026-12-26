#!/usr/bin/env python3
"""Preserve provider step outcomes as data; this never grants admission."""
import argparse
import json
import os
from pathlib import Path
import sys
sys.dont_write_bytecode = True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    result = {"schema": "p196-actual20-job-outcomes-v1", "commit": os.environ.get("GITHUB_SHA"),
              "run_id": os.environ.get("GITHUB_RUN_ID"), "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
              "repository": os.environ.get("GITHUB_REPOSITORY"), "ref": os.environ.get("GITHUB_REF"),
              "outcomes": {name: os.environ.get(name) for name in ["PREPARE_OUTCOME", "RUNTIME_OUTCOME", "NATIVE_OUTCOME"]},
              "scope": {"new_modules": 15, "full_endpoints": 17, "new_native_stages": 45,
                        "old_modules": 62, "old_selected_files": 129, "old_native_stages": 0,
                        "project_closure": 77},
              "collector_native_processes": 0, "provider_original_acquisitions": 0,
              "original_evidence_transport": "ONE_UPLOAD_ARTIFACT_ZIP_ROOT_EXCLUSIVE_LATER_INTAKE",
              "new_acceptance_by_this_record": False,
              "upload_outcome": "Not yet known at the time this pre-upload record is written"}
    destination = args.output.absolute()
    if any(path.is_symlink() for path in [destination, *destination.parents]):
        raise ValueError("Unsafe outcome path")
    destination.parent.mkdir(parents=True, exist_ok=True)
    with destination.open("x") as handle:
        handle.write(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()

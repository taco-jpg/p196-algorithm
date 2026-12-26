#!/usr/bin/env python3
"""Preserve hosted-step outcomes only; no proof launch, acceptance or publication."""
import argparse
import json
import os
from pathlib import Path

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    output = args.output.absolute()
    if any(path.is_symlink() for path in [output, *output.parents]):
        raise ValueError("Symlink rejected")
    if output.exists():
        raise ValueError("Original job outcome must not be overwritten")
    result = {
        "schema": "p196-seventeen-nine-following-two-original-job-outcomes-v1",
        "status": "WORKFLOW_OUTCOMES_RECORDED_NO_ACCEPTANCE_CLAIM",
        "source_commit": os.environ.get("GITHUB_SHA"),
        "workflow_run": os.environ.get("GITHUB_RUN_ID"),
        "workflow_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "branch": os.environ.get("GITHUB_REF_NAME"),
        "repository": os.environ.get("GITHUB_REPOSITORY"),
        "outcomes": {name: os.environ.get(name) for name in
                     ["PREPARE_OUTCOME", "RUNTIME_OUTCOME", "NATIVE_OUTCOME"]},
        "canonical_acceptance_claimed": False,
        "publisher_executed": False,
        "native_processes_launched_by_this_recorder": 0,
    }
    output.parent.mkdir(parents=True, exist_ok=True)
    with output.open("x", encoding="utf-8") as handle:
        handle.write(json.dumps(result, ensure_ascii=False, indent=2) + "\n")

if __name__ == "__main__":
    main()

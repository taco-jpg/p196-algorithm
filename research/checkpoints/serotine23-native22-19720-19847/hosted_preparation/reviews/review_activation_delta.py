#!/usr/bin/env python3
"""Check only an authorized metadata activation delta; never activate or execute controls."""
import argparse
import hashlib
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def normalized_activation(value):
    copy = dict(value)
    for key in ("enabled", "status", "coordination_reference"):
        copy.pop(key)
    return copy


def normalized_plan(value):
    copy = dict(value)
    copy.pop("activation")
    copy.pop("pending_activation_requirements")
    return copy


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--candidate", type=Path, default=HERE.parent)
    parser.add_argument("--contract", type=Path, default=HERE / "activation_delta_contract.json")
    parser.add_argument("--published-workflow", type=Path)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    contract = read(args.contract)
    assert contract["status"] == "STATIC_REVIEW_PASSED_ACTIVATION_DELTA_ONLY"
    old_manifest = contract["baseline"]["controls_manifest"]
    old_activation = contract["baseline"]["activation"]
    old_plan = contract["baseline"]["plan"]
    manifest = read(args.candidate / "controls_manifest.json")
    activation = read(args.candidate / "activation.json")
    plan = read(args.candidate / "plan.json")
    assert set(activation) == set(old_activation)
    assert old_activation["enabled"] is False and activation["enabled"] is True
    assert isinstance(activation["status"], str) and activation["status"].startswith("ENABLED_")
    assert isinstance(activation["coordination_reference"], str) and activation["coordination_reference"].strip()
    assert normalized_activation(activation) == normalized_activation(old_activation)
    assert set(plan) == set(old_plan)
    assert isinstance(plan["activation"], str) and plan["activation"].startswith("ENABLED_")
    assert plan["pending_activation_requirements"] in (old_plan["pending_activation_requirements"], [])
    assert normalized_plan(plan) == normalized_plan(old_plan)
    assert {k: v for k, v in manifest.items() if k != "files"} == {
        k: v for k, v in old_manifest.items() if k != "files"
    }
    assert set(manifest["files"]) == set(old_manifest["files"])
    modified = []
    for name, pin in manifest["files"].items():
        path = args.candidate / name
        assert path.is_file() and not path.is_symlink()
        assert path.stat().st_size == pin["bytes"] and digest(path) == pin["sha256"]
        if pin != old_manifest["files"][name]:
            modified.append(name)
            assert name in {"activation.json", "plan.json"}, name
    assert set(modified) == {"activation.json", "plan.json"}
    published = None
    if args.published_workflow:
        published = {
            "path": str(args.published_workflow),
            "sha256": digest(args.published_workflow),
            "bytes": args.published_workflow.stat().st_size,
        }
        assert published["sha256"] == old_manifest["files"]["workflow.yml.disabled"]["sha256"]
        assert published["bytes"] == old_manifest["files"]["workflow.yml.disabled"]["bytes"]
    report = {
        "schema": "p196-root23-hosted-activation-delta-review-v1",
        "status": "PASS_METADATA_ONLY_ACTIVATION_DELTA",
        "candidate": str(args.candidate.resolve()),
        "review_contract_sha256": digest(args.contract),
        "baseline_manifest_sha256": contract["baseline"]["controls_manifest_sha256"],
        "activated_manifest_sha256": digest(args.candidate / "controls_manifest.json"),
        "modified_control_files": sorted(modified),
        "protected_control_file_count": len(manifest["files"]) - 2,
        "activation_coordination_reference": activation["coordination_reference"],
        "published_workflow": published,
        "workflow_remote_publication_verified": False,
        "native_or_restore_calls": 0,
        "limitations": [
            "This check permits only the reviewed activation metadata delta and does not create or edit it.",
            "Actual immutable publication, Actions identity, restoration, and proof acceptance remain runtime obligations.",
        ],
    }
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

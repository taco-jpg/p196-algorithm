#!/usr/bin/env python3
"""Read-only source checks for the hosted restoration workflow; no network or native calls."""
import ast
import hashlib
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / "reviews/workflow_transport_initial_review.json"
EXPECTED = {
    "controls_manifest.json": "10e572febd200a0152904eb793ca1bfdfc30e1aa8a42e2439544cada6cf663ef",
    "workflow.yml.disabled": "887163024330523606d5e10b7ad0eb34eeac3f495c6135db19f324c78ed4ce59",
    "restore_inputs.py": "e2c98c4c11f2c138aafdb3552dea5274ac64bd9ebcc07db8e9d3c9ef90bedb97",
}


def main():
    inputs = {}
    contents = {}
    for rel, expected in EXPECTED.items():
        raw = (ROOT / rel).read_bytes()
        digest = hashlib.sha256(raw).hexdigest()
        assert digest == expected, (rel, digest, expected)
        inputs[rel] = {"path": str(ROOT / rel), "sha256": digest, "bytes": len(raw)}
        contents[rel] = raw.decode()
    workflow = contents["workflow.yml.disabled"]
    job_env = workflow.split("    env:\n", 1)[1].split("    steps:\n", 1)[0]
    invalid_lines = [line.strip() for line in job_env.splitlines() if "runner.temp" in line]
    assert len(invalid_lines) == 2
    tree = ast.parse(contents["restore_inputs.py"])
    funcs = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
    download = ast.get_source_segment(contents["restore_inputs.py"], funcs["download"])
    assert "shutil.copyfileobj(response,out,1024*1024)" in download
    assert "path.open('xb')" in download
    assert "checked({'path':str(path),'sha256':pin['sha256'],'bytes':pin['bytes']})" in download
    assert not any(isinstance(n, (ast.For, ast.While, ast.Try)) for n in ast.walk(funcs["download"]))
    report = {
        "schema": "p196-root23-hosted-workflow-transport-initial-review-v1",
        "status": "BLOCKED_PENDING_TWO_CONCRETE_CONTROL_REPAIRS",
        "scope": "Independent static workflow-context and artifact-transfer source inspection only",
        "inputs": inputs,
        "findings": [
            {
                "id": "job-env-runner-context",
                "status": "BLOCKING",
                "source_lines": invalid_lines,
                "statement": "Both runner.temp references occur in jobs.verify-frozen-sequence.env, where GitHub does not allow the runner context.",
                "official_reference": "https://docs.github.com/en/actions/reference/workflows-and-actions/contexts#context-availability",
                "official_allowed_contexts": ["github", "needs", "strategy", "matrix", "vars", "secrets", "inputs"],
                "parent_reported_observation": "Peer run 51655302487 produced zero jobs with the same invalid context placement; this reviewer did not retrieve that run independently.",
                "requested_repair": "Set the two paths from shell RUNNER_TEMP in the preparation step, export them for that step, and append them to GITHUB_ENV for later steps. Keep the job-level env free of runner references.",
            },
            {
                "id": "artifact-transfer-bounded-recovery",
                "status": "BLOCKING_FOR_RELIABLE_HOSTED_ACTIVATION",
                "download_source": download,
                "statement": "The downloader still uses repeated response.read(1 MiB) through shutil.copyfileobj, writes directly to the final archive path, has only a 120-second socket timeout, and has no bounded retry/deadline or durable transfer-failure receipt.",
                "parent_reported_observation": "Peer run 51655127097 timed out while reading a runtime artifact in 1 MiB chunks; this reviewer did not retrieve that run independently.",
                "existing_safeguard": "Completed downloads must match the exact pinned size and SHA256 before return. This review does not claim that a partial archive can pass verification.",
                "requested_repair": "Use smaller bounded reads, finite attempts and an overall transfer deadline; isolate partial attempts; atomically promote only exact size/SHA256 matches; retain transfer progress/failure evidence under results/input_evidence; keep all restoration work within the workflow step budget.",
            },
        ],
        "other_checks": {
            "github_authorization_not_forwarded_on_redirect": True,
            "artifact_metadata_saved_before_transfer": True,
            "artifact_size_and_sha_required_before_return": True,
            "frozen_lean_sources_edited": False,
        },
        "limitations": [
            "No workflow dispatch, controller, preflight, native executable, network transfer, or generator was run.",
            "This report covers the initial frozen control packet only; a repaired packet requires a separate pinned review.",
            "Stage ordering, actual Actions identity, accepted dependency restoration, and immutable accepted-group preservation are assigned to the independent child review.",
        ],
    }
    REPORT.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"path": str(REPORT), "sha256": hashlib.sha256(REPORT.read_bytes()).hexdigest(), "status": report["status"]}))


if __name__ == "__main__":
    main()

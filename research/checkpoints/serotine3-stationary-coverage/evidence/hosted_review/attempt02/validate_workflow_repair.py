#!/usr/bin/env python3
"""Source-only check of the runner-context repair; never invokes proof tools."""
from collections import Counter
from pathlib import Path
import hashlib
import json
import re
import shutil
import subprocess
import sys

import yaml

cp = Path(sys.argv[1]).resolve()
repo = cp.parents[2]
prior = cp / "evidence/hosted_review/attempt01"
out = cp / "evidence/hosted_review/attempt02"


def binding(path):
    data = path.read_bytes()
    return {
        "path": str(path.relative_to(repo)),
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob_sha": hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest(),
    }


workflow_path = cp / "hosted/research-serotine3-stationary-coverage.yml"
manifest_path = cp / "hosted/hosted_input_manifest.json"
bindings_path = cp / "hosted/HOSTED_DRAFT_BINDINGS.json"
old_workflow = (prior / "original_workflow.yml").read_text()
initializer = "printf 'P196_WORK_ROOT=%s/p196-serotine3-stationary\\n' \"$RUNNER_TEMP\" >> \"$GITHUB_ENV\"\n"
old_env = "      P196_WORK_ROOT: ${{ runner.temp }}/p196-serotine3-stationary\n"
assert old_workflow.count(old_env) == 1
expected = old_workflow.replace(old_env, "").replace(
    "    steps:\n",
    "    steps:\n      - name: Initialize the isolated work path\n"
    "        shell: bash\n        run: |\n          " + initializer + "\n",
    1,
)
assert workflow_path.read_text() == expected
doc = yaml.load(workflow_path.read_text(), Loader=yaml.BaseLoader)
job = doc["jobs"]["missing_stages"]
steps = job["steps"]
assert "P196_WORK_ROOT" not in job["env"]
assert steps[0] == {"name": "Initialize the isolated work path", "shell": "bash", "run": initializer}
shell = subprocess.run(["bash", "-n"], input=initializer, text=True, capture_output=True)
assert shell.returncode == 0, shell.stderr

old_manifest = json.loads((prior / "original_hosted_input_manifest.json").read_text())
manifest = json.loads(manifest_path.read_text())
expected_manifest = json.loads(json.dumps(old_manifest))
wf_binding = binding(workflow_path)
expected_manifest["workflow"]["sha256"] = wf_binding["sha256"]
wf_rows = [x for x in expected_manifest["pinned_files"] if x["path"] == expected_manifest["workflow"]["draft_path"]]
assert len(wf_rows) == 1
wf_rows[0]["sha256"] = wf_binding["sha256"]
wf_rows[0]["bytes"] = wf_binding["bytes"]
assert manifest == expected_manifest

old_bindings = json.loads((prior / "original_HOSTED_DRAFT_BINDINGS.json").read_text())
bindings = json.loads(bindings_path.read_text())
expected_bindings = json.loads(json.dumps(old_bindings))
updated_paths = []
for row in expected_bindings["files"]:
    path = Path(row["local_path"])
    actual = binding(path)
    if path in (workflow_path, manifest_path):
        for key in ("bytes", "sha256", "git_blob_sha"):
            row[key] = actual[key]
        updated_paths.append(row["path"])
    assert all(row[key] == actual[key] for key in ("path", "bytes", "sha256", "git_blob_sha"))
assert len(updated_paths) == 2
assert bindings == expected_bindings

# Exact availability table used below is from the official GitHub contexts page.
step_contexts = set("github needs strategy matrix job runner env vars secrets steps inputs".split())
checks = []


def walk(node, path=()):
    if isinstance(node, dict):
        for key, value in node.items():
            walk(value, path + (str(key),))
    elif isinstance(node, list):
        for index, value in enumerate(node):
            walk(value, path + (index,))
    elif isinstance(node, str):
        expressions = re.findall(r"\$\{\{\s*(.*?)\s*\}\}", node, re.S)
        if path[-1:] == ("if",) and not expressions:
            expressions = [node]
        for expression in expressions:
            if path[:1] == ("concurrency",):
                location = "concurrency"
                allowed = set("github inputs vars".split())
                functions = set()
            elif path[:3] == ("jobs", "missing_stages", "env"):
                location = "jobs.<job_id>.env"
                allowed = set("github needs strategy matrix vars secrets inputs".split())
                functions = set()
            elif path[:3] == ("jobs", "missing_stages", "steps") and path[4] in ("with", "if"):
                location = "jobs.<job_id>.steps." + path[4]
                allowed = step_contexts - ({"secrets"} if path[4] == "if" else set())
                functions = set("always cancelled success failure hashFiles".split()) if path[4] == "if" else {"hashFiles"}
            else:
                raise AssertionError(f"Unaudited expression location: {path}")
            roots = set(re.findall(r"(?<![\w.])([A-Za-z_][A-Za-z0-9_]*)\s*(?:\.|\[)", expression))
            calls = set(re.findall(r"(?<![\w.])([A-Za-z_][A-Za-z0-9_]*)\s*\(", expression))
            assert roots <= allowed, (path, roots - allowed)
            assert calls <= functions, (path, calls - functions)
            if path[:3] == ("jobs", "missing_stages", "steps"):
                preceding_ids = {s.get("id") for s in steps[:path[3]]}
                assert set(re.findall(r"\bsteps\.([A-Za-z_][A-Za-z0-9_]*)", expression)) <= preceding_ids
            checks.append({"path": list(path), "location": location, "contexts": sorted(roots), "functions": sorted(calls)})


walk(doc)
artifact_paths = [s["with"]["path"] for s in steps if s.get("uses", "").startswith("actions/upload-artifact@")]
assert len(artifact_paths) == 21
assert all(p.startswith("${{ runner.temp }}/p196-serotine3-stationary/artifact/") for p in artifact_paths)
report = {
    "schema": "p196-hosted-workflow-context-repair-review-v1",
    "status": "SOURCE_ONLY_PASS",
    "failure_run_id": 51647215793,
    "failure_commit": "8befdaa8085f97551656158437787450fac07030",
    "workflow": wf_binding,
    "input_manifest": binding(manifest_path),
    "frozen_bindings": binding(bindings_path),
    "validation_script": binding(Path(__file__).resolve()),
    "checks": {
        "exact_minimal_workflow_transform": True,
        "only_workflow_pin_and_size_changed_in_input_manifest": True,
        "only_workflow_and_input_manifest_binding_rows_changed": True,
        "unchanged_binding_rows": len(bindings["files"]) - 2,
        "all_current_binding_rows_verified": len(bindings["files"]),
        "yaml_parse": "PASS",
        "initializer_bash_syntax": "PASS",
        "expression_context_and_function_locations": "PASS",
        "expression_count_including_implicit_if": len(checks),
        "expression_location_counts": dict(sorted(Counter(x["location"] for x in checks).items())),
        "step_references_only_to_preceding_steps": True,
        "artifact_paths_match_initialized_work_root": len(artifact_paths),
        "total_steps": len(steps),
    },
    "official_sources": [
        "https://docs.github.com/en/actions/reference/workflows-and-actions/contexts#context-availability",
        "https://docs.github.com/en/actions/reference/workflows-and-actions/workflow-commands#setting-an-environment-variable",
    ],
    "actionlint_path": shutil.which("actionlint"),
    "validation_limit": "Static documented-context and exact-byte checks only; actual GitHub validation remains pending. No actionlint executable is available.",
    "proof_processes_launched": 0,
    "ci_runs_launched": 0,
    "repository_refs_changed": 0,
}
(out / "REPAIR_VALIDATION.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
print(json.dumps(report, indent=2, sort_keys=True))

"""Independent byte-only review of the observed GitHub context repair."""
from pathlib import Path
from copy import deepcopy
import hashlib
import json
import subprocess
import yaml

CP = Path(__file__).resolve().parents[3]
REPO = CP.parents[2]
OLD = CP / "evidence/hosted_review/attempt01"
OUT = Path(__file__).resolve().parent
WORKFLOW = "research/checkpoints/serotine3-stationary-coverage/hosted/research-serotine3-stationary-coverage.yml"
MANIFEST = "research/checkpoints/serotine3-stationary-coverage/hosted/hosted_input_manifest.json"
EXPECTED = {
    "workflow": "c7154da27f9e156a962ac6d4097d3136759ce0ac1baeed94002cf419b37690e1",
    "manifest": "6849146e697a5af1fbb3fe19741abf2976c15c3d45dcba1206b8ba5d9722902e",
    "bindings": "8cff6bd0dd842cc7c509d0f47465b6ec4140b611c48bbd5175788708e2c977a2",
}

def descriptor(path):
    data = path.read_bytes()
    return {"path": str(path.relative_to(CP)), "bytes": len(data),
            "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob_sha": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}

old_text = (OLD / "original_workflow.yml").read_text()
new_text = (REPO / WORKFLOW).read_text()
old_job_env = "      P196_WORK_ROOT: ${{ runner.temp }}/p196-serotine3-stationary\n"
initializer_text = (
    "      - name: Initialize the isolated work path\n"
    "        shell: bash\n"
    "        run: |\n"
    "          printf 'P196_WORK_ROOT=%s/p196-serotine3-stationary\\n' \"$RUNNER_TEMP\" >> \"$GITHUB_ENV\"\n\n"
)
assert old_text.count(old_job_env) == 1
assert old_text.count("    steps:\n") == 1
assert new_text == old_text.replace(old_job_env, "").replace("    steps:\n", "    steps:\n" + initializer_text)
old_yaml = yaml.load(old_text, Loader=yaml.BaseLoader)
new_yaml = yaml.load(new_text, Loader=yaml.BaseLoader)
old_job = old_yaml["jobs"]["missing_stages"]
new_job = new_yaml["jobs"]["missing_stages"]
assert len(old_job["steps"]) == 66 and len(new_job["steps"]) == 67
assert new_job["steps"][1:] == old_job["steps"]
normalized = deepcopy(new_yaml)
normalized["jobs"]["missing_stages"]["steps"].pop(0)
normalized["jobs"]["missing_stages"]["env"]["P196_WORK_ROOT"] = "${{ runner.temp }}/p196-serotine3-stationary"
assert normalized == old_yaml
assert "P196_WORK_ROOT" not in new_job["env"]
initializer = new_job["steps"][0]
assert initializer["shell"] == "bash" and "if" not in initializer
runner_paths = []
def visit_yaml(value, path=()):
    if isinstance(value, dict):
        for key, item in value.items():
            visit_yaml(item, path + (key,))
    elif isinstance(value, list):
        for index, item in enumerate(value):
            visit_yaml(item, path + (index,))
    elif isinstance(value, str) and "runner." in value:
        runner_paths.append(path)
        assert len(path) == 6 and path[:3] == ("jobs", "missing_stages", "steps") and path[-2:] == ("with", "path")
        assert value.startswith("${{ runner.temp }}/p196-serotine3-stationary/artifact/")
visit_yaml(new_yaml)
assert len(runner_paths) == 21
shell_check = subprocess.run(["bash", "-n"], input=initializer["run"], text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
assert shell_check.returncode == 0

old_manifest = json.loads((OLD / "original_hosted_input_manifest.json").read_bytes())
new_manifest = json.loads((REPO / MANIFEST).read_bytes())
normalized_manifest = deepcopy(new_manifest)
old_workflow_pin = next(x for x in old_manifest["pinned_files"] if x["path"] == WORKFLOW)
for i, row in enumerate(normalized_manifest["pinned_files"]):
    if row["path"] == WORKFLOW:
        normalized_manifest["pinned_files"][i] = old_workflow_pin
normalized_manifest["workflow"]["sha256"] = old_manifest["workflow"]["sha256"]
assert normalized_manifest == old_manifest
assert len(new_manifest["expected_endpoints"]) == 130

old_bindings = json.loads((OLD / "original_HOSTED_DRAFT_BINDINGS.json").read_bytes())
new_bindings = json.loads((CP / "hosted/HOSTED_DRAFT_BINDINGS.json").read_bytes())
assert len(new_bindings["files"]) == len(old_bindings["files"]) == 36
old_rows = {x["path"]: x for x in old_bindings["files"]}
new_rows = {x["path"]: x for x in new_bindings["files"]}
assert set(old_rows) == set(new_rows) and len(new_rows) == 36
changed_rows = [k for k in old_rows if old_rows[k] != new_rows[k]]
assert set(changed_rows) == {WORKFLOW, MANIFEST}
normalized_bindings = deepcopy(new_bindings)
normalized_bindings["files"] = old_bindings["files"]
assert normalized_bindings == old_bindings
for row in new_bindings["files"]:
    actual = descriptor(REPO / row["path"])
    assert {k: actual[k] for k in ("bytes", "sha256", "git_blob_sha")} == {k: row[k] for k in ("bytes", "sha256", "git_blob_sha")}, row["path"]
for row in new_manifest["pinned_files"]:
    actual = descriptor(REPO / row["path"])
    assert actual["bytes"] == row["bytes"] and actual["sha256"] == row["sha256"], row["path"]

failure = json.loads((OLD / "CI_VALIDATION_FAILURE.json").read_bytes())
assert failure["run_id"] == 51647215793 and failure["jobs_total_count"] == 0
assert failure["annotation"] in (OLD / "github_run_page.html").read_text()
assert json.loads((OLD / "github_jobs_api.json").read_bytes())["total_count"] == 0
for row in failure["preserved_files"]:
    actual = descriptor(CP / row["path"])
    assert actual["sha256"] == row["sha256"] and actual["bytes"] == row["bytes"]

inputs = {"workflow": descriptor(REPO / WORKFLOW), "manifest": descriptor(REPO / MANIFEST),
          "bindings": descriptor(CP / "hosted/HOSTED_DRAFT_BINDINGS.json")}
for name, expected in EXPECTED.items():
    assert inputs[name]["sha256"] == expected
report = {
    "schema": "p196-independent-workflow-context-repair-review-v1",
    "reviewer": "frontier_review",
    "status": "SOURCE_ONLY_REPAIR_REVIEW_PASS",
    "inputs": inputs,
    "observed_prior_failure": {"run_id": failure["run_id"], "commit": failure["commit"],
                               "annotation": failure["annotation"], "jobs_total_count": 0,
                               "failure_receipt": descriptor(OLD / "CI_VALIDATION_FAILURE.json")},
    "checks": {
        "exact_textual_transform": "One unsupported job environment entry removed; one first-step initializer added.",
        "all_66_previous_steps_identical_in_order": True,
        "all_20_batch_collection_upload_guards_identical": True,
        "permissions_trigger_pinned_actions_limits_and_terminal_assertion_identical": True,
        "initializer_is_first_unconditional_bash_step": True,
        "initializer_bash_syntax_returncode": shell_check.returncode,
        "remaining_runner_context_uses_in_permitted_step_with_paths": len(runner_paths),
        "manifest_changes_limited_to_workflow_hash_and_size": True,
        "unchanged_frozen_binding_rows": 34,
        "current_frozen_binding_rows_rehashed": 36,
        "current_input_pin_rows_rehashed": len(new_manifest["pinned_files"]),
        "expected_endpoint_count_unchanged": 130,
        "prior_static_reviews_and_actual_zero_job_failure_preserved": True,
    },
    "documented_context_assessment": {
        "job_env": "The runner context is not permitted in jobs.<job_id>.env.",
        "initializer": "RUNNER_TEMP and GITHUB_ENV are default variables available to steps; a value written to GITHUB_ENV is available to subsequent steps.",
        "remaining_runner_uses": "All unchanged runner.temp expressions occur in step with.path, where runner context is permitted.",
        "sources": [
            "https://docs.github.com/en/actions/reference/workflows-and-actions/contexts#context-availability",
            "https://docs.github.com/en/actions/reference/workflows-and-actions/variables#default-environment-variables",
            "https://docs.github.com/en/actions/how-tos/write-workflows/choose-what-workflows-do/use-variables#passing-values-between-steps-and-jobs-in-a-workflow",
        ],
    },
    "limits": "This is a source-only review of the narrow context repair. It does not establish successful GitHub workflow validation, proof execution, or mathematical acceptance. The earlier static review missed the context error and remains historical evidence only.",
    "native_proof_processes_launched": 0,
    "ci_runs_launched": 0,
    "repository_refs_changed": 0,
    "review_script": descriptor(Path(__file__).resolve()),
}
out = OUT / "FRONTIER_REPAIR_REVIEW.json"
out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
print(json.dumps({"status": report["status"], "review": descriptor(out), "checks": report["checks"]}, indent=2))

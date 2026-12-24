#!/usr/bin/env python3
"""Source-only checks of the sealed publication packet; never run proof programs."""
import ast
import hashlib
import json
from pathlib import Path
import re
import subprocess

import yaml

HERE = Path(__file__).resolve().parent
PAYLOAD = HERE / "payload"
PREFIX = "research/ci/serotine57_t5_canonical"
WORKFLOW = ".github/workflows/serotine57-t5-gauge-verify.yml"


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def main():
    prepared = json.loads((HERE / "preparation.json").read_text())
    for row in prepared["payload_files"]:
        raw = (PAYLOAD / row["path"]).read_bytes()
        assert len(raw) == row["bytes"] and digest(raw) == row["sha256"], row["path"]
    names = {str(path.relative_to(PAYLOAD)) for path in PAYLOAD.rglob("*") if path.is_file()}
    assert names == {row["path"] for row in prepared["payload_files"]}
    manifest_raw = (PAYLOAD / PREFIX / "input-manifest.json").read_bytes()
    assert digest(manifest_raw) == prepared["manifest_sha256"]
    manifest = json.loads(manifest_raw)
    assert manifest["unchanged_import_count"] == 38 and len(manifest["new_module_order"]) == 1 and len(manifest["selected_module_order"]) == 8 and manifest["previously_accepted_module_count"] == 45
    assert len(manifest["new_source_paths"]) == 1 and len(manifest["selected_source_paths"]) == 8 and manifest["endpoint_count"] == 47
    for row in manifest["files"]:
        path = PAYLOAD / row["path"]
        if path.is_file():
            raw = path.read_bytes()
            assert len(raw) == row["bytes"] and digest(raw) == row["sha256"], row["path"]
    workflow_raw = (PAYLOAD / WORKFLOW).read_bytes()
    workflow = workflow_raw.decode()
    assert digest(workflow_raw) == prepared["workflow_sha256"]
    normalized = workflow.replace(prepared["manifest_sha256"], "__P196_MANIFEST_SHA256__")
    assert digest(normalized.encode()) == manifest["workflow_template_sha256"]
    doc = yaml.safe_load(workflow)
    assert doc["on"]["push"]["branches"] == ["ci/serotine57-t5-gauge"]
    assert doc["permissions"] == {"contents": "read", "actions": "read"}
    assert all(x not in workflow for x in ("actions/cache", "git push", "continue-on-error", "--group"))
    assert "research/ci/serotine57_t5_gauge/" not in workflow
    job = doc["jobs"]["scoped-canonical-gate"]
    assert job["env"]["P196_EXPECTED_MANIFEST_SHA256"] == prepared["manifest_sha256"]
    assert job["env"]["KERNEL_REPLAY_BUDGET_MIN"] == "19"
    assert all("${{ runner." not in str(value) for value in job["env"].values())
    steps = job["steps"]
    restore = next(i for i, step in enumerate(steps) if step.get("id") == "intake")
    gate = next(i for i, step in enumerate(steps) if step.get("id") == "gate")
    download = next(step for step in steps if step.get("id") == "download")
    assert download["uses"] == "actions/download-artifact@v4"
    assert download["with"]["artifact-ids"] == 17795473441 and download["with"]["run-id"] == 51653028348
    assert download["with"]["merge-multiple"] is True
    seven_download = next(step for step in steps if step.get("id") == "seven_download")
    assert seven_download["with"]["artifact-ids"] == 17798464034 and seven_download["with"]["run-id"] == 51662496770
    assert seven_download["with"]["merge-multiple"] is True
    seven_intake = next(i for i, step in enumerate(steps) if step.get("id") == "seven_intake")
    assert restore < seven_intake < gate
    seven_identity = next(step for step in steps if step.get("id") == "seven_identity")
    assert seven_identity["if"] == "always() && steps.seven_intake.outcome == 'success'"
    identity = next(step for step in steps if step.get("id") == "identity")
    assert identity["if"] == "always() && steps.intake.outcome == 'success'"
    assert "restore_imports.py" not in workflow and "actions/cache" not in workflow
    for index in (gate,):
        body = steps[index]["run"]
        assert 'taskset -c "$P196_RUN_CPU"' in body
        assert "timeout --signal=TERM --kill-after=10s 1190s" in body
        assert "ulimit -v 8388608" in body and "ulimit -t 1200" in body
    shell_count = python_count = 0
    for step in steps:
        if "run" not in step:
            continue
        shell = re.sub(r"\$\{\{.*?\}\}", "placeholder", step["run"])
        result = subprocess.run(["bash", "-n"], input=shell, text=True, capture_output=True)
        assert result.returncode == 0, (step["name"], result.stderr)
        shell_count += 1
        for body in re.findall(r"<<'PY'\n(.*?)\nPY(?:\n|$)", shell, re.S):
            ast.parse(body)
            python_count += 1
    seven_helper = (PAYLOAD / PREFIX / "reuse_seven.py").read_bytes()
    seven_tree = ast.parse(seven_helper)
    assert not any(isinstance(n, ast.Import) and any(a.name in {"subprocess", "urllib", "requests"} for a in n.names) for n in ast.walk(seven_tree))
    assert "requested_replay_count']!=1" in steps[gate]["run"] and "accepted_unchanged_count']!=7" in steps[gate]["run"]
    helper = (PAYLOAD / PREFIX / "reuse_imports.py").read_bytes()
    tree = ast.parse(helper)
    assert not any(isinstance(n, ast.Import) and any(a.name == "subprocess" for a in n.names) for n in ast.walk(tree))
    flags = {arg.value for node in ast.walk(tree) if isinstance(node, ast.Call)
             and isinstance(node.func, ast.Attribute) and node.func.attr == "add_argument"
             for arg in node.args if isinstance(arg, ast.Constant) and isinstance(arg.value, str)
             and arg.value.startswith("--")}
    for node in ast.walk(tree):
        if not isinstance(node, ast.For) or not isinstance(node.target, ast.Name) or not isinstance(node.iter, (ast.Tuple, ast.List)):
            continue
        for call in ast.walk(node):
            if not isinstance(call, ast.Call) or not isinstance(call.func, ast.Attribute) or call.func.attr != "add_argument" or not call.args:
                continue
            arg = call.args[0]
            if isinstance(arg, ast.BinOp) and isinstance(arg.op, ast.Add) and isinstance(arg.left, ast.Constant) and arg.left.value == "--" and isinstance(arg.right, ast.Name) and arg.right.id == node.target.id:
                flags.update("--" + item.value for item in node.iter.elts if isinstance(item, ast.Constant) and isinstance(item.value, str))
    required = {"--repo", "--manifest", "--expected-manifest", "--artifact-root", "--checker",
                "--toolchain", "--runtime-receipt", "--expected-runtime-receipt", "--output"}
    assert required <= flags, required - flags
    result = {"status": "SOURCE_ONLY_PACKET_VALIDATED", "workflow_sha256": digest(workflow_raw),
              "manifest_sha256": digest(manifest_raw), "artifact_reuse_helper_sha256": digest(helper),
              "payload_files": len(names), "new_source_count": 1, "selected_source_count": 8, "unchanged_import_count": 45,
              "accepted_seven_overlay_sha256": digest(seven_helper),
              "shell_syntax_checks": shell_count, "inline_python_ast_checks": python_count,
              "artifact_reuse_helper_cli_static_match": True, "native_executions": 0, "external_mutations": 0}
    (HERE / "validation.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()

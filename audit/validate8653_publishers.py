#!/usr/bin/env python3
"""Controller-only syntax and preservation check for the final8653 publishers."""
import argparse, ast, hashlib, json, pathlib, re, subprocess
import yaml
p = argparse.ArgumentParser()
p.add_argument("--root", type=pathlib.Path, required=True)
p.add_argument("--report-json", type=pathlib.Path, required=True)
a = p.parse_args()
root = a.root.resolve()
assert root not in a.report_json.resolve().parents
names = [".github/workflows/research-41ada-actual196-anchor-normal-form-n.yml",".github/workflows/research-41ada-native-encoding-closure-completeness.yml"]
revision = "8653bd568362d4fd2a7a24b14aee5a7453086685"
shells = pyblocks = 0
records = []
for name in names:
    raw = (root / name).read_bytes()
    prior = subprocess.check_output(["git", "-C", str(root), "show", revision + ":" + name])
    before, after = yaml.safe_load(prior), yaml.safe_load(raw)
    assert {k: v for k, v in before.items() if k != "jobs"} == {k: v for k, v in after.items() if k != "jobs"}, name
    assert set(before["jobs"]) == set(after["jobs"]), name
    for key, old_job in before["jobs"].items():
        new_job = after["jobs"][key]
        assert {k: v for k, v in old_job.items() if k != "steps"} == {k: v for k, v in new_job.items() if k != "steps"}, name
        assert len(old_job["steps"]) == len(new_job["steps"]), name
        for old, new in zip(old_job["steps"], new_job["steps"]):
            assert {k: v for k, v in old.items() if k != "run"} == {k: v for k, v in new.items() if k != "run"}, name
            shell = new.get("run")
            if shell is None:
                continue
            prepared = re.sub(r"\$\{\{[\s\S]*?\}\}", "P196_VALIDATION", shell)
            subprocess.run(["bash", "-n"], input=prepared.encode(), check=True, capture_output=True)
            shells += 1
            lines = shell.splitlines()
            cursor = 0
            while cursor < len(lines):
                match = re.search(r"(?:python3\s+-[^\n]*?|cat\s+>[^\n]*?\.py[^\n]*?)<<\s*['\"]?([A-Za-z_][A-Za-z_0-9]*)['\"]?\s*$", lines[cursor])
                if not match:
                    cursor += 1
                    continue
                marker = match.group(1)
                end = cursor + 1
                while end < len(lines) and lines[end].strip() != marker:
                    end += 1
                assert end < len(lines), (name, marker)
                ast.parse("\n".join(lines[cursor + 1:end]), filename=name + ":" + marker)
                pyblocks += 1
                cursor = end + 1
    expected_imports = 3
    assert raw.decode().count("from research_catalog import OUTPUTS") == expected_imports, name
    records.append({"path": name, "sha256": hashlib.sha256(raw).hexdigest(),
                    "triggers_permissions_job_and_step_policies_unchanged": True})
result = {"schema": 1, "status": "passed", "publisher_count": len(names),
          "shell_blocks_parsed": shells, "python_heredocs_parsed": pyblocks,
          "proof_execution": False, "publication": False, "files": records}
a.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
print(json.dumps(result, sort_keys=True))

#!/usr/bin/env python3
"""Controller-only validation of the frozen F86 intake and its OUTPUTS alias."""
import argparse, ast, hashlib, json, pathlib, re, subprocess, sys
import yaml
p = argparse.ArgumentParser()
p.add_argument("--root", type=pathlib.Path, required=True)
p.add_argument("--report-json", type=pathlib.Path, required=True)
a = p.parse_args(); root = a.root.resolve()
assert root not in a.report_json.resolve().parents
revision = "696a4dd23f2105cf35316b542ea4966293a0efa6"
folder = "research/checkpoints/f86-cap-structural-repair2-20261224"
control = folder + "/control.py"
workflow = ".github/workflows/research-f86-cap-structural-repair2.yml"
def original(name):
    return subprocess.check_output(["git", "-C", str(root), "show", revision + ":" + name])
def sha(raw):
    return hashlib.sha256(raw).hexdigest()
old = "GENERATED = {\"docs/FILE_INDEX.md\", \"docs/FORMALIZATION_BACKLOG.md\", \"docs/RESEARCH_INDEX.md\",\n             \"docs/catalog/files.csv\", \"docs/catalog/projects.json\", \"docs/catalog/sources.json\",\n             \"docs/catalog/summary.json\", \"docs/catalog/duplicates.json\",\n             \"docs/catalog/archives.csv.gz\", \"docs/DRAFT_INDEX.md\",\n             \"docs/ARCHIVE_CONTENTS.md\", \"docs/COMPUTATION_INDEX.md\",\n             \"docs/catalog/audits.json\", \"docs/catalog/endpoints.csv\"}"
replacement = "sys.path.insert(0, str(Path(__file__).resolve().parents[3] / \"tools\"))\nfrom research_catalog import OUTPUTS\nGENERATED = set(OUTPUTS)"
prior = original(control).decode()
current = (root / control).read_text()
assert prior.count(old) == 1 and current.count(replacement) == 1
assert current.replace(replacement, old) == prior
ast.parse(current, filename=control)
old_tree = ast.parse(prior, filename=control + ":original")
old_set = next(ast.literal_eval(node.value) for node in old_tree.body
               if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == "GENERATED" for t in node.targets))
sys.path.insert(0, str(root / "tools"))
from research_catalog import OUTPUTS
assert old_set == set(OUTPUTS) and len(OUTPUTS) == 14
wr = (root / workflow).read_bytes()
assert wr == original(workflow)
doc = yaml.safe_load(wr)
shells = 0
for job in doc["jobs"].values():
    for step in job["steps"]:
        if "run" in step:
            shell = re.sub(r"\$\{\{[\s\S]*?\}\}", "P196_VALIDATION", step["run"])
            subprocess.run(["bash", "-n"], input=shell.encode(), capture_output=True, check=True)
            shells += 1
intake_name = folder + "/intake.json"
assert (root / intake_name).read_bytes() == original(intake_name)
intake = json.loads((root / intake_name).read_bytes())
assert intake["schema"] == "p196-f86-structural-right-root-compiler-repair-intake-v1"
assert intake["P196_resolved"] is False and intake["cap_witness"] is False
assert intake["bootstrap_control_sha256"] == sha(original(control))
assert intake["bootstrap_workflow_sha256"] == sha(wr)
assert intake["prebuild_capture_sha256"] == sha((root / folder / "build_capture.py").read_bytes())
payload = intake["payload"]; seen = set(); lean = {}; registries = {}
for row in payload:
    name = row["path"]
    assert name not in seen and not pathlib.PurePosixPath(name).is_absolute() and ".." not in pathlib.PurePosixPath(name).parts
    seen.add(name); raw = (root / name).read_bytes()
    assert sha(raw) == row["sha256"] and len(raw) == row["bytes"], name
    expected_blob = row.get("git_blob_sha") or row.get("sha")
    if expected_blob:
        blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        assert blob == expected_blob, name
    if name.startswith("lean/") and name.endswith(".lean"):
        lean[name] = row["sha256"]
    if name.startswith("lean/registry.d/") and name.endswith(".json"):
        registries.update(json.loads(raw))
assert len(payload) == len(seen) == 87
assert lean == intake["source_modules"] and len(lean) == 33
assert len(registries) == 6
assert sum(len(g["endpoints"]) for g in registries.values()) == intake["registered_endpoint_entries"] == 34
result = {"schema": 1, "status": "passed", "source_commit": revision,
          "publisher_control": control, "original_control_sha256": sha(original(control)),
          "current_control_sha256": sha((root / control).read_bytes()),
          "exact_non_output_bytes_preserved": True, "workflow_unchanged": True,
          "canonical_outputs": len(OUTPUTS), "shell_blocks_parsed": shells,
          "intake_payload_files": len(payload), "lean_sources": len(lean),
          "registry_groups": len(registries), "endpoint_registrations": 34,
          "proof_execution": False, "proof_acceptance": False,
          "historical_bootstrap_hashes_preserved": True}
a.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
print(json.dumps(result, sort_keys=True))

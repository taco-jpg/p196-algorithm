#!/usr/bin/env python3
"""Collect original failed-target diagnostics; never claim acceptance."""
import hashlib, json, os, pathlib, subprocess, sys, tarfile, time, urllib.request
SOURCE = "599f680b1581981b137ce3e37aa8d67f7b0ddd7a"
INPUTS_SHA = "3f678af7d759b1cfd2f9322c8987e8766117efd04bb104ce9c73b809999eeed8"
TARGETS = ["Terminal53C4BackFinite", "Terminal53TwelveBackFinite", "Terminal49OneBack", "Terminal53FourteenBackFinite"]
NEW_PRESENT = ["StationaryNineTail", "Terminal48Back", "Terminal48BackFinite", "Terminal49OneBackFinite", "Terminal53B13BackFinite", "Terminal53C13BackFinite", "Terminal53C13BoundaryFinite", "Terminal53SixFourthRefinement", "Terminal53SixPredecessor", "WidthSix"]
PINS = {
 "artifact-source.json": (42658, "86fbefa96cdb900b4dcfb1ee63cba935bb7ffeb0cf1c66e6d4be5254d833e8b2"),
 "cache-files.json": (350145, "4d0e9c6768c89a715836b0e5eff1892a10a26222736f3f8ccca2032290990399"),
 "evidence/w20-downstream-verification.json": (817062, "8d7b9331411daaefe28ac346f5e426b25b40ff224030ea2983f59b1971705715"),
 "evidence/w20-resource-monitor.json": (24234, "51b3f9b12c3b55d4a8e081df0d477efe791e91ef822b89087f46a31933726a9d")}
ROOT = pathlib.Path.cwd().resolve()
TEMP = pathlib.Path(os.environ["RUNNER_TEMP"]).resolve()
OUT = TEMP / "w20-failed-target-diagnostics"
DOWNLOAD = TEMP / "w20-failed-target-partial"
GATE = ROOT / "research/checkpoints/494839-w20-post50-gate"
def digest(data):
 return hashlib.sha256(data).hexdigest()
def sha(path):
 return digest(pathlib.Path(path).read_bytes())
def read(path):
 return json.loads(pathlib.Path(path).read_text())
def write(name, value):
 OUT.mkdir(parents=True, exist_ok=True)
 path = OUT / name
 assert not path.is_symlink()
 path.write_text(json.dumps(value, sort_keys=True, indent=2) + "\n")
def api(path):
 req = urllib.request.Request("https://api.github.com/repos/taco-jpg/p196-algorithm/" + path,
  headers={"Authorization": "Bearer " + os.environ["GITHUB_TOKEN"], "Accept": "application/vnd.github+json"})
 with urllib.request.urlopen(req, timeout=60) as response:
  return json.load(response)
def config():
 assert subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip() == SOURCE
 assert sha(GATE / "INPUTS.json") == INPUTS_SHA
 assert sha(GATE / "gate/resource_monitor.py") == "69cf9bc589657b925b7bc67b4f7c07aef7c128bf857cbda365f6f69638018f04"
 cfg = read(GATE / "INPUTS.json")
 for module, h in cfg["preservation_import_closure_sha256"].items():
  assert sha(ROOT / "lean" / (module.replace(".", "/") + ".lean")) == h
 for name in TARGETS:
  path = ROOT / ("lean/P196/W20ScalarT240/" + name + ".lean")
  for line in path.read_text().splitlines():
   if line.startswith("import "):
    assert all(x == "Std" or x in cfg["preservation_import_closure_sha256"] for x in line[7:].split())
 assert read(ROOT / "lean/lake-manifest.json")["packages"] == []
 return cfg
def metadata():
 config()
 run = api("actions/runs/51652801283")
 artifact = api("actions/artifacts/17794044299")
 assert run["head_sha"] == SOURCE and run["status"] == "completed" and run["conclusion"] == "failure"
 assert artifact["workflow_run"]["id"] == 51652801283 and artifact["workflow_run"]["head_sha"] == SOURCE
 assert artifact["size_in_bytes"] == 21781876 and not artifact["expired"]
 assert artifact["digest"] == "sha256:9fc00bf793ba5587aa40f630f4bca03a1b83d7972f889f093ab264938cd7e6f3"
 write("original-run-and-artifact.json", {"run": run, "artifact": artifact,
  "workflow_source_commit": os.environ["GITHUB_SHA"], "compiled_source_commit": SOURCE, "acceptance_inferred": False})
def prepare():
 cfg = config()
 for name, (size, h) in PINS.items():
  raw = (DOWNLOAD / name).read_bytes()
  assert len(raw) == size and digest(raw) == h
 doc, files = read(DOWNLOAD / "artifact-source.json"), read(DOWNLOAD / "cache-files.json")
 old, resource = read(DOWNLOAD / "evidence/w20-downstream-verification.json"), read(DOWNLOAD / "evidence/w20-resource-monitor.json")
 assert doc["status"] == "UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS"
 assert doc["source_commit"] == old["source_commit"] == resource["source_commit"] == SOURCE
 assert doc["current_import_closure_sha256"] == cfg["preservation_import_closure_sha256"]
 assert old["status"] == "failed" and old["phases"]["build"]["status"] == "failed"
 assert resource["violations"] == [] and not (set(resource["module_totals_seconds"]) & set(cfg["expected_existing87_sha256"]))
 assert len(files["files"]) == 685
 for module, h in doc["current_import_closure_sha256"].items():
  assert sha(DOWNLOAD / ("sources/lean/" + module.replace(".", "/") + ".lean")) == h
 archive = DOWNLOAD / "lake.tar.zst"
 assert archive.stat().st_size == 15622704
 assert sha(archive) == "b1c70ff83293d6c3dbe874fa1570fcb5f6bb19bd1f6fb2f676b65ef3baef6ecc"
 cache = ROOT / "lean/.lake"
 assert not cache.exists() and not cache.is_symlink()
 raw_tar = TEMP / "w20-failed-target-partial.tar"
 with raw_tar.open("xb") as stream:
  subprocess.run(["zstd", "-dc", str(archive)], stdout=stream, check=True, timeout=120)
 seen = set()
 with tarfile.open(raw_tar, "r:") as tar:
  for member in tar:
   rel = pathlib.PurePosixPath(member.name)
   assert member.isfile() and not member.issym() and not member.islnk()
   assert not rel.is_absolute() and ".." not in rel.parts and str(rel) == member.name and rel.parts[0] == ".lake"
   assert member.name in files["files"] and member.name not in seen
   pin = files["files"][member.name]
   assert member.size == pin["bytes"]
   data = tar.extractfile(member).read()
   assert len(data) == pin["bytes"] and digest(data) == pin["sha256"]
   target = ROOT / "lean" / member.name
   assert target.resolve().is_relative_to(cache)
   target.parent.mkdir(parents=True, exist_ok=True)
   assert not target.exists() and not target.is_symlink()
   with target.open("xb") as output:
    output.write(data)
   seen.add(member.name)
 assert seen == set(files["files"])
 raw_tar.unlink()
 expected_present = set(cfg["expected_existing87_sha256"]) | {"P196.W20ScalarT240." + n for n in NEW_PRESENT}
 actual_present = {m for m in cfg["preservation_import_closure_sha256"] if (cache / "build/lib/lean" / (m.replace(".", "/") + ".olean")).is_file()}
 assert actual_present == expected_present and len(actual_present) == 97
 for name in TARGETS:
  source = ROOT / ("lean/P196/W20ScalarT240/" + name + ".lean")
  for line in source.read_text().splitlines():
   if line.startswith("import "):
    assert all(m == "Std" or m in actual_present for m in line[7:].split())
 for name in TARGETS:
  assert not (cache / "build/lib/lean/P196/W20ScalarT240" / (name + ".olean")).exists()
 write("intake.json", {"status": "EXACT_PARTIAL_BYTES_RESTORED_FOR_DIAGNOSTICS", "source_commit": SOURCE,
  "workflow_source_commit": os.environ["GITHUB_SHA"], "files": files["files"],
  "ledger_sha256": sha(cache / "kernel-replay-ok.json"), "targets": TARGETS,
  "acceptance_inferred": False, "ledger_entries_created": False})
def run_targets():
 config()
 intake, results = read(OUT / "intake.json"), []
 for name in TARGETS:
  command = ["lake", "env", "lean", "--json", "P196/W20ScalarT240/" + name + ".lean"]
  started = time.monotonic()
  stdout, stderr = OUT / (name + ".stdout.jsonl"), OUT / (name + ".stderr.log")
  with stdout.open("xb") as out, stderr.open("xb") as err:
   result = subprocess.run(command, cwd=ROOT / "lean", stdout=out, stderr=err)
  row = {"module": "P196.W20ScalarT240." + name, "command": command,
   "returncode": result.returncode, "elapsed_seconds": time.monotonic() - started,
   "stdout": stdout.name, "stdout_bytes": stdout.stat().st_size, "stdout_sha256": sha(stdout),
   "stderr": stderr.name, "stderr_bytes": stderr.stat().st_size, "stderr_sha256": sha(stderr)}
  results.append(row)
  write("results.json", {"status": "DIAGNOSTICS_IN_PROGRESS", "compiled_source_commit": SOURCE,
   "workflow_source_commit": os.environ["GITHUB_SHA"], "results": results,
   "acceptance_claimed": False, "official_replays": 0})
  print(json.dumps(row, sort_keys=True), flush=True)
 for name, pin in intake["files"].items():
  path = ROOT / "lean" / name
  assert path.stat().st_size == pin["bytes"] and sha(path) == pin["sha256"]
 assert sha(ROOT / "lean/.lake/kernel-replay-ok.json") == intake["ledger_sha256"]
 write("results.json", {"status": "ALL_FOUR_DIAGNOSTICS_RECORDED", "compiled_source_commit": SOURCE,
  "workflow_source_commit": os.environ["GITHUB_SHA"], "results": results,
  "acceptance_claimed": False, "official_replays": 0, "all_restored_outputs_unchanged": True, "ledger_unchanged": True})
def verify():
 config()
 result, resource = read(OUT / "results.json"), read(OUT / "resource-monitor.json")
 assert result["status"] == "ALL_FOUR_DIAGNOSTICS_RECORDED" and len(result["results"]) == 4
 assert resource["violations"] == [] and resource["canonical_returncode"] == 0
 assert set(resource["module_totals_seconds"]) == {"P196.W20ScalarT240." + n for n in TARGETS}
 assert all(x["kind"] == "compile" for x in resource["invocations"])
 write("COMPLETION.json", {"status": "DIAGNOSTIC_COLLECTION_COMPLETED",
  "compiled_source_commit": SOURCE, "workflow_source_commit": os.environ["GITHUB_SHA"],
  "resource_sha256": sha(OUT / "resource-monitor.json"), "results_sha256": sha(OUT / "results.json"),
  "target_exit_codes": {x["module"]: x["returncode"] for x in result["results"]},
  "acceptance_claimed": False, "accepted_foundations_recompiled": False, "official_replays": 0, "ledger_modified": False})
if __name__ == "__main__":
 {"metadata": metadata, "prepare": prepare, "run": run_targets, "verify": verify}[sys.argv[1]]()

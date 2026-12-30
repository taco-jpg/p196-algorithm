#!/usr/bin/env python3
"""Collect original failed-target diagnostics; never claim acceptance."""
import hashlib, json, os, pathlib, re, runpy, subprocess, sys, tarfile, time, urllib.request
SOURCE = "c1358f81037671b62473cb23d9722cb4cc7863ca"
INPUTS_SHA = "f84aad27cb92568b3d9c6843f4bda6f43c5fc9fad5afb3d0ac233290524ae8f5"
TARGETS = ['Terminal48B14BackFinite', 'Terminal43NineCut', 'Terminal44B14Boundary', 'Head9Third43Cut', 'Head45EarlierSeconds', 'Terminal48C14BackFinite', 'Terminal48C5BackFinite', 'Terminal48D14BackFinite', 'Terminal48D5BackFinite']
PINS = {'artifact-source.json': (57621, '97e94e266c15d11e6f54027301f00aa4c7ead2a4b6a334a564e3b0f63cc0b9a5'), 'cache-files.json': (433261, 'e48d2cc16d6cd94b134e07e2def1b488c63ba8225c7b3172652269ba128b3dd0'), 'evidence/w20-downstream-verification.json': (821221, '569d74d310787c2e7672bbb26674f66f06db67f1eca82c02d8f4ff3d523531cf'), 'evidence/w20-resource-monitor.json': (31390, 'bcad3dcb6c1ee68515e2eee439b01434a8b69718276bca9846001aa78081b3d4')}
ROOT = pathlib.Path.cwd().resolve()
TEMP = pathlib.Path(os.environ["RUNNER_TEMP"]).resolve()
OUT = TEMP / "w20-failed-target-diagnostics"
DOWNLOAD = TEMP / "w20-failed-target-partial"
GATE = ROOT / "research/checkpoints/494839-w20-post23-31-gate"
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
  relative = "lean/P196/W20ScalarT240/" + name + ".lean"
  path = ROOT / relative
  pin = cfg["source_files"][relative]
  assert path.is_file() and not path.is_symlink()
  assert path.stat().st_size == pin["bytes"] and sha(path) == pin["sha256"]
 assert read(ROOT / "lean/lake-manifest.json")["packages"] == []
 return cfg
def metadata():
 config()
 run = api("actions/runs/51673925052")
 artifact = api("actions/artifacts/17804362163")
 assert run["head_sha"] == SOURCE and run["status"] == "completed" and run["conclusion"] == "failure"
 assert artifact["workflow_run"]["id"] == 51673925052 and artifact["workflow_run"]["head_sha"] == SOURCE
 assert artifact["size_in_bytes"] == 30300331 and not artifact["expired"]
 assert artifact["digest"] == "sha256:bdd6869acc30e2143ca390b3447725a4d1082419ec1ea9d6bcf6b99cc70fee39"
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
 assert resource["violations"] == [] and not (set(resource["module_totals_seconds"]) & set(cfg["expected_existing112_sha256"]))
 assert len(files["files"]) == 843
 failed = {"P196.W20ScalarT240." + name for name in TARGETS}
 assert set(re.findall(r"^- (P196\.W20ScalarT240\.[A-Za-z0-9_]+)$", old["phases"]["build"]["diagnostic_tail"], re.M)) == failed
 present = {name[len(".lake/build/lib/lean/"):-len(".olean")].replace("/", ".")
            for name in files["files"] if name.startswith(".lake/build/lib/lean/") and name.endswith(".olean")}
 assert len(present) == 119 and set(cfg["expected_existing112_sha256"]) <= present
 unreplayed = present - set(cfg["expected_existing112_sha256"])
 assert len(unreplayed) == 7 and not (failed & present)
 assert set(resource["module_totals_seconds"]) == failed | unreplayed
 assert all(row["kind"] == "compile" and row["module"] in failed | unreplayed for row in resource["invocations"])
 parser = runpy.run_path(str(ROOT / "tools/lean_source.py"))
 direct_imports = {}
 for name in TARGETS:
  module = "P196.W20ScalarT240." + name
  imported = parser["imports"]((ROOT / "lean" / (module.replace(".", "/") + ".lean")).read_text())
  assert all(x == "Std" or x in present for x in imported)
  direct_imports[module] = imported
 for module, h in doc["current_import_closure_sha256"].items():
  assert sha(DOWNLOAD / ("sources/lean/" + module.replace(".", "/") + ".lean")) == h
 archive = DOWNLOAD / "lake.tar.zst"
 assert archive.stat().st_size == 22993185
 assert sha(archive) == "1e466c5fa60c2427fd4a8d6a89be0739e67373601e0a5f6c7819c60b2eb7d337"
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
 for module in cfg["expected_existing112_sha256"]:
  assert (cache / "build/lib/lean" / (module.replace(".", "/") + ".olean")).is_file()
 for name in TARGETS:
  assert not (cache / "build/lib/lean/P196/W20ScalarT240" / (name + ".olean")).exists()
 ledger_raw = (cache / "kernel-replay-ok.json").read_bytes()
 ledger = json.loads(ledger_raw)
 assert len(ledger) == 6560 and all(module not in ledger for module in failed | unreplayed)
 for name in ("w20-downstream-verification.json", "w20-resource-monitor.json"):
  (OUT / ("original-" + name)).write_bytes((DOWNLOAD / "evidence" / name).read_bytes())
 write("intake.json", {"status": "EXACT_PARTIAL_BYTES_RESTORED_FOR_DIAGNOSTICS", "source_commit": SOURCE,
  "workflow_source_commit": os.environ["GITHUB_SHA"], "files": files["files"],
  "ledger_sha256": digest(ledger_raw), "ledger_entries": len(ledger), "targets": TARGETS,
  "target_source_pins": {"P196.W20ScalarT240."+n:cfg["source_files"]["lean/P196/W20ScalarT240/"+n+".lean"] for n in TARGETS},
  "direct_imports": direct_imports, "present_objects": sorted(present),
  "unreplayed_successful_objects": sorted(unreplayed),
  "prior_failed_compile_seconds": {m:resource["module_totals_seconds"][m] for m in sorted(failed)},
  "prior_successful_object_compile_seconds": {m:resource["module_totals_seconds"][m] for m in sorted(unreplayed)},
  "original_resource_sha256": sha(DOWNLOAD / "evidence/w20-resource-monitor.json"),
  "acceptance_inferred": False, "ledger_entries_created": False})
def run_targets():
 config()
 intake, results = read(OUT / "intake.json"), []
 for name in TARGETS:
  module = "P196.W20ScalarT240." + name
  prior_cost = intake["prior_failed_compile_seconds"][module]
  remaining = 1200.0 - prior_cost - 3.0
  assert 0 <= prior_cost < 1197 and remaining > 0
  lean_command = ["lake", "env", "lean", "--json", "P196/W20ScalarT240/" + name + ".lean"]
  command = ["timeout", "--signal=TERM", "--kill-after=2s", format(remaining, ".9f") + "s"] + lean_command
  started = time.monotonic()
  stdout, stderr = OUT / (name + ".stdout.jsonl"), OUT / (name + ".stderr.log")
  with stdout.open("xb") as out, stderr.open("xb") as err:
   result = subprocess.run(command, cwd=ROOT / "lean", stdout=out, stderr=err)
  row = {"module": "P196.W20ScalarT240." + name, "command": command,
   "returncode": result.returncode, "elapsed_seconds": time.monotonic() - started,
   "lean_command": lean_command, "prior_failed_compile_seconds": prior_cost,
   "remaining_command_budget_seconds": remaining, "termination_reserve_seconds": 3,
   "timeout_wrapper_returncode": result.returncode,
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
 for name in TARGETS:
  assert not (ROOT / "lean/.lake/build/lib/lean/P196/W20ScalarT240" / (name + ".olean")).exists()
 write("results.json", {"status": "ALL_NINE_DIAGNOSTICS_RECORDED", "compiled_source_commit": SOURCE,
  "workflow_source_commit": os.environ["GITHUB_SHA"], "results": results,
  "acceptance_claimed": False, "official_replays": 0, "all_restored_outputs_unchanged": True, "ledger_unchanged": True})
def verify():
 config()
 result, resource = read(OUT / "results.json"), read(OUT / "resource-monitor.json")
 assert result["status"] == "ALL_NINE_DIAGNOSTICS_RECORDED" and len(result["results"]) == 9
 assert resource["violations"] == [] and resource["canonical_returncode"] == 0
 assert set(resource["module_totals_seconds"]) == {"P196.W20ScalarT240." + n for n in TARGETS}
 assert all(x["kind"] == "compile" for x in resource["invocations"])
 intake = read(OUT / "intake.json")
 history = {}
 for module, current in resource["module_totals_seconds"].items():
  prior = intake["prior_failed_compile_seconds"][module]
  assert 0 <= prior + current <= 1200, "Cumulative unchanged-source diagnostic budget exceeded"
  history[module] = {"source_pin": intake["target_source_pins"][module],
   "prior_failed_canonical_compile_seconds": prior, "diagnostic_compile_seconds": current,
   "cumulative_failed_source_compile_seconds": prior + current,
   "accepted_object_cost_claimed": False}
 write("failed-source-cost-history.json", {"scope": "FAILED_SOURCE_AND_DIAGNOSTIC_COSTS_ONLY",
  "original_resource_sha256": intake["original_resource_sha256"],
  "diagnostic_resource_sha256": sha(OUT / "resource-monitor.json"), "modules": history,
  "seven_unreplayed_object_costs_unchanged": intake["prior_successful_object_compile_seconds"],
  "acceptance_claimed": False, "official_replays": 0})
 write("COMPLETION.json", {"status": "DIAGNOSTIC_COLLECTION_COMPLETED",
  "compiled_source_commit": SOURCE, "workflow_source_commit": os.environ["GITHUB_SHA"],
  "resource_sha256": sha(OUT / "resource-monitor.json"), "results_sha256": sha(OUT / "results.json"),
  "target_exit_codes": {x["module"]: x["returncode"] for x in result["results"]},
  "acceptance_claimed": False, "accepted_foundations_recompiled": False, "official_replays": 0, "ledger_modified": False})
if __name__ == "__main__":
 {"metadata": metadata, "prepare": prepare, "run": run_targets, "verify": verify}[sys.argv[1]]()

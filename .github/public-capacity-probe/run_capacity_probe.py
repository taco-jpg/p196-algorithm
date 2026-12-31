#!/usr/bin/env python3
"""Execute only the exact112 synthetic capacity, order and publication controls."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import stat
import sys
import time

ROOT = Path(__file__).resolve().parent
MAP_PIN = {"bytes":6221,"sha256":"731c4df6c053f88838ecdf445d39a442591afbb66843a8a0af418c3b09af67e7","git_blob":"49be733284174519286a753be788ed680a4317c0"}

def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}

raw = (ROOT / "fixture-map.json").read_bytes()
if pin(raw) != MAP_PIN:
    raise ValueError("Exact complete fixture map")
mapping = json.loads(raw)
if (mapping["schema"] != "p196.public-capacity.offline-fixture-map.v1"
        or mapping["expected_cases"] != 112 or len(mapping["files"]) != 15):
    raise ValueError("Exact selected fixture domain")
names = set()
for row in mapping["files"]:
    name = row["path"]
    path = ROOT / name
    if (Path(name).name != name or name in names or path.is_symlink()
            or row["mode"] != "100644"):
        raise ValueError("Unsafe or duplicate source")
    names.add(name)
    info = path.lstat()
    if not stat.S_ISREG(info.st_mode) or info.st_mode & 0o111:
        raise ValueError("Exact regular non-executable source")
    if pin(path.read_bytes()) != row["identity"]:
        raise ValueError("Complete source body mismatch: "+name)

output = Path(os.environ["RUNNER_TEMP"]) / "p196-public-capacity-cases"
output.mkdir(mode=0o700, exist_ok=False)
(output / "selected-fixture-map.json").write_bytes(raw)
spec = importlib.util.spec_from_file_location("capacity_process_runtime", ROOT / "process_runtime.py")
runtime = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runtime)
runtime.enable_subreaper()
limits = {"cpu_seconds":1200, "wall_seconds":1800, "address_space_bytes":8589934592,
          "stack_bytes":67108864, "affinity_count":1, "stream_bytes_combined":67108864,
          "object_bytes":100663296, "cleanup_seconds":5, "max_descendants":128,
          "max_tracked_processes":1024, "max_proc_entries":65536}
entry = r'''
import json, os, sys, unittest
from pathlib import Path
sys.path.insert(0, str(Path.cwd()))
groups = [("test_public_manifest_rebinding",73),("test_public_outputs",30),("test_public_capacity",9)]
suite = unittest.TestSuite()
for name, count in groups:
    selected = unittest.defaultTestLoader.loadTestsFromName(name)
    if selected.countTestCases() != count:
        raise ValueError("Exact selected case group: "+name)
    suite.addTests(selected)
if suite.countTestCases() != 112:
    raise ValueError("Exact112 cases")
result = unittest.TextTestRunner(stream=sys.stdout, verbosity=2).run(suite)
accepted = (result.wasSuccessful() and result.testsRun == 112 and not result.skipped
            and not result.expectedFailures and not result.unexpectedSuccesses)
record = {"schema":"p196.public-capacity.offline-cases.v1",
          "groups":[{"module":name,"expected":count} for name,count in groups],
          "run":os.environ["GITHUB_RUN_ID"],"attempt":os.environ["GITHUB_RUN_ATTEMPT"],
          "head":os.environ["GITHUB_SHA"],"tests_run":result.testsRun,
          "failures":len(result.failures),"errors":len(result.errors),
          "skipped":len(result.skipped),"expected_failures":len(result.expectedFailures),
          "unexpected_successes":len(result.unexpectedSuccesses),
          "status":"PASS" if accepted else "FAIL","native_acceptance":False,
          "physical_intake_adopted":False,"production_publication":False}
path = Path(os.environ["P196_CAPACITY_CASE_OUTPUT"]) / "cases.json"
with path.open("x",encoding="utf-8") as stream:
    stream.write(json.dumps(record,indent=2)+"\n")
print("P196_PUBLIC_CAPACITY_CASES="+json.dumps(record,sort_keys=True),flush=True)
raise SystemExit(0 if accepted else 1)
'''
env = dict(os.environ)
env.pop("GITHUB_TOKEN", None)
env["PYTHONDONTWRITEBYTECODE"] = "1"
env["P196_CAPACITY_CASE_OUTPUT"] = str(output)
cpu = min(os.sched_getaffinity(0))
phase = runtime.run_process("all112", [str(Path(sys.executable).resolve()), "-I", "-B", "-c", entry],
                            ROOT, env, output, limits, cpu, time.monotonic()+1800)
for name in ("stdout", "stderr"):
    path = Path(phase["streams"][name]["path"])
    body = path.read_bytes()
    if len(body) > 2097152:
        print(json.dumps({"stream":name,"complete_bytes":len(body),"display_is_complete":False}),flush=True)
        print(body[:65536].decode("utf-8",errors="replace"),flush=True)
        print(body[-65536:].decode("utf-8",errors="replace"),flush=True)
    else:
        print(body.decode("utf-8",errors="strict"),flush=True)
print("P196_PUBLIC_CAPACITY_PHASE="+json.dumps(phase,sort_keys=True),flush=True)
raise SystemExit(0 if phase["status"] == "PASS" else 1)

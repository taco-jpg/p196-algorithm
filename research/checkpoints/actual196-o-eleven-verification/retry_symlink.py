#!/usr/bin/env python3
"""Repair only the Lean search-root layout; preserve exact source bytes."""
import importlib.util
from pathlib import Path
import json
import os
import sys

ROOT = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("native_runner", ROOT / "run.py")
r = importlib.util.module_from_spec(spec)
spec.loader.exec_module(r)

if (ROOT / "attempt2.STARTED.json").exists():
    raise SystemExit("Second attempt already entered; refusing duplicate")
first = json.loads((ROOT / "RESULT.json").read_text())
assert first["status"] == "COMPILE_FAILED"
assert first["stages"][0]["returncode"] == 1
error = Path(first["stages"][0]["stdout"]["path"]).read_text()
assert "FastInverse.olean" in error and "does not exist" in error
plan = json.loads((ROOT / "PLAN.json").read_text())
links = []
for dep in plan["accepted_closure"]:
    for key in ["source", "object"]:
        actual = r.identity(dep[key]["path"])
        assert all(actual[k] == dep[key][k] for k in ["bytes", "sha256", "git_blob"])
    link = r.OBJECTS / Path(dep["module"].replace(".", "/")).with_suffix(".olean")
    link.parent.mkdir(parents=True, exist_ok=True)
    assert not link.exists() and not link.is_symlink()
    link.symlink_to(Path(dep["object"]["path"]))
    links.append({"link": str(link), "target": str(link.resolve()), "identity": r.identity(link)})

source = Path(plan["source"]["path"])
audit = Path(plan["audit"]["path"])
assert r.identity(source) == plan["source"]
assert r.identity(audit) == plan["audit"]
env = os.environ.copy()
env["PATH"] = str(r.LEANROOT / "bin") + os.pathsep + env.get("PATH", "")
env["LEAN_SYSROOT"] = str(r.LEANROOT)
env["LEAN_PATH"] = str(r.OBJECTS)
repair = {"schema": "p196-root531-o11-import-layout-repair-v1", "created_at": r.utc(),
          "reason": "Lean 4 resolves a module namespace from the first matching search root; the new local P196 directory masked the later provider root.",
          "first_result": first, "symlinks": links, "source_changes": 0,
          "audit_changes": 0, "dependency_execution": 0,
          "new_environment": {k: env[k] for k in ["LEAN_SYSROOT", "LEAN_PATH"]}}
r.write("IMPORT_LAYOUT_REPAIR.json", repair)
r.write("attempt2.STARTED.json", {"created_at": r.utc(), "source": r.identity(source)})
result = {"schema": "p196-root531-o11-second-native-result-v1", "status": "RUNNING",
          "module": r.MODULE, "source": r.identity(source), "audit": r.identity(audit),
          "attempt": 2, "stages": [], "source_changes": 0, "dependency_execution": 0,
          "prior_result": r.identity(ROOT / "RESULT.json"),
          "import_repair": r.identity(ROOT / "IMPORT_LAYOUT_REPAIR.json")}
r.write("RESULT_attempt2.json", result)
olean = r.OBJECTS / r.REL.with_suffix(".olean")
ilean = r.OBJECTS / r.REL.with_suffix(".ilean")
rec = r.stage("compile_attempt2", plan["compile_argv"], r.SOURCES, env)
result["stages"].append(rec)
if rec["returncode"]:
    result["status"] = "COMPILE_FAILED"
    r.write("RESULT_attempt2.json", result)
    sys.exit(1)
result["object"] = r.identity(olean)
result["ilean"] = r.identity(ilean)
r.write("RESULT_attempt2.json", result)
rec = r.stage("same_object_default_kernel_replay_attempt2", [r.CHECKER, "-v", r.MODULE], r.SOURCES, env)
result["stages"].append(rec)
assert r.identity(olean) == result["object"]
if rec["returncode"]:
    result["status"] = "REPLAY_FAILED"
    r.write("RESULT_attempt2.json", result)
    sys.exit(1)
r.write("RESULT_attempt2.json", result)
rec = r.stage("imported_full_audit_attempt2", [r.LEAN, "-j1", "-DautoImplicit=false", "-DwarningAsError=true", "-DElab.async=false", audit.name], r.AUDITS, env)
result["stages"].append(rec)
assert r.identity(olean) == result["object"]
assert r.identity(source) == plan["source"]
assert r.identity(audit) == plan["audit"]
for dep in plan["accepted_closure"]:
    for key in ["source", "object"]:
        actual = r.identity(dep[key]["path"])
        assert all(actual[k] == dep[key][k] for k in ["bytes", "sha256", "git_blob"])
result["status"] = "THREEPASS" if rec["returncode"] == 0 else "IMPORTED_AUDIT_FAILED"
result["finished_at"] = r.utc()
result["same_object_verified"] = True
result["accepted_dependency_postflight"] = "ALL_EXACT_SOURCE_OBJECT_PAIRS_UNCHANGED"
r.write("RESULT_attempt2.json", result)
print(json.dumps({"status": result["status"], "result": str(ROOT / "RESULT_attempt2.json"), "object": result["object"]}), flush=True)
sys.exit(0 if result["status"] == "THREEPASS" else 1)

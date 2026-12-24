#!/usr/bin/env python3
"""Run the unchanged canonical verifier with authentic cache reuse and bounded execution."""
from pathlib import Path
import argparse, datetime, hashlib, importlib.util, json, os, re, shutil, subprocess, sys, traceback

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
OUT = Path(os.environ["RUNNER_TEMP"]) / "serotine5-canonical-integration"
OUT.mkdir(parents=True, exist_ok=True)
PLAN = HERE / "input_pins.json"
UTILITY_SHA = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"

def digest(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()

def atomic(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_name(path.name + ".tmp")
    temp.write_text(json.dumps(value, indent=2) + "\n")
    temp.replace(path)

def git(*args):
    return subprocess.check_output(["git", "-C", str(ROOT), *args], text=True).strip()

def validate():
    assert digest(PLAN) == os.environ["PINS_SHA256"], "Input pins changed"
    p = json.loads(PLAN.read_text())
    assert re.fullmatch(r"[0-9a-f]{40}", p["base_commit"])
    assert git("rev-parse", "HEAD") == os.environ["GITHUB_SHA"], "Unexpected source head"
    subprocess.run(["git", "-C", str(ROOT), "merge-base", "--is-ancestor", p["base_commit"], "HEAD"], check=True)
    assert digest(HERE / "run_gate.py") == p["controller_sha256"]
    assert digest(HERE / "gate_utility.py") == p["utility_sha256"] == UTILITY_SHA
    for path, expected in {**p["canonical_files"], **p["reused_files"], **p["policy_files"]}.items():
        f = ROOT / path
        assert f.is_file() and not f.is_symlink(), ("Missing or symlink input", path)
        assert f.stat().st_size == expected["bytes"] and digest(f) == expected["sha256"], ("Input changed", path)
    changed = subprocess.check_output(
        ["git", "-C", str(ROOT), "diff", "--name-only", "--no-renames", "-z",
         p["base_commit"], "HEAD", "--", "lean/P196", "lean/registry.d"]).decode().split("\0")
    assert set(filter(None, changed)) == set(p["canonical_files"]), "Unexpected canonical delta"
    assert len(p["source_modules"]) == 256 and len(p["canonical_files"]) == 257
    assert (ROOT / "lean/lean-toolchain").read_text().strip() == "leanprover/lean4:v4.19.0"
    return p

def tooling(name, argv):
    log = OUT / (name + ".log")
    record = OUT / (name + ".json")
    assert not record.exists(), ("Stage already recorded", name)
    with log.open("w") as stream:
        try:
            r = subprocess.run(argv, cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT, timeout=1200)
            code, timed_out = r.returncode, False
        except subprocess.TimeoutExpired:
            code, timed_out = None, True
    result = {"stage": name, "command": argv, "exit_code": code, "wall_timeout": timed_out,
              "log_sha256": digest(log), "status": "passed" if code == 0 and not timed_out else "failed"}
    atomic(record, result)
    if result["status"] != "passed":
        raise RuntimeError("Repository maintenance failed: " + name)

def prepare():
    p = validate()
    # Fetch only immutable source snapshots needed by the existing checkpoint audit.
    commits = {"4d4dd7f7a6b7310187c28fd19a79ecd81b584b27", "ac6c154bdc8d5c9a4dafc08ffba9e34579f28476"}
    names = subprocess.check_output(["git", "-C", str(ROOT), "ls-files", "-z"]).decode().split("\0")
    for name in names:
        if name.endswith("source_manifest.json"):
            value = json.loads((ROOT / name).read_text())
            source = value.get("verified_source_commit") or value.get("source_commit")
            if source is not None:
                assert isinstance(source, str) and re.fullmatch(r"[0-9a-f]{40}", source), name
                commits.add(source)
    for source in sorted(commits):
        known = subprocess.run(["git", "-C", str(ROOT), "cat-file", "-e", source + "^{commit}"],
                               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        if known.returncode:
            subprocess.run(["git", "-C", str(ROOT), "fetch", "--no-tags", "--depth=1", "origin", source],
                           check=True, timeout=180)
    tooling("tooling-tests", ["python3", "-B", "-m", "unittest", "discover", "-s", "tools", "-p", "test_*.py"])
    tooling("catalog-write", ["python3", "tools/research_catalog.py", "--write"])
    for name, script in [("catalog-check", "research_catalog"), ("references-check", "check_references"),
                         ("checkpoints-check", "audit_checkpoints"), ("preservation-check", "audit_preservation")]:
        tooling(name, ["python3", "tools/" + script + ".py", "--check"])
    validate()
    atomic(OUT / "maintenance.json", {"status": "passed", "source_commit": git("rev-parse", "HEAD"),
                                     "base_commit": p["base_commit"],
                                     "scope": "Repository maintenance completed; native verification is a separate stage."})

def verify():
    p = validate()
    assert json.loads((OUT / "maintenance.json").read_text())["status"] == "passed"
    assert not (OUT / "canonical-verification.json").exists(), "Verifier stage already recorded"
    spec = importlib.util.spec_from_file_location("unchanged_gate_utility", HERE / "gate_utility.py")
    util = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(util)
    env = {k: v for k, v in os.environ.items()
           if not any(word in k.upper() for word in ("TOKEN", "SECRET", "PASSWORD", "CREDENTIAL"))}
    for key in ("LEAN_PATH", "LEAN4CHECKER", "LEAN_SYSROOT", "ELAN_TOOLCHAIN", "PYTHONPATH"):
        env.pop(key, None)
    env.update(LEAN_NUM_THREADS="1", KERNEL_REPLAY_JOBS="1",
               KERNEL_REPLAY_BATCH_SIZE="1", KERNEL_REPLAY_BUDGET_MIN="16")
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    action = util.run("canonical-verification",
        ["python3", "tools/verify.py", "--changed", p["base_commit"],
         "--report-json", str(OUT / "original-verifier-report.json")],
        OUT, env, ROOT, wall=1210)
    validate()
    report_path = OUT / "original-verifier-report.json"
    report = json.loads(report_path.read_text()) if report_path.exists() else {}
    passed = action["status"] == "passed" and report.get("status") == "passed"
    if passed:
        assert report["mode"] == "changed" and report["base"] == p["base_commit"]
        assert all(report["phases"][name]["status"] == "passed" for name in ("rules", "build", "kernel_replay", "axioms"))
        for module, pin in p["source_modules"].items():
            assert report["source_modules_sha256"][module] == pin["source_sha256"], module
        for group, endpoints in p["registry_endpoints"].items():
            assert set(report["endpoint_audits"][group]["observed_axioms"]) == set(endpoints), group
    atomic(OUT / "integration_result.json", {
        "status": "passed" if passed else "incomplete-or-failed",
        "source_commit": git("rev-parse", "HEAD"), "base_commit": p["base_commit"],
        "source_pins_sha256": digest(PLAN), "unchanged_verifier_sha256": digest(ROOT / "tools/verify.py"),
        "actual_action_receipt": "canonical-verification.json",
        "actual_original_verifier_report": "original-verifier-report.json" if report_path.exists() else None,
        "canonical_main_publication": False, "p196_status": "UNDECIDED",
        "cache_policy": "Only restored authentic Lake outputs and replay ledger; no synthetic trace or acceptance key."
    })
    if not passed:
        raise RuntimeError("Canonical integration is incomplete or failed; preserve authentic cache progress")

def collect():
    p = validate()
    sys.path.insert(0, str(ROOT / "tools"))
    from research_catalog import OUTPUTS
    for name in OUTPUTS:
        source = ROOT / name
        if source.is_file():
            dest = OUT / "catalog" / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, dest)
    patch = subprocess.check_output(["git", "-C", str(ROOT), "diff", "--binary", "HEAD", "--", *OUTPUTS])
    (OUT / "catalog.patch").write_bytes(patch)
    bindings = {}
    for module, expected in p["source_modules"].items():
        rel = Path(*module.split("."))
        source = ROOT / "lean" / rel.with_suffix(".lean")
        source_dest = OUT / "sources" / (str(rel) + ".lean.txt")
        source_dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, source_dest)
        assert digest(source) == expected["source_sha256"], ("Snapshot source changed", module)
        obj = ROOT / "lean/.lake/build/lib/lean" / rel.with_suffix(".olean")
        if obj.is_file() and not obj.is_symlink():
            target = OUT / "cache-objects" / rel.with_suffix(".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(obj, target)
            bindings[module] = {"source_sha256": expected["source_sha256"],
                                "object_sha256": digest(target), "object_bytes": target.stat().st_size,
                                "status": "CACHE_SNAPSHOT_ACCEPTANCE_REQUIRES_ORIGINAL_VERIFIER_EVIDENCE"}
            trace = obj.with_suffix(".trace")
            if trace.is_file() and not trace.is_symlink():
                shutil.copyfile(trace, target.with_suffix(".trace"))
    ledger = ROOT / "lean/.lake/kernel-replay-ok.json"
    if ledger.is_file() and not ledger.is_symlink():
        shutil.copyfile(ledger, OUT / "kernel-replay-ok.json")
    atomic(OUT / "cache_snapshot.json", {"schema": 1, "objects": bindings,
          "no_synthetic_cache_records": True, "snapshot_is_not_a_verification_verdict": True})
    files = {}
    for f in sorted(OUT.rglob("*")):
        if f.is_file() and f.name != "artifact_files.json":
            files[f.relative_to(OUT).as_posix()] = {"sha256": digest(f), "bytes": f.stat().st_size}
    atomic(OUT / "artifact_files.json", {"schema": 1, "files": files})
    print(json.dumps({"artifact_directory": str(OUT), "files": len(files), "cache_objects": len(bindings)}))

def main():
    mode = argparse.ArgumentParser()
    mode.add_argument("mode", choices=["prepare", "verify", "collect"])
    args = mode.parse_args()
    try:
        {"prepare": prepare, "verify": verify, "collect": collect}[args.mode]()
    except Exception as error:
        atomic(OUT / (args.mode + "_error.json"), {"status": "failed", "stage": args.mode,
               "error": repr(error), "traceback": traceback.format_exc(),
               "source_commit": os.environ.get("GITHUB_SHA"), "p196_status": "UNDECIDED"})
        raise

if __name__ == "__main__":
    main()

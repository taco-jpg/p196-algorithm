"""Restore the immutable historical21 dependency cache before accepted37 overlay."""
from __future__ import annotations

from contextlib import contextmanager
import os
from pathlib import Path
import runpy
import subprocess
import sys

ROOT = Path.cwd().resolve()
GATE = (ROOT / os.environ["GATE_ROOT"]).resolve()
API = runpy.run_path(str(GATE / "gate/gate.py"))
require, read_json, write_json, sha = (API[name] for name in ("require", "read_json", "write_json", "sha"))
cfg, _ = API["settings"]()
OLD = cfg["dependency21"]
TEMP = Path(os.environ["RUNNER_TEMP"]).resolve()
STAGE = TEMP / ("w20-dependency21-" + OLD["receipt_commit"])
HELPER = GATE / "gate/historical21_cache.py"
PLAN = TEMP / "w20-dependency21-plan.json"
RESULT = TEMP / "w20-dependency21-intake.json"
CURRENT_CACHE = ROOT / "lean/.lake"
STAGED_CACHE = STAGE / "lean/.lake"
COMPATIBILITY_PATHS = ("lean/lean-toolchain", "lean/lakefile.toml", "lean/lake-manifest.json")


def identity():
    require(OLD["receipt_commit"] == "205219b2fab52535a9e99432fc9f080757d4a296"
            and OLD["source_commit"] == "2769d8645037f2d0a459ef804a2adb72b68ef66d"
            and OLD["run_id"] == 51570179554 and OLD["run_attempt"] == 1
            and OLD["artifact_id"] == 17764716771
            and OLD["archive_sha256"] == "eb6c5db62e3565e70502f5106ed709443c74395bc01ff309d820e06725aa0485"
            and str(OLD["artifact_digest"]).removeprefix("sha256:")
                == "ddb506164df94a3b3180ee56256b8a53740181dda55dd4c416ce3e3c00674db2",
            "Dependency bootstrap is not the reviewed immutable historical21 artifact.")
    require(sha(HELPER) == "684e51cb4ca20e8c48f8aa9ceb04396e8a1997e1e9031ade20a593e1b3c41084",
            "Keep the historical intake helper byte-identical.")
    return {key: OLD[key] for key in ("receipt_commit", "source_commit", "run_id", "run_attempt",
                                     "artifact_id", "artifact_digest", "archive_sha256")}


def output(**values):
    with Path(os.environ["GITHUB_OUTPUT"]).open("a") as stream:
        for key, value in values.items():
            require("\n" not in str(value), "Invalid workflow output.")
            print(key + "=" + str(value), file=stream)


def require_empty_current_cache():
    require(not CURRENT_CACHE.exists() and not CURRENT_CACHE.is_symlink(),
            "Restore immutable dependencies before any mutable or accepted37 cache overlay.")
    require((ROOT / "lean").is_dir() and not (ROOT / "lean").is_symlink(),
            "Current Lean directory must be a real checkout directory.")
    current = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    require(current == os.environ["GITHUB_SHA"], "Dependency plan belongs to a different current source.")


def stage_sources():
    require(STAGE.parent == TEMP and not STAGE.is_symlink(), "Unsafe historical worktree path.")
    exists = subprocess.run(["git", "cat-file", "-e", OLD["receipt_commit"] + "^{commit}"],
                            cwd=ROOT, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0
    if not exists:
        subprocess.run(["git", "fetch", "--no-tags", "origin", OLD["receipt_commit"]], cwd=ROOT, check=True)
    if not STAGE.exists():
        subprocess.run(["git", "worktree", "add", "--detach", str(STAGE), OLD["receipt_commit"]],
                       cwd=ROOT, check=True)
    require(STAGE.resolve() == STAGE and STAGE.is_dir(), "Historical worktree redirects outside its real path.")
    actual = subprocess.check_output(["git", "-C", str(STAGE), "rev-parse", "HEAD"], text=True).strip()
    require(actual == OLD["receipt_commit"], "Historical worktree source differs.")
    for name, pin in OLD["files"].items():
        API["check_file"](STAGE / OLD["report"] / name, pin)
    compatibility = {}
    for name in COMPATIBILITY_PATHS:
        current, historical = ROOT / name, STAGE / name
        require(current.is_file() and historical.is_file()
                and not current.is_symlink() and not historical.is_symlink(),
                "A dependency configuration path is missing or redirected: " + name)
        require(current.read_bytes() == historical.read_bytes(),
                "Historical package/toolchain configuration differs from current sources: " + name)
        compatibility[name] = sha(current)
    require(os.stat(STAGE / "lean").st_dev == os.stat(ROOT / "lean").st_dev,
            "Historical and current caches must share a filesystem for the atomic transfer.")
    return compatibility


@contextmanager
def historical_directory():
    old_directory = Path.cwd()
    os.chdir(STAGE)
    try:
        yield
    finally:
        os.chdir(old_directory)


def historical_evidence():
    helper = runpy.run_path(str(HELPER))
    receipt, _, _, record, artifact = helper["evidence"]()
    require(receipt["source_commit"] == OLD["source_commit"]
            and record["run_id"] == OLD["run_id"]
            and record["run_attempt"] == OLD["run_attempt"]
            and record["artifact_id"] == OLD["artifact_id"]
            and artifact["archive_sha256"] == OLD["archive_sha256"],
            "Historical evidence differs from the dependency configuration.")
    return helper, receipt, artifact


def verify_actual_historical_objects():
    helper, receipt, artifact = historical_evidence()
    ledger_path = Path("lean/.lake/kernel-replay-ok.json")
    require(ledger_path.is_file() and not ledger_path.is_symlink(), "Actual historical ledger is missing.")
    ledger = read_json(ledger_path)
    keys = receipt["phases"]["kernel_replay"]["accepted_module_keys"]
    require(len(keys) == 21 and isinstance(ledger, dict), "Historical cohort or actual ledger shape differs.")
    for module, key in keys.items():
        require(ledger.get(module) == key == helper["object_key"](module, receipt["toolchain"]),
                "Historical object/trace/actual-ledger mismatch: " + module)
        stem = Path("lean/.lake/build/lib/lean").joinpath(*module.split("."))
        require(sha(str(stem) + ".olean") == artifact["objects"][module]["olean_sha256"],
                "Historical object bytes differ: " + module)
        trace = Path(str(stem) + ".trace")
        require((sha(trace) if trace.is_file() else None) == artifact["objects"][module]["trace_sha256"],
                "Historical trace bytes differ: " + module)
    return {"historical_accepted_module_keys": keys, "actual_saved_ledger_sha256": sha(ledger_path),
            "historical_module_count": len(keys), "current_cohort_acceptance_claimed": False}


def plan():
    expected = identity()
    require_empty_current_cache()
    compatibility = stage_sources()
    require(not STAGED_CACHE.exists() and not STAGED_CACHE.is_symlink(),
            "Historical dependency staging cache must start empty.")
    helper_output = TEMP / "w20-dependency21-helper-output.txt"
    helper_output.write_text("")
    env = dict(os.environ, GITHUB_OUTPUT=str(helper_output))
    with historical_directory():
        historical_evidence()
        subprocess.run([sys.executable, str(HELPER), "plan"], env=env, check=True)
    values = dict(line.split("=", 1) for line in helper_output.read_text().splitlines() if line)
    require(values.get("required") == "true"
            and values.get("artifact_id") == str(OLD["artifact_id"])
            and values.get("run_id") == str(OLD["run_id"]),
            "Exact immutable dependencies are unavailable; no current Lean build was started.")
    record = {"schema": 1, "identity": expected, "required": True,
              "current_source_commit": os.environ["GITHUB_SHA"],
              "compatibility_sha256": compatibility, "current_cache_was_absent": True,
              "mode": "immutable-historical21-full-dependencies-before-current-compact-overlay",
              "current_cohort_acceptance_claimed": False}
    write_json(PLAN, record)
    output(required="true", artifact_id=OLD["artifact_id"], run_id=OLD["run_id"])


def install(directory):
    state = read_json(PLAN)
    require(state["identity"] == identity() and state["required"] is True
            and state["current_source_commit"] == os.environ["GITHUB_SHA"],
            "No source-bound immutable dependency download was planned.")
    require_empty_current_cache()
    compatibility = stage_sources()
    require(compatibility == state["compatibility_sha256"], "Dependency configuration changed after planning.")
    require(not STAGED_CACHE.exists() and not STAGED_CACHE.is_symlink(),
            "Historical staging cache changed before installation.")
    bundle = Path(directory)
    require(bundle.is_absolute() and bundle.resolve() == bundle and bundle.is_dir(),
            "Dependency download path must be a real absolute directory.")
    bundle.relative_to(TEMP)
    with historical_directory():
        subprocess.run([sys.executable, str(HELPER), "install", str(bundle)], check=True)
        verification = verify_actual_historical_objects()
    require(STAGED_CACHE.is_dir() and not STAGED_CACHE.is_symlink(), "Restored cache must be a real directory.")
    STAGED_CACHE.rename(CURRENT_CACHE)
    require(sha(CURRENT_CACHE / "kernel-replay-ok.json") == verification["actual_saved_ledger_sha256"],
            "Actual saved ledger bytes changed during cache transfer.")
    record = {"schema": 1, "status": "immutable-historical21-dependencies-restored-no-current-acceptance",
              "identity": identity(), "current_source_commit": os.environ["GITHUB_SHA"],
              "compatibility_sha256": compatibility, "historical_verification": verification,
              "mutable_cache_restored": False, "actual_cache_moved_atomically": True,
              "wrapper_changed_ledger_bytes": False, "ledger_keys_synthesized_from_receipts": False,
              "accepted_current_compact_overlay_still_required": True,
              "canonical_current_verification_still_required": True}
    write_json(RESULT, record)
    print("Immutable historical dependencies restored; accepted current compact overlay must follow.")


if __name__ == "__main__":
    if sys.argv[1:] == ["plan"]:
        plan()
    elif len(sys.argv) == 3 and sys.argv[1] == "install":
        install(sys.argv[2])
    else:
        raise SystemExit("usage: dependency21_cache.py plan | install DIRECTORY")

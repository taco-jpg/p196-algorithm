"""Historical artifact bootstrap; current canonical acceptance remains mandatory."""
from __future__ import annotations
from contextlib import contextmanager
import os
import hashlib
import stat
from pathlib import Path
import runpy
import subprocess
import sys

ROOT = Path.cwd().resolve()
GATE = (ROOT / os.environ["GATE_ROOT"]).resolve()
API = runpy.run_path(str(GATE / "gate/gate.py"))
require, read_json, write_json, sha = (API[n] for n in ("require", "read_json", "write_json", "sha"))
cfg, _ = API["settings"]()
OLD = cfg["accepted21"]
TEMP = Path(os.environ["RUNNER_TEMP"]).resolve()
STAGE = TEMP / ("w20-historical-" + OLD["receipt_commit"])
PLAN = TEMP / "w20-historical-plan.json"
RESULT = TEMP / "w20-historical-intake.json"
MARKER = ROOT / "lean/.lake/w20-historical-bootstrap.json"
HELPER = GATE / "gate/w20_accepted_cache.py"

def identity():
    return {**{k: OLD[k] for k in ("receipt_commit", "source_commit", "run_id", "run_attempt",
                                  "artifact_id", "archive_sha256")},
            "helper_sha256": sha(HELPER)}

def output(**values):
    with Path(os.environ["GITHUB_OUTPUT"]).open("a") as stream:
        for key, value in values.items():
            require("\n" not in str(value), "Invalid workflow output.")
            print(key + "=" + str(value), file=stream)

def stage_sources():
    require(STAGE.parent == TEMP and STAGE != ROOT, "Unsafe historical worktree location.")
    if not STAGE.exists():
        subprocess.run(["git", "worktree", "add", "--detach", str(STAGE), OLD["receipt_commit"]],
                       cwd=ROOT, check=True)
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=STAGE, text=True).strip()
    require(head == OLD["receipt_commit"], "Historical checkout is not the exact accepted receipt.")
    require(not (STAGE / "lean/.lake").exists() and not (STAGE / "lean/.lake").is_symlink(),
            "Historical worktree already contains an unexpected cache.")
    for name, pin in OLD["files"].items():
        API["check_file"](STAGE / OLD["report"] / name, pin)
    manifest = read_json(STAGE / OLD["report"] / "source_manifest.json")
    binding = read_json(STAGE / OLD["report"] / "cache-binding.json")
    for path, pin in manifest["source_files"].items():
        API["check_file"](STAGE / path, pin)
    for name, project in binding["projects"].items():
        require(read_json(STAGE / "lean/registry.d" / (name + ".json")) == {name: project},
                "Historical selected registry differs: " + name)

@contextmanager
def historical_cache():
    stage_sources()
    current, historical = ROOT / "lean/.lake", STAGE / "lean/.lake"
    require(not current.is_symlink(), "Current cache root must not redirect.")
    current.parent.mkdir(parents=True, exist_ok=True)
    require(current.parent.stat().st_dev == historical.parent.stat().st_dev,
            "Historical cache transfer requires a same-filesystem rename.")
    if current.exists():
        require(current.is_dir(), "Current cache root is not a directory.")
        os.replace(current, historical)
    before = Path.cwd()
    try:
        os.chdir(STAGE)
        yield
    finally:
        os.chdir(before)
        if historical.exists() or historical.is_symlink():
            require(not current.exists() and not current.is_symlink(), "Concurrent cache writer detected.")
            require(historical.is_dir() and not historical.is_symlink(), "Historical cache root redirected.")
            os.replace(historical, current)

def verify_historical_objects():
    helper = runpy.run_path(str(HELPER))
    receipt, _, _, _, artifact = helper["evidence"]()
    ledger_path = Path("lean/.lake/kernel-replay-ok.json")
    require(ledger_path.is_file(), "Actual historical replay ledger is missing.")
    ledger = read_json(ledger_path)
    keys = receipt["phases"]["kernel_replay"]["accepted_module_keys"]
    require(len(keys) == 21, "Historical acceptance is not the original21-module cohort.")
    for module, key in keys.items():
        require(ledger.get(module) == key == helper["object_key"](module, receipt["toolchain"]),
                "Historical object/trace/actual-ledger mismatch: " + module)
        stem = Path("lean/.lake/build/lib/lean").joinpath(*module.split("."))
        require(sha(str(stem) + ".olean") == artifact["objects"][module]["olean_sha256"],
                "Historical object digest mismatch: " + module)
        trace = Path(str(stem) + ".trace")
        require((sha(trace) if trace.is_file() else None) == artifact["objects"][module]["trace_sha256"],
                "Historical trace digest mismatch: " + module)
    return {"historical_module_count": len(keys), "historical_ledger_sha256": sha(ledger_path),
            "historical_accepted_keys": keys, "current_source_acceptance_claimed": False,
            "adapter_writes_replay_ledger": False}

def save_bootstrap(verification, mode):
    record = {"schema": 1, "identity": identity(), "status": "historical-artifact-bootstrap-verified",
              "mode": mode, "verification": verification, "current_source_commit": os.environ["GITHUB_SHA"],
              "canonical_reverification_required": True}
    write_json(MARKER, record)
    write_json(RESULT, record)

def plan():
    # A marker prevents overlaying new partial objects with an old archive.
    # It never accepts any current object or adds any replay-ledger entry.
    if MARKER.is_file():
        marker = read_json(MARKER)
        require(marker.get("schema") == 1 and marker.get("identity") == identity()
                and marker.get("status") == "historical-artifact-bootstrap-verified",
                "Saved historical bootstrap marker differs; no silent overlay.")
        result = {"schema": 1, "identity": identity(),
                  "status": "saved-progress-retained-after-historical-bootstrap",
                  "prior_marker_sha256": sha(MARKER), "current_source_commit": os.environ["GITHUB_SHA"],
                  "current_source_acceptance_claimed": False, "canonical_reverification_required": True,
                  "adapter_writes_replay_ledger": False}
        write_json(RESULT, result)
        write_json(PLAN, {"identity": identity(), "required": False, "mode": "saved-progress-marker"})
        output(required="false", reason="saved-progress-marker-current-canonical-still-required")
        return
    helper_output = TEMP / "w20-historical-helper-output.txt"
    helper_output.write_text("")
    env = dict(os.environ, GITHUB_OUTPUT=str(helper_output))
    verification = None
    with historical_cache():
        subprocess.run([sys.executable, str(HELPER), "plan"], env=env, check=True)
        values = dict(line.split("=", 1) for line in helper_output.read_text().splitlines() if line)
        if values.get("required") == "false":
            require(values.get("reason") == "all-21-already-in-normal-cache",
                    "Exact historical artifact unavailable; no current Lean gate started: "
                    + values.get("reason", "unknown"))
            verification = verify_historical_objects()
        else:
            require(values.get("required") == "true"
                    and values.get("artifact_id") == str(OLD["artifact_id"])
                    and values.get("run_id") == str(OLD["run_id"]),
                    "Unchanged historical helper selected different evidence.")
    if verification is not None:
        save_bootstrap(verification, "actual-historical-objects-already-present")
        write_json(PLAN, {"identity": identity(), "required": False, "mode": "historical-objects"})
        output(required="false", reason="actual-historical-objects-verified")
    else:
        write_json(PLAN, {"identity": identity(), "required": True, "mode": "authenticated-archive"})
        output(required="true", artifact_id=OLD["artifact_id"], run_id=OLD["run_id"])


def prepare_git_object_overlay():
    """Change only owner-write metadata on confined regular Git object files."""
    cache = Path("lean/.lake").resolve()
    changed = []
    def fd_digest(fd):
        os.lseek(fd, 0, os.SEEK_SET)
        value = hashlib.sha256()
        for block in iter(lambda: os.read(fd, 1 << 20), b""):
            value.update(block)
        return value.hexdigest()
    for base, directories, _ in os.walk(cache, followlinks=False):
        directories[:] = [name for name in directories if not (Path(base) / name).is_symlink()]
        git_dir = Path(base)
        if git_dir.name != ".git":
            continue
        directories[:] = []
        objects = git_dir / "objects"
        if objects.is_symlink() or not objects.is_dir():
            continue
        objects.resolve(strict=True).relative_to(cache)
        for object_base, object_dirs, names in os.walk(objects, followlinks=False):
            object_dirs[:] = [name for name in object_dirs
                              if not (Path(object_base) / name).is_symlink()]
            for name in names:
                path = Path(object_base) / name
                info = path.lstat()
                if not stat.S_ISREG(info.st_mode) or info.st_mode & stat.S_IWUSR:
                    continue
                path.resolve(strict=True).relative_to(cache)
                fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
                try:
                    actual = os.fstat(fd)
                    require(stat.S_ISREG(actual.st_mode) and actual.st_uid == os.geteuid(),
                            "Git object is not an owned regular cache file: " + str(path))
                    require((actual.st_dev, actual.st_ino) == (info.st_dev, info.st_ino),
                            "Git object changed during permission preparation.")
                    before_hash = fd_digest(fd)
                    new_mode = stat.S_IMODE(actual.st_mode) | stat.S_IWUSR
                    os.fchmod(fd, new_mode)
                    after_hash = fd_digest(fd)
                    require(before_hash == after_hash, "Git object content changed during chmod.")
                    changed.append({"path": path.relative_to(cache).as_posix(),
                                    "old_mode": oct(stat.S_IMODE(actual.st_mode)),
                                    "new_mode": oct(new_mode), "bytes": actual.st_size,
                                    "sha256_before": before_hash, "sha256_after": after_hash})
                finally:
                    os.close(fd)
    write_json(TEMP / "w20-overlay-permissions.json",
               {"schema": 1, "status": "owned-git-object-modes-prepared",
                "changed_count": len(changed), "changed": changed,
                "file_contents_changed_by_preparation": False,
                "replay_ledger_modified_by_preparation": False})
    print("Prepared owner-write on " + str(len(changed)) + " Git object file(s); content hashes preserved.")

def install(directory):
    state = read_json(PLAN)
    require(state["identity"] == identity() and state["required"] is True,
            "No exact historical download was planned.")
    bundle = Path(directory).resolve()
    bundle.relative_to(TEMP)
    with historical_cache():
        prepare_git_object_overlay()
        subprocess.run([sys.executable, str(HELPER), "install", str(bundle)], check=True)
        verification = verify_historical_objects()
    save_bootstrap(verification, "authenticated-historical-archive")
    print("Historical21 authenticated in205219; split sources require the complete current canonical gate.")

if __name__ == "__main__":
    if sys.argv[1:] == ["plan"]:
        plan()
    elif len(sys.argv) == 3 and sys.argv[1] == "install":
        install(sys.argv[2])
    else:
        raise SystemExit("usage: historical_cache.py plan | install DIRECTORY")

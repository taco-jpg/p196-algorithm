#!/usr/bin/env python3
"""One-project serial elaboration profile; no verification gate is changed."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import tomllib

ORIGINAL_LAKEFILE_SHA256 = "e9ea9a8bac505b92328460ea6d2c7dd9faf7266aeeef5768f5afb087c0db1647"
PROFILE_NAME = "lakefile.archive-serial.toml"
OPTION = "-DElab.async=false"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def prepare_serial_profile(work, diagnostics, original_environment):
    work, diagnostics = Path(work).resolve(), Path(diagnostics).resolve()
    original = (work / "lean/lakefile.toml").read_bytes()
    if digest(original) != ORIGINAL_LAKEFILE_SHA256:
        raise ValueError("serial profile requires the exact original Lake configuration")
    baseline = tomllib.loads(original.decode())
    if "weakLeanArgs" in baseline:
        raise ValueError("original configuration unexpectedly has weak arguments")
    profile = b'weakLeanArgs = ["-DElab.async=false"]\n' + original
    decoded = tomllib.loads(profile.decode())
    if decoded.pop("weakLeanArgs") != [OPTION] or decoded != baseline:
        raise ValueError("profile changes more than the declared scheduling option")
    prep_bytes = (work / "archive-preparation.json").read_bytes()
    prep = json.loads(prep_bytes)
    real_lake = shutil.which("lake", path=original_environment.get("PATH", os.defpath))
    if not real_lake:
        raise ValueError("original Lake launcher is missing")
    profile_dir = diagnostics / "serial-profile"
    profile_dir.mkdir(parents=True, exist_ok=False)
    profile_path = work / "lean" / PROFILE_NAME
    with profile_path.open("xb") as f:
        f.write(profile)
    constants = {
        "project": str(work / "lean"), "profile_path": str(profile_path),
        "profile_sha256": digest(profile), "original_sha256": digest(original),
        "preparation_path": str(work / "archive-preparation.json"),
        "preparation_sha256": digest(prep_bytes), "input_fingerprint": prep["input_fingerprint"],
        "selected_packages": prep["selected_packages"],
        "real_lake": os.path.abspath(real_lake), "directory": str(profile_dir),
    }
    # Self-contained shim: the existing observer delegates to this exact file.
    shim = '#!/usr/bin/env python3\n' + "CONFIG = " + repr(constants) + "\n" + r'''
import hashlib, json, os, sys, time
from pathlib import Path
args = sys.argv[1:]
cwd = str(Path.cwd().resolve())
applied = cwd == CONFIG["project"] and bool(args) and args[0] == "build"
delegated = list(args)
if applied:
    checks = [(CONFIG["profile_path"], CONFIG["profile_sha256"]),
              (str(Path(CONFIG["project"]) / "lakefile.toml"), CONFIG["original_sha256"]),
              (CONFIG["preparation_path"], CONFIG["preparation_sha256"])]
    for path, expected in checks:
        if hashlib.sha256(Path(path).read_bytes()).hexdigest() != expected:
            raise RuntimeError("serial execution profile input changed: " + path)
    delegated = ["-f", Path(CONFIG["profile_path"]).name, *args]
calls = Path(CONFIG["directory"]) / "calls"
calls.mkdir(exist_ok=True)
record = {"schema":1, "requested_argv":["lake", *args],
          "delegated_argv":["lake", *delegated], "cwd":cwd, "profile_applied":applied,
          "profile_sha256":CONFIG["profile_sha256"], "input_fingerprint":CONFIG["input_fingerprint"],
          "real_executable":CONFIG["real_lake"], "pid":os.getpid()}
with (calls / (str(time.time_ns()) + "-" + str(os.getpid()) + ".json")).open("x") as output:
    json.dump(record, output, indent=2, sort_keys=True)
    output.write("\n")
environment = dict(os.environ)
own_bin = str(Path(CONFIG["directory"]) / "bin")
if environment.get("PATH", "").split(os.pathsep)[0] == own_bin:
    environment["PATH"] = environment["PATH"][len(own_bin) + 1:]
os.execve(CONFIG["real_lake"], ["lake", *delegated], environment)
'''
    bindir = profile_dir / "bin"
    bindir.mkdir()
    shim_path = bindir / "lake"
    shim_path.write_text(shim)
    shim_path.chmod(0o755)
    receipt = {
        "schema": 1, "status": "execution-profile-prepared; no compiler success claimed",
        "input_fingerprint": prep["input_fingerprint"], "selected_packages": prep["selected_packages"],
        "original_lakefile_sha256": digest(original), "profile_sha256": digest(profile),
        "profile_file": str(profile_path), "profile": {"weakLeanArgs": [OPTION]},
        "preparation_sha256": digest(prep_bytes), "wrapper_sha256": digest(shim.encode()),
        "helper_sha256": digest(Path(__file__).read_bytes()), "wrapper": str(shim_path),
        "original_lean_sources_edited": False, "canonical_configuration_edited": False,
        "profile_is_separate_from_original_input_fingerprint": True,
        "kernel_checking_disabled": False, "canonical_acceptance_unchanged": True,
        "scope": "Only lake build with cwd equal to the exact selected staged Lean project.",
        "cache_semantics": "Lake4.19 weakLeanArgs preserve existing object traces; canonical replay and axiom gates still apply.",
        "source_references": [
            "https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/AddDecl.lean",
            "https://github.com/leanprover/lean4/blob/v4.19.0/src/lake/Lake/Build/Module.lean",
            "https://github.com/leanprover/lean4/blob/v4.19.0/src/lake/Lake/Config/LeanConfig.lean"],
    }
    receipt_path = profile_dir / "profile.json"
    receipt_path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    receipt["receipt_sha256"] = digest(receipt_path.read_bytes())
    environment = dict(original_environment)
    environment["PATH"] = str(bindir) + os.pathsep + original_environment.get("PATH", os.defpath)
    return environment, receipt


#!/usr/bin/env python3
"""Capture complete Lake child streams without editing the pinned verifier.

This one-package recovery controller is operational instrumentation only. The
unchanged canonical archive runner remains the sole acceptance authority.
"""
from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import resource
import time
import re

PACKAGE = "K7C003"
CONTRACT_COMMIT = "f0226331937874c910faa84d6bf48c4f426e94a3"
FINGERPRINT = "5985c356565e26ad6e3b02c70bfeaed1e27127d3932de1d9ffe48e0678d99e32"
ARCHIVE_SHA256 = "2518bcfca41540e9280a62b4f01328d1831fb13582f13c2e8569d2cd658aaa50"
ORIGINAL_CACHE_KEY = "archive-v1-K7C003-" + FINGERPRINT + "-51531667591-1"
CACHE_KEY = "archive-v1-K7C003-" + FINGERPRINT + "-51546968715-1-diagnostic"
MEMORY_GIB = 16
BASELINE_MEMORY_GIB = 16
CACHE_SOURCE = {
    "repository": "taco-jpg/p196-algorithm",
    "ref": "refs/heads/maintenance/archive-parallel-20261223",
    "contract_commit": CONTRACT_COMMIT, "input_fingerprint": FINGERPRINT,
    "run_id": 51546968715, "job_id": 159309395679, "artifact_id": 17753337554,
    "receipt_sha256": "ae147cce72f90a6ff0f673aa4a1bce7629d6f6ff3abbb8aa98d99f6babacd8dd",
    "verification_report_sha256": "98ee6c16907e7f6be17f7725d4d139c4c31307c6413add651d87f3f2c29fc25e",
    "status": "failed build; exact original inputs; saved partial build progress",
}
RUNNER_SHA256 = "194a375611e84d2c74c396a2475b3efab50c917fb889288e530cb9501e7faaa3"
TOOL_SHA256 = {
    "verify.py": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
    "lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764",
}
PREFIX = "P196_LAKE_OBSERVER_"
REAL_LAKE = PREFIX + "REAL_LAKE"
DIRECTORY = PREFIX + "DIRECTORY"
ORIGINAL_PATH = PREFIX + "ORIGINAL_PATH"
PATH_PRESENT = PREFIX + "PATH_PRESENT"
CONTROL_KEYS = {REAL_LAKE, DIRECTORY, ORIGINAL_PATH, PATH_PRESENT}
REPOSITORY = "taco-jpg/p196-algorithm"
CACHE_REF = "refs/heads/maintenance/archive-parallel-20261223"


def default_profile():
    """Retain the reviewed one-package invocation when no profile is supplied."""
    return {
        "schema": 1, "package": PACKAGE, "contract_commit": CONTRACT_COMMIT,
        "archive_sha256": ARCHIVE_SHA256, "input_fingerprint": FINGERPRINT,
        "counts": {"archive_lean_members": 649, "active_dependency_modules": 16,
                   "archive_final_theorems": 2},
        "original_cache_key": ORIGINAL_CACHE_KEY,
        "original_attempt": {"run_id": 51531667591, "job_id": 159259478440,
                             "artifact_id": 17745739627},
        "selected_cache_key": CACHE_KEY, "selected_cache_source": dict(CACHE_SOURCE),
    }


def load_profile(path=None, expected_sha256=None):
    """Select inputs, never create a replacement proof or acceptance contract."""
    if path is None:
        if expected_sha256 is not None:
            raise ValueError("a profile digest requires a profile file")
        return default_profile()
    if not re.fullmatch(r"[0-9a-f]{64}", expected_sha256 or "") or digest(path) != expected_sha256:
        raise ValueError("package profile differs from its reviewed digest")
    profile = json.loads(Path(path).read_text())
    if not isinstance(profile, dict) or profile.get("schema") != 1:
        raise ValueError("unsupported package profile")
    package, fingerprint = profile.get("package", ""), profile.get("input_fingerprint", "")
    if not re.fullmatch(r"K[78]C\d{3}", package) or not re.fullmatch(r"[0-9a-f]{64}", fingerprint):
        raise ValueError("invalid package or fingerprint in profile")
    if profile.get("contract_commit") != CONTRACT_COMMIT or profile.get("archive_sha256") != ARCHIVE_SHA256:
        raise ValueError("profile differs from the original immutable contract")
    counts = profile.get("counts", {})
    if (set(counts) != {"archive_lean_members", "active_dependency_modules", "archive_final_theorems"}
            or any(type(v) is not int or v <= 0 for v in counts.values())):
        raise ValueError("profile lacks exact positive source and endpoint counts")
    original, source = profile.get("original_attempt", {}), profile.get("selected_cache_source", {})
    for row in (original, source):
        if any(type(row.get(k)) is not int or row[k] <= 0 for k in ("run_id", "job_id", "artifact_id")):
            raise ValueError("profile lacks exact original or selected attempt identities")
    expected = {"repository": REPOSITORY,
                "contract_commit": CONTRACT_COMMIT, "input_fingerprint": fingerprint}
    if any(source.get(k) != v for k, v in expected.items()):
        raise ValueError("selected cache provenance differs from the package contract")
    if source.get("ref") not in {CACHE_REF, "refs/heads/main"}:
        raise ValueError("selected cache is outside the original branch or visible default branch")
    for key in ("receipt_sha256", "verification_report_sha256"):
        if not re.fullmatch(r"[0-9a-f]{64}", source.get(key, "")):
            raise ValueError("selected cache provenance lacks exact receipt/report hashes")
    prefix = "archive-v1-" + package + "-" + fingerprint + "-"
    for key, row in (("original_cache_key", original), ("selected_cache_key", source)):
        pattern = re.escape(prefix + str(row["run_id"])) + r"-[1-9]\d*(?:-diagnostic)?"
        if not re.fullmatch(pattern, profile.get(key, "")):
            raise ValueError("cache key does not bind its package, fingerprint and producing run")
    return profile


def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def write_json(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    temporary.replace(path)


def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def observer_environment(directory, original=None):
    """Return an instrumented environment; the real child receives original."""
    original = dict(os.environ if original is None else original)
    if any(key.startswith(PREFIX) for key in original):
        raise ValueError("reserved observer environment is already present")
    real_lake = shutil.which("lake", path=original.get("PATH", os.defpath))
    if not real_lake:
        raise ValueError("real Lake launcher is missing")
    # Keep the launcher pathname, not its resolved Elan symlink target.
    real_lake = os.path.abspath(real_lake)
    directory = Path(directory).resolve()
    bindir = directory / "bin"
    bindir.mkdir(parents=True, exist_ok=False)
    launcher = bindir / "lake"
    shutil.copyfile(__file__, launcher)
    launcher.chmod(0o755)
    env = dict(original)
    env.update({
        REAL_LAKE: real_lake,
        DIRECTORY: str(directory),
        ORIGINAL_PATH: original.get("PATH", ""),
        PATH_PRESENT: "1" if "PATH" in original else "0",
        "PATH": str(bindir) + os.pathsep + original.get("PATH", os.defpath),
    })
    return env


def resource_snapshot(pid):
    """Sample Linux descendants; resident and virtual bytes are distinct."""
    pending, seen, processes = [pid], set(), []
    while pending:
        current = pending.pop()
        if current in seen:
            continue
        seen.add(current)
        proc = Path("/proc") / str(current)
        try:
            raw_cmdline = (proc / "cmdline").read_bytes()
            values = {"cmdline": [x.decode("utf-8", errors="backslashreplace") for x in raw_cmdline.split(b"\0") if x],
                      "cmdline_sha256": hashlib.sha256(raw_cmdline).hexdigest()}
            for line in (proc / "status").read_text().splitlines():
                key, _, value = line.partition(":")
                if key in {"Name", "VmSize", "VmRSS", "VmPeak", "VmHWM", "Threads"}:
                    values[key] = value.strip()
            if values:
                processes.append({"pid": current, **values})
            for childlist in (proc / "task").glob("*/children"):
                try:
                    pending.extend(int(n) for n in childlist.read_text().split())
                except (OSError, ValueError):
                    pass
        except OSError:
            pass
    return {"sampled_at_utc": utc(), "processes": processes,
            "note": "Sampled process values, not guaranteed instantaneous peaks."}


def memory_environment():
    result = {"rlimit_as_soft_hard_bytes": list(resource.getrlimit(resource.RLIMIT_AS)),
              "physical_memory_bytes": os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES")}
    for name in ("/proc/meminfo", "/sys/fs/cgroup/memory.max", "/sys/fs/cgroup/memory.current",
                 "/sys/fs/cgroup/memory.peak", "/sys/fs/cgroup/memory.events"):
        try:
            result[name] = Path(name).read_text().strip()
        except OSError:
            pass
    return result


def sample_resources(pid, path, stopped):
    # Full child streams remain independent of this optional Linux observation.
    try:
        with path.open("x") as output:
            while not stopped.is_set():
                print(json.dumps(resource_snapshot(pid), sort_keys=True), file=output, flush=True)
                stopped.wait(0.2)
    except Exception as error:
        write_json(path.with_suffix(".error.json"), {"error": repr(error)})


def observe_lake(argv):
    """Save full independent streams, then forward identical bytes and status."""
    env = dict(os.environ)
    if not CONTROL_KEYS.issubset(env) or set(k for k in env if k.startswith(PREFIX)) != CONTROL_KEYS:
        raise ValueError("missing or unexpected Lake observer controls")
    executable, directory = env[REAL_LAKE], Path(env[DIRECTORY])
    old_path, path_present = env[ORIGINAL_PATH], env[PATH_PRESENT]
    for key in CONTROL_KEYS:
        del env[key]
    if path_present == "1":
        env["PATH"] = old_path
    elif path_present == "0":
        env.pop("PATH", None)
    else:
        raise ValueError("invalid original PATH presence")
    if not Path(executable).is_absolute() or Path(executable).samefile(__file__):
        raise ValueError("real Lake launcher is invalid or recursive")
    calls = directory / "calls"
    calls.mkdir(parents=True, exist_ok=True)
    call = Path(tempfile.mkdtemp(prefix=str(time.time_ns()) + "-" + str(os.getpid()) + "-", dir=calls))
    metadata = {"schema": 1, "status": "started", "started_at_utc": utc(),
                "observer_pid": os.getpid(), "argv": ["lake", *argv],
                "executable": executable, "cwd": os.getcwd(),
                "environment": "Observer controls removed; original PATH restored. Values are not logged.",
                "memory_before": memory_environment()}
    write_json(call / "invocation.json", metadata)
    stdout, stderr = call / "stdout.bin", call / "stderr.bin"
    try:
        # Direct child files retain bytes even if an outer process-group timeout
        # interrupts the observer. No decoding, truncation, or pipe merging.
        with stdout.open("xb", buffering=0) as out, stderr.open("xb", buffering=0) as err:
            child = subprocess.Popen(["lake", *argv], executable=executable, env=env,
                                     stdout=out, stderr=err)
            metadata["child_pid"] = child.pid
            write_json(call / "invocation.json", metadata)
            stopped = threading.Event()
            sampler = threading.Thread(target=sample_resources,
                args=(child.pid, call / "resource-samples.jsonl", stopped), daemon=True)
            sampler.start()
            try:
                code = child.wait()
            finally:
                stopped.set()
                sampler.join(timeout=2)
        metadata.update(status="captured", return_code=code, finished_at_utc=utc(),
                        stdout_bytes=stdout.stat().st_size, stderr_bytes=stderr.stat().st_size,
                        stdout_sha256=digest(stdout), stderr_sha256=digest(stderr),
                        memory_after=memory_environment())
        write_json(call / "invocation.json", metadata)
        with stdout.open("rb") as stream:
            shutil.copyfileobj(stream, sys.stdout.buffer)
        sys.stdout.buffer.flush()
        with stderr.open("rb") as stream:
            shutil.copyfileobj(stream, sys.stderr.buffer)
        sys.stderr.buffer.flush()
        metadata["status"] = "forwarded"
        write_json(call / "invocation.json", metadata)
    except Exception as error:
        metadata.update(status="observer-failed", error=repr(error), finished_at_utc=utc())
        write_json(call / "invocation.json", metadata)
        raise
    if code < 0:
        # Preserve subprocess signal semantics, not a translated positive code.
        signum = -code
        if signum not in {signal.SIGKILL, signal.SIGSTOP}:
            signal.signal(signum, signal.SIG_DFL)
        os.kill(os.getpid(), signum)
        raise RuntimeError("termination signal did not terminate observer")
    return code


def validate_contract(root):
    commit = subprocess.run(["git", "-C", str(root), "rev-parse", "HEAD"],
                            check=True, capture_output=True, text=True).stdout.strip()
    if commit != CONTRACT_COMMIT:
        raise ValueError("contract checkout is not the pinned original commit")
    for name, expected in {**TOOL_SHA256, "verify_archive.py": RUNNER_SHA256}.items():
        if digest(root / "tools" / name) != expected:
            raise ValueError("pinned canonical tool differs: " + name)
    if digest(root / "calculation/math_v7.zip") != ARCHIVE_SHA256:
        raise ValueError("immutable archive differs")


def validate_manifest(work, profile=None):
    profile = default_profile() if profile is None else profile
    manifest = json.loads((work / "archive-preparation.json").read_text())
    expected = {
        "input_fingerprint": profile["input_fingerprint"], "archive_sha256": ARCHIVE_SHA256,
        "selected_packages": [profile["package"]], **profile["counts"],
        "archive_runner_sha256": RUNNER_SHA256, "verification_tools_sha256": TOOL_SHA256,
        "toolchain": "leanprover/lean4:v4.19.0",
    }
    for name, value in expected.items():
        if manifest.get(name) != value:
            raise ValueError("original preparation contract differs: " + name)
    # Canonical --resume additionally checks every module/configuration byte.
    return manifest


def cache_diagnostics(work, diagnostics, profile=None):
    profile = default_profile() if profile is None else profile
    found = []
    lake = work / "lean/.lake"
    for path in sorted(lake.rglob("*" + profile["package"] + "Branch*")):
        if not path.is_file() or path.is_symlink():
            continue
        rel = path.relative_to(lake)
        entry = {"path": rel.as_posix(), "bytes": path.stat().st_size, "sha256": digest(path)}
        if path.suffix in {".trace", ".log", ".json"}:
            target = diagnostics / "original-cache" / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, target)
            entry["copied"] = target.relative_to(diagnostics).as_posix()
        found.append(entry)
    write_json(diagnostics / "original-cache-inspection.json", {
        "schema": 1, "cache_key": profile["selected_cache_key"],
        "input_fingerprint": profile["input_fingerprint"],
        "cache_source": profile["selected_cache_source"], "files": found,
        "note": "Cache evidence only; no compiler success inferred."})


def observe_cache(diagnostics, profile=None):
    """Read cache metadata with the workflow token; never print token values."""
    profile = default_profile() if profile is None else profile
    cache_key = profile["selected_cache_key"]
    cache_ref = profile["selected_cache_source"]["ref"]
    if os.environ.get("GITHUB_REPOSITORY") != REPOSITORY or os.environ.get("GITHUB_REF") != CACHE_REF:
        raise ValueError("cache metadata requires the original repository and branch")
    if not os.environ.get("GH_TOKEN"):
        raise ValueError("workflow cache metadata token is missing")
    command = ["gh", "api", "--method", "GET", "--paginate", "--slurp",
               "repos/" + REPOSITORY + "/actions/caches", "-f", "key=" + cache_key,
               "-f", "ref=" + cache_ref, "-f", "per_page=100"]
    result = subprocess.run(command, capture_output=True, text=True)
    observation = {"schema": 1, "status": "query-failed", "observed_at_utc": utc(),
                   "repository": REPOSITORY, "ref": cache_ref, "key": cache_key,
                   "github_run_id": os.environ.get("GITHUB_RUN_ID"),
                   "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
                   "input_fingerprint": profile["input_fingerprint"], "query_exit_code": result.returncode,
                   "cache_source": profile["selected_cache_source"]}
    path = diagnostics / "cache-availability.json"
    write_json(path, observation)
    if result.returncode != 0:
        # No stderr or environment dump: a failed authenticated request is not absence.
        write_json(path, observation)
        raise ValueError("cache metadata request failed; cold verification is not permitted")
    pages = json.loads(result.stdout)
    if not isinstance(pages, list) or not pages or any(
            not isinstance(page, dict) or not isinstance(page.get("actions_caches"), list)
            or type(page.get("total_count")) is not int or page["total_count"] < 0
            for page in pages):
        raise ValueError("cache metadata response is malformed")
    entries = [entry for page in pages for entry in page["actions_caches"]]
    if any(not isinstance(entry, dict) for entry in entries):
        raise ValueError("cache metadata entry is malformed")
    if len(entries) < max(page["total_count"] for page in pages):
        raise ValueError("cache metadata pagination is incomplete")
    matching = [entry for entry in entries if entry.get("key") == cache_key and entry.get("ref") == cache_ref]
    fields = ("id", "ref", "key", "version", "created_at", "last_accessed_at", "size_in_bytes")
    observation.update(status="queried", exact_matches=[{key: entry.get(key) for key in fields}
                        for entry in matching], returned_entry_count=len(entries), pages=len(pages))
    write_json(path, observation)
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a") as output:
            print("cache-available=" + ("true" if matching else "false"), file=output)
    print(json.dumps({"cache_metadata": "present" if matching else "absent",
                      "exact_matching_entries": len(matching), "key": cache_key}))
    return observation


def select_cache_mode(observation, cache_hit, matched_key, allow_cold, profile=None):
    profile = default_profile() if profile is None else profile
    cache_key = profile["selected_cache_key"]
    expected = {"status": "queried", "query_exit_code": 0, "repository": REPOSITORY,
                "ref": profile["selected_cache_source"]["ref"],
                "key": cache_key, "input_fingerprint": profile["input_fingerprint"],
                "cache_source": profile["selected_cache_source"],
                "github_run_id": os.environ.get("GITHUB_RUN_ID"),
                "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT")}
    if not expected["github_run_id"] or any(observation.get(k) != v for k, v in expected.items()):
        raise ValueError("cache observation is missing, stale, failed or for different inputs")
    matching = observation.get("exact_matches")
    if not isinstance(matching, list):
        raise ValueError("cache observation lacks exact match evidence")
    if matching:
        if cache_hit != "true" or matched_key != cache_key:
            raise ValueError("listed selected cache was not restored exactly; cold fallback is not permitted")
        return "restored-matching-input-cache"
    if not allow_cold or cache_hit == "true" or matched_key:
        raise ValueError("cold diagnostic requires confirmed cache absence and explicit authorization")
    return "cold-after-confirmed-cache-absence"


def restore_progress(root, work, diagnostics, profile, bundle, manifest_sha256):
    """Reuse the existing safe transport; the canonical runner still verifies."""
    from archive_progress import restore
    result = restore(argparse.Namespace(
        contract_root=root, archive=root / "calculation/math_v7.zip", work=work,
        package=profile["package"], fingerprint=profile["input_fingerprint"],
        bundle=bundle, expected_manifest_sha256=manifest_sha256))
    write_json(diagnostics / "progress-restoration.json", result)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--contract-root", type=Path, required=True)
    parser.add_argument("--work-dir", type=Path, required=True)
    parser.add_argument("--diagnostics-dir", type=Path, required=True)
    parser.add_argument("--phase", choices=("prepare", "observe-cache", "resume"), required=True)
    parser.add_argument("--cache-hit")
    parser.add_argument("--cache-matched-key")
    parser.add_argument("--allow-cold-start", action="store_true")
    parser.add_argument("--serial-elaboration", action="store_true")
    parser.add_argument("--track-attempt-processes", action="store_true",
                        help="Record and supervise this attempt for safe cancellation preservation.")
    parser.add_argument("--package-profile", type=Path,
                        help="Reviewed package/cache selection; omit for the original K7C003 diagnostic.")
    parser.add_argument("--profile-sha256", help="Exact reviewed package-profile SHA-256.")
    parser.add_argument("--progress-bundle", type=Path,
                        help="Previously retained source-bound progress; restored before the canonical runner.")
    parser.add_argument("--progress-manifest-sha256", help="Trusted exact progress-manifest SHA-256.")
    args = parser.parse_args()
    profile = load_profile(args.package_profile, args.profile_sha256)
    package, fingerprint = profile["package"], profile["input_fingerprint"]
    cache_key, cache_source = profile["selected_cache_key"], profile["selected_cache_source"]
    if bool(args.progress_bundle) != bool(args.progress_manifest_sha256):
        parser.error("source-bound progress requires both its bundle and trusted manifest digest")
    if args.progress_bundle and (args.phase != "resume" or args.cache_hit == "true" or args.cache_matched_key):
        parser.error("restore a progress artifact only during resume, without mixing an Actions cache")
    root, work, diagnostics = (p.resolve() for p in
                               (args.contract_root, args.work_dir, args.diagnostics_dir))
    if work == root or work.is_relative_to(root) or diagnostics == work or diagnostics.is_relative_to(work):
        parser.error("staged inputs and diagnostic output require separate external directories")
    validate_contract(root)
    runner = [sys.executable, str(root / "tools/verify_archive.py"),
              "--package", package, "--work-dir", str(work)]
    if args.phase == "prepare":
        subprocess.run([*runner, "--prepare-only"], cwd=root, check=True)
        manifest = validate_manifest(work, profile)
        diagnostics.mkdir(parents=True, exist_ok=True)
        write_json(diagnostics / "package-profile.json", profile)
        disk = shutil.disk_usage(work)
        resources = {"package": package, "input_fingerprint": fingerprint,
                     "runner_memory_bytes": os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES"),
                     "runner_disk_total_bytes": disk.total, "runner_disk_free_bytes": disk.free,
                     "note": "Observed resources; address-space limits do not reserve physical RAM."}
        for name in ("/sys/fs/cgroup/memory.max", "/sys/fs/cgroup/memory.high",
                     "/sys/fs/cgroup/memory/memory.limit_in_bytes"):
            try:
                resources[name] = Path(name).read_text().strip()
            except OSError:
                pass
        write_json(work / "runner-resources.json", resources)
        write_json(diagnostics / "recovery-contract.json", {
            "schema": 1, "package": package, "contract_commit": CONTRACT_COMMIT,
            "input_fingerprint": fingerprint, "original_cache_key": profile["original_cache_key"],
            "selected_cache_key": cache_key, "selected_cache_source": cache_source,
            "package_profile_sha256": digest(diagnostics / "package-profile.json"),
            "reviewed_profile_sha256": args.profile_sha256,
            "requested_address_space_limit_gib_per_process": MEMORY_GIB,
            "baseline_address_space_limit_gib_per_process": BASELINE_MEMORY_GIB,
            "resource_choice_is_outside_proof_input_fingerprint": True,
            "original_run_id": profile["original_attempt"]["run_id"],
            "original_job_id": profile["original_attempt"]["job_id"],
            "original_artifact_id": profile["original_attempt"]["artifact_id"],
            "controller_sha256": digest(__file__),
            "instrumentation_only": not args.serial_elaboration,
            "serial_elaboration_requested": args.serial_elaboration, "prepared_at_utc": utc(),
            "counts": {key: manifest[key] for key in
                       ("archive_lean_members", "active_dependency_modules", "archive_final_theorems")}})
        if os.environ.get("GITHUB_OUTPUT"):
            with open(os.environ["GITHUB_OUTPUT"], "a") as output:
                print("work-dir=" + str(work), file=output)
                print("diagnostics-dir=" + str(diagnostics), file=output)
                print("package=" + package, file=output)
                print("input-fingerprint=" + fingerprint, file=output)
                print("cache-key=" + cache_key, file=output)
                print("cache-prefix=archive-v1-" + package + "-" + fingerprint + "-", file=output)
        return 0
    validate_manifest(work, profile)
    recorded_profile = diagnostics / "package-profile.json"
    if args.package_profile or recorded_profile.exists():
        if not recorded_profile.is_file() or json.loads(recorded_profile.read_text()) != profile:
            raise ValueError("package profile differs from the prepared attempt")
    if args.phase == "observe-cache":
        observe_cache(diagnostics, profile)
        return 0
    observation_path = diagnostics / "cache-availability.json"
    progress_restoration = None
    if args.progress_bundle:
        progress_restoration = restore_progress(root, work, diagnostics, profile,
                                                args.progress_bundle, args.progress_manifest_sha256)
        cache_mode = "restored-source-bound-progress-artifact"
    else:
        observation = json.loads(observation_path.read_text())
        cache_mode = select_cache_mode(observation, args.cache_hit, args.cache_matched_key,
                                       args.allow_cold_start, profile)
    if cache_mode in ("restored-matching-input-cache", "restored-source-bound-progress-artifact"):
        if not (work / "lean/.lake").is_dir():
            parser.error("restored Lake directory is missing")
        if cache_mode == "restored-matching-input-cache":
            cache_diagnostics(work, diagnostics, profile)
    elif (work / "lean/.lake").exists():
        parser.error("a cold diagnostic must start without an unexplained Lake cache")
    original = dict(os.environ)
    original.update(LEAN_NUM_THREADS="1", KERNEL_REPLAY_JOBS="1",
                    KERNEL_REPLAY_BATCH_SIZE="1", KERNEL_REPLAY_BUDGET_MIN="270")
    execution_profile = None
    if args.serial_elaboration:
        from archive_serial_profile import prepare_serial_profile
        original, execution_profile = prepare_serial_profile(work, diagnostics, original)
    env = observer_environment(diagnostics, original)
    command = [*runner, "--resume", "--memory-gib", str(MEMORY_GIB), "--threads", "1",
               "--timeout-seconds", "19200", "--report-json", str(work / "verification.json"),
               "--receipt-json", str(work / "receipt.json")]
    outcome = {"schema": 1, "status": "running", "started_at_utc": utc(),
               "input_fingerprint": fingerprint, "cache_key": cache_key,
               "cache_mode": cache_mode, "cache_source": cache_source,
               "progress_restoration": progress_restoration,
               "reviewed_profile_sha256": args.profile_sha256,
               "requested_address_space_limit_gib_per_process": MEMORY_GIB,
               "baseline_address_space_limit_gib_per_process": BASELINE_MEMORY_GIB,
               "resource_choice_is_outside_proof_input_fingerprint": True,
               "cache_observation_sha256": digest(observation_path) if not args.progress_bundle else None,
               "command": command, "canonical_acceptance_unchanged": True,
               "execution_profile": execution_profile}
    write_json(diagnostics / "recovery-outcome.json", outcome)
    if args.track_attempt_processes:
        from archive_attempt_processes import supervise
        completed = supervise(command, root, env, work, diagnostics, package, fingerprint)
    else:
        completed = subprocess.run(command, cwd=root, env=env)
    outcome.update(status="canonical-run-completed", return_code=completed.returncode,
                   finished_at_utc=utc())
    write_json(diagnostics / "recovery-outcome.json", outcome)
    return completed.returncode


if __name__ == "__main__":
    try:
        code = observe_lake(sys.argv[1:]) if Path(sys.argv[0]).name == "lake" else main()
    except Exception as error:
        print("Lake diagnostic instrumentation failed: " + str(error), file=sys.stderr)
        code = 125
    sys.exit(code)


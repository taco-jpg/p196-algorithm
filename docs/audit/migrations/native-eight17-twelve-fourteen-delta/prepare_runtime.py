#!/usr/bin/env python3
"""Prepare bounded official CI tools. This does not accept any P196 proof."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import shlex
import shutil
import stat
import subprocess
import sys
import tempfile

from run_phase import atomic_json, now, shell_exit


TOOLCHAIN = "leanprover/lean4:v4.19.0"
LEAN_COMMIT = "6caaee842e9495688c1567e78c0e68dbb96942aa"
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
CHECKER_URL = "https://github.com/leanprover/lean4checker"
WALL_SECONDS = 1200
WRAPPER_MARKER = "P196 job-local wall-bound wrapper v1"
ALTERNATE_LEAN_SELECTORS = ("LAKE_OVERRIDE_LEAN", "LEAN_SYSROOT", "LEAN")


class PreparationFailure(RuntimeError):
    def __init__(self, message, returncode=1):
        super().__init__(message)
        self.returncode = returncode


def digest(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def identity(path):
    path = Path(path)
    if path.is_symlink() or not path.is_file():
        raise PreparationFailure("A retained tool must be a regular, non-symlink file")
    return {"path": str(path), "sha256": digest(path), "bytes": path.stat().st_size,
            "mode": oct(stat.S_IMODE(path.stat().st_mode))}


def wrapper_bytes(native):
    if any(c in str(native) for c in "\r\n\0"):
        raise PreparationFailure("A tool path cannot contain control delimiters")
    return ("#!/usr/bin/env bash\n# " + WRAPPER_MARKER + "\n"
            "set -euo pipefail\n"
            "ulimit -v 8388608\n"
            "ulimit -s 65536\n"
            "ulimit -t 1200\n"
            "exec /usr/bin/timeout --signal=KILL 1200s " + shlex.quote(str(native)) + ' "$@"\n').encode()


def write_executable(path, body):
    path = Path(path)
    fd, temporary = tempfile.mkstemp(prefix=".p196-runtime-", dir=path.parent)
    try:
        with os.fdopen(fd, "wb") as stream:
            stream.write(body)
            stream.flush()
            os.fsync(stream.fileno())
        os.chmod(temporary, 0o755)
        os.replace(temporary, path)
    finally:
        try:
            os.unlink(temporary)
        except FileNotFoundError:
            pass


def install_lean_wrapper(executable):
    """Never modify the retained native bytes; repeat only our exact installation."""
    executable = Path(executable)
    native = executable.with_name("lean.p196-native-v419")
    sidecar = executable.with_name("p196-runtime-wrapper.json")
    expected_wrapper = wrapper_bytes(native)
    if sidecar.exists() or native.exists():
        if sidecar.is_symlink() or not sidecar.is_file():
            raise PreparationFailure("Native backup lacks its exact ownership receipt")
        metadata = json.loads(sidecar.read_text())
        if (metadata.get("schema_version") != 1 or metadata.get("toolchain") != TOOLCHAIN
                or metadata.get("purpose") != WRAPPER_MARKER
                or identity(native) != metadata.get("native")
                or executable.is_symlink() or executable.read_bytes() != expected_wrapper
                or identity(executable) != metadata.get("wrapper")):
            raise PreparationFailure("Existing runtime wrapper or native identity differs")
        return metadata
    original = identity(executable)
    if not executable.read_bytes().startswith(b"\x7fELF"):
        raise PreparationFailure("Expected the selected official Linux native executable")
    with native.open("xb") as stream, executable.open("rb") as source:
        shutil.copyfileobj(source, stream)
        stream.flush()
        os.fsync(stream.fileno())
    os.chmod(native, stat.S_IMODE(executable.stat().st_mode))
    if digest(native) != original["sha256"] or digest(executable) != original["sha256"]:
        raise PreparationFailure("Native executable changed during wrapper installation")
    write_executable(executable, expected_wrapper)
    metadata = {"schema_version": 1, "purpose": WRAPPER_MARKER, "toolchain": TOOLCHAIN,
                "original": original, "native": identity(native),
                "wrapper": identity(executable), "wall_seconds": WALL_SECONDS,
                "cpu_seconds": 1200, "virtual_memory_kib": 8388608, "stack_kib": 65536}
    atomic_json(sidecar, metadata, initial=True)
    return metadata


def bind_replay_cache(repo, evidence_dir, runtime):
    """Retain a replay ledger only for the exact prepared native tools and verifier."""
    cache = Path(repo) / "lean/.lake"
    if cache.is_symlink():
        raise PreparationFailure("Replay cache cannot be a symlink")
    cache.mkdir(parents=True, exist_ok=True)
    ledger = cache / "kernel-replay-ok.json"
    binding = cache / "p196-runtime-binding.json"
    for path in [ledger, binding]:
        if path.is_symlink() or (path.exists() and not path.is_file()):
            raise PreparationFailure("Replay cache inputs must be regular files")
    expected = {
        "schema_version": 1,
        "toolchain": TOOLCHAIN,
        "lean_commit": LEAN_COMMIT,
        "lean_native_sha256": runtime["lean"]["native"]["sha256"],
        "checker_commit": CHECKER_COMMIT,
        "checker_native_sha256": runtime["checker_native"]["sha256"],
        "verifier_sha256": digest(Path(repo) / "tools/verify.py"),
        "replay_key_contract": "sha256(toolchain + olean + optional Lake trace)",
    }
    previous = None
    binding_error = None
    if binding.exists():
        original = binding.read_bytes()
        retained = Path(evidence_dir) / "previous-runtime-binding.json"
        with retained.open("xb") as stream:
            stream.write(original)
        try:
            previous = json.loads(original)
        except (ValueError, UnicodeError) as error:
            binding_error = type(error).__name__
    result = {"expected": expected, "binding_path": str(binding),
              "previous_binding_matches": previous == expected,
              "previous_binding_parse_error": binding_error,
              "canonical_ledger_entries_rewritten": False}
    if ledger.exists():
        result["ledger_before"] = identity(ledger)
        if previous == expected:
            result["action"] = "retained-exact-tool-bound-ledger"
        else:
            retained = Path(evidence_dir) / "unbound-kernel-replay-ok.json"
            with retained.open("xb") as destination, ledger.open("rb") as source:
                shutil.copyfileobj(source, destination)
                destination.flush()
                os.fsync(destination.fileno())
            if digest(retained) != result["ledger_before"]["sha256"] or identity(ledger) != result["ledger_before"]:
                raise PreparationFailure("Replay ledger changed during evidence preservation")
            ledger.unlink()
            result["retained_ledger"] = identity(retained)
            result["action"] = "quarantined-unbound-ledger"
    else:
        result["action"] = "fresh-ledger-required"
    atomic_json(binding, expected)
    result["binding"] = identity(binding)
    return result


def prepare(repo: Path, evidence_dir: Path, github_env=None, *, runner=None, environ=None):
    environ = dict(os.environ if environ is None else environ)
    cleared_selectors = [name for name in ALTERNATE_LEAN_SELECTORS if name in environ]
    for name in ALTERNATE_LEAN_SELECTORS:
        environ.pop(name, None)
    repo, evidence_dir = repo.resolve(), evidence_dir.resolve()
    evidence_dir.mkdir(parents=True, exist_ok=True)
    receipt_path = evidence_dir / "runtime-preparation.json"
    receipt = {"schema_version": 1, "status": "preparing", "started_at": now(),
               "toolchain": TOOLCHAIN, "lean_commit": LEAN_COMMIT, "checker_commit": CHECKER_COMMIT,
               "native_verification": "not-run", "main_updated": False,
               "alternate_lean_selectors": {"cleared_setup_names": cleared_selectors,
                                            "required_absent_at_gate": list(ALTERNATE_LEAN_SELECTORS)},
               "purpose": "Official tool preparation and Init.Prelude smoke test only; no P196 proof acceptance",
               "commands": []}
    atomic_json(receipt_path, receipt, initial=True)

    def save():
        atomic_json(receipt_path, receipt)

    def command(argv, cwd, timeout):
        index = len(receipt["commands"]) + 1
        log = evidence_dir / ("runtime-command-%03d.log" % index)
        entry = {"argv": [str(x) for x in argv], "cwd": str(cwd), "timeout_seconds": timeout,
                 "status": "running", "started_at": now(), "log": log.name}
        receipt["commands"].append(entry)
        save()
        try:
            if runner is None:
                with log.open("xb") as stream:
                    try:
                        result = subprocess.run(entry["argv"], cwd=cwd, env=environ,
                                                stdout=stream, stderr=subprocess.STDOUT,
                                                timeout=timeout, check=False)
                    except subprocess.TimeoutExpired:
                        entry.update(status="timed-out", returncode=None, runner_exit_code=124)
                        raise PreparationFailure("Runtime setup command timed out", 124)
                output = log.read_bytes()
                sys.stdout.buffer.write(output)
                sys.stdout.buffer.flush()
                if result.returncode:
                    entry.update(status="failed", returncode=result.returncode)
                    raise PreparationFailure("Runtime setup command failed", shell_exit(result.returncode))
            else:
                output = runner(entry["argv"], cwd=Path(cwd), timeout=timeout, env=environ)
                if not isinstance(output, bytes):
                    raise TypeError("Synthetic command runner must return bytes")
                log.write_bytes(output)
            entry.update(status="passed", returncode=0)
            return output
        except Exception as error:
            if entry["status"] == "running":
                entry.update(status="failed", error_type=type(error).__name__)
            raise
        finally:
            entry["finished_at"] = now()
            if log.is_file():
                entry["log_sha256"] = digest(log)
                entry["log_bytes"] = log.stat().st_size
            save()

    try:
        if environ.get("GITHUB_ACTIONS") != "true" or not environ.get("RUNNER_TEMP"):
            raise PreparationFailure("Runtime wrapping is restricted to an explicit GitHub Actions job")
        runner_temp = Path(environ["RUNNER_TEMP"]).resolve()
        if not evidence_dir.is_relative_to(runner_temp) or evidence_dir.is_relative_to(repo):
            raise PreparationFailure("Runtime evidence and temporary tools must be outside the repository in RUNNER_TEMP")
        toolchain_file = repo / "lean/lean-toolchain"
        if toolchain_file.read_text().strip() != TOOLCHAIN:
            raise PreparationFailure("Repository toolchain is not the required Lean 4.19.0 pin")
        receipt["toolchain_file"] = identity(toolchain_file)
        if not os.access("/usr/bin/timeout", os.X_OK):
            raise PreparationFailure("GNU timeout is required")
        command(["elan", "toolchain", "install", TOOLCHAIN], repo / "lean", 600)
        environ["ELAN_TOOLCHAIN"] = TOOLCHAIN
        selected = command(["elan", "which", "lean"], repo / "lean", 60).decode().strip()
        executable = Path(selected)
        if not executable.is_absolute() or executable.is_symlink():
            raise PreparationFailure("Elan must select an absolute regular native executable")
        executable = executable.resolve()
        elan_home = Path(environ.get("ELAN_HOME", str(Path.home() / ".elan"))).resolve()
        if not executable.is_relative_to(elan_home / "toolchains") or executable.name != "lean":
            raise PreparationFailure("Selected compiler is outside the job-local Elan toolchains")
        version = command([str(executable), "--version"], repo / "lean", 60)
        githash = command([str(executable), "--githash"], repo / "lean", 60)
        if b"version 4.19.0," not in version or githash.decode("ascii").strip() != LEAN_COMMIT:
            raise PreparationFailure("Selected native Lean version or Git identity differs")
        receipt["lean"] = install_lean_wrapper(executable)
        receipt["lean"]["version"] = version.decode().strip()
        receipt["lean"]["githash"] = githash.decode().strip()
        save()
        if (command([str(executable), "--version"], repo / "lean", 60) != version
                or command([str(executable), "--githash"], repo / "lean", 60) != githash):
            raise PreparationFailure("Wrapped compiler does not preserve official version and Git identity")
        tools_directory = Path(tempfile.mkdtemp(prefix="p196-official-runtime-", dir=runner_temp))
        checker = tools_directory / "lean4checker"
        command(["git", "clone", "--depth", "1", "--branch", "v4.19.0", CHECKER_URL, str(checker)], tools_directory, 180)
        observed = command(["git", "rev-parse", "HEAD"], checker, 60).decode().strip()
        if observed != CHECKER_COMMIT:
            raise PreparationFailure("Official checker tag does not resolve to the required exact commit")
        if (checker / "lean-toolchain").read_text().strip() != TOOLCHAIN:
            raise PreparationFailure("Checker toolchain does not match the repository toolchain")
        if command(["git", "status", "--porcelain=v1", "--untracked-files=all"], checker, 60).strip():
            raise PreparationFailure("Official checker source is not clean before its build")
        environ["LEAN_NUM_THREADS"] = "1"
        environ["ELAN_TOOLCHAIN"] = TOOLCHAIN
        command(["lake", "build", "Lean4Checker"], checker, 1800)
        command(["lake", "build", "lean4checker"], checker, 1800)
        if command(["git", "status", "--porcelain=v1", "--untracked-files=all"], checker, 60).strip():
            raise PreparationFailure("Official checker source became dirty during its build")
        if command(["git", "rev-parse", "HEAD"], checker, 60).decode().strip() != CHECKER_COMMIT:
            raise PreparationFailure("Official checker commit changed during its build")
        checker_executable = checker / ".lake/build/bin/lean4checker"
        if not os.access(checker_executable, os.X_OK):
            raise PreparationFailure("Official native checker executable was not produced")
        receipt["checker_native"] = identity(checker_executable)
        checker_wrapper = tools_directory / "lean4checker-bounded"
        write_executable(checker_wrapper, wrapper_bytes(checker_executable))
        receipt["checker_wrapper"] = identity(checker_wrapper)
        receipt["checker_source"] = {"path": str(checker), "commit": observed, "clean_before_and_after_build": True}
        save()
        command(["lake", "env", str(checker_wrapper), "Init.Prelude"], repo / "lean", 1230)
        if (identity(Path(receipt["lean"]["native"]["path"])) != receipt["lean"]["native"]
                or identity(executable) != receipt["lean"]["wrapper"]
                or identity(checker_executable) != receipt["checker_native"]
                or identity(checker_wrapper) != receipt["checker_wrapper"]):
            raise PreparationFailure("Prepared native or wrapper bytes changed")
        receipt["replay_cache"] = bind_replay_cache(repo, evidence_dir, receipt)
        save()
        exports = {"LEAN4CHECKER": str(checker_wrapper), "LEAN_NUM_THREADS": "1", "ELAN_TOOLCHAIN": TOOLCHAIN,
                   "KERNEL_REPLAY_JOBS": "1", "KERNEL_REPLAY_BATCH_SIZE": "1", "KERNEL_REPLAY_CHUNK_SIZE": "1"}
        if any(any(c in v for c in "\r\n\0") for v in exports.values()):
            raise PreparationFailure("Invalid job environment value")
        if github_env is not None:
            with Path(github_env).open("a", encoding="utf-8") as stream:
                for key, value in exports.items():
                    stream.write(key + "=" + value + "\n")
                stream.flush()
                os.fsync(stream.fileno())
            receipt["github_env_exported"] = True
        else:
            receipt["github_env_exported"] = False
        receipt.update(status="tools-prepared", finished_at=now(), exports=exports,
                       checker_smoke_test="Init.Prelude only", wall_seconds=WALL_SECONDS,
                       cpu_seconds=1200, virtual_memory_kib=8388608, stack_kib=65536)
        save()
        return receipt
    except BaseException as error:
        receipt.update(status="interrupted" if isinstance(error, KeyboardInterrupt) else "failed",
                       finished_at=now(), error_type=type(error).__name__,
                       error=str(error), github_env_exported=receipt.get("github_env_exported", False))
        save()
        raise


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--evidence-dir", type=Path, required=True)
    parser.add_argument("--github-env", type=Path, help="Explicit GitHub environment file to append the prepared tool paths")
    args = parser.parse_args()
    try:
        prepare(args.repo, args.evidence_dir, args.github_env)
        return 0
    except PreparationFailure as error:
        print(str(error), file=sys.stderr)
        return error.returncode


if __name__ == "__main__":
    raise SystemExit(main())

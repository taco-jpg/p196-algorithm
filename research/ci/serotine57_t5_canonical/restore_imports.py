#!/usr/bin/env python3
"""Restore 38 unchanged import sources; establish fresh object acceptance by official replay.
Requires the external 1200s/8GiB/one-CPU bound. Does not verify new FullGauge modules.
Shared input-binding utilities are copied unchanged from the sealed reviewed runner.
"""
from __future__ import annotations

import argparse

from datetime import datetime, timezone

import hashlib

import json

import os

from pathlib import Path, PurePosixPath

import re

import resource

import signal

import stat

import subprocess

import sys

import time

SCHEMA = "p196-t5-full-gauge-isolated-verification-v1"

EXPORT_SCHEMA = "p196-t5-gauge-accepted-cache-export-v1"

MODULES = tuple("P196.X07FiveReturnFullGauge." + x for x in
                ("Source", "Width", "Residue", "Main"))

NAMESPACE = "X07FiveReturnFullGauge"

TOOLCHAIN = "leanprover/lean4:v4.19.0"

LEAN_COMMIT = "6caaee842e9495688c1567e78c0e68dbb96942aa"

LEAN_VERSION = "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)"

LEAN_ARCHIVE_SHA256 = "6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"

LEAN_BINARY_SHA256 = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"

CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"

ACCEPTED_COMMIT = "92af573a93dc23479019fd189ca711318fb086a1"

ACCEPTED_RUN = 51571338698

ACCEPTED_JOB = 159390537147

ACCEPTED_COUNT = 38

RECEIPT_SHA256 = "8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d"

RECEIPT_BYTES = 4009636

RECEIPT_BLOB = "fe957dc781a172e73ced728f21e2f10a62d5a337"

CACHE_KEY = ("lake-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-"
             "92af573a93dc23479019fd189ca711318fb086a1-51571338698-1")

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

LIMITS = {"wall_seconds": 1200, "cpu_seconds": 1200,
          "address_space_bytes": 8 * 1024**3, "cpu_count": 1,
          "file_bytes": 256 * 1024**2, "lean_jobs": 1}

LEAN_FLAGS = ["-j1", "-DwarningAsError=true", "-DautoImplicit=false", "-DElab.async=false"]

MAX_SOURCE = 4 * 1024**2

MAX_OBJECT = 64 * 1024**2

MAX_JSON = 8 * 1024**2

MAX_BINARY = 256 * 1024**2

class GateError(Exception):
    """A failed input binding or verification stage."""

def require(condition: bool, message: str) -> None:
    if not condition:
        raise GateError(message)

def utc_now() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="microseconds")

def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()

def valid_sha(value: object) -> bool:
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value) is not None

def absolute(path: Path) -> Path:
    path = Path(os.path.abspath(path))
    for part in (path, *path.parents):
        require(not part.is_symlink(), "Symlink input/output rejected: " + str(part))
    return path

def read_regular(path: Path, maximum: int) -> bytes:
    path = absolute(path)
    before = path.stat()
    require(stat.S_ISREG(before.st_mode), "Not a regular file: " + str(path))
    require(before.st_size <= maximum, "File exceeds bound: " + str(path))
    with path.open("rb") as stream:
        data = stream.read(maximum + 1)
    after = path.stat()
    keys = lambda s: (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns)
    require(keys(before) == keys(after) and len(data) == before.st_size,
            "File changed while being read: " + str(path))
    require(len(data) <= maximum, "Read exceeds bound: " + str(path))
    return data

def unique_object(pairs: list[tuple[str, object]]) -> dict:
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result

def parse_json(raw: bytes) -> dict:
    result = json.loads(raw, object_pairs_hook=unique_object)
    require(isinstance(result, dict), "Expected a JSON object")
    return result

def json_bytes(value: object) -> bytes:
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()

def write_new(path: Path, data: bytes, readonly: bool = False) -> None:
    path = absolute(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    if readonly:
        path.chmod(0o444)

def checkpoint(path: Path, value: dict) -> None:
    """Atomic receipts leave the preceding complete receipt after interruption."""
    path = absolute(path)
    temporary = path.with_name(path.name + ".pending")
    with temporary.open("wb") as stream:
        stream.write(json_bytes(value))
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temporary, path)

def safe_member(root: Path, relative: str) -> Path:
    require(isinstance(relative, str), "Nonstring relative path")
    posix = PurePosixPath(relative)
    require(not posix.is_absolute() and ".." not in posix.parts
            and str(posix) == relative and "\\" not in relative,
            "Invalid archive-relative path: " + relative)
    return absolute(root / relative)

def validate_manifest(value: dict) -> None:
    require(value["schema"] == EXPORT_SCHEMA, "Accepted manifest schema mismatch")
    require(value["repository"] == "taco-jpg/p196-algorithm", "Repository mismatch")
    require(value["source_commit"] == ACCEPTED_COMMIT
            and value["source_run_id"] == ACCEPTED_RUN
            and value["source_job_id"] == ACCEPTED_JOB,
            "Accepted source/run/job identity mismatch")
    require(value["source_branch"] == "main" and value["cache_key"] == CACHE_KEY,
            "Accepted cache scope/key mismatch")
    require(value["toolchain"] == TOOLCHAIN, "Accepted toolchain mismatch")
    require(value["receipt"] == {"git_blob": RECEIPT_BLOB, "sha256": RECEIPT_SHA256,
                                 "bytes": RECEIPT_BYTES}, "Receipt identity mismatch")
    modules = value["modules"]
    require(isinstance(modules, dict) and len(modules) == ACCEPTED_COUNT,
            "Expected exactly 38 accepted imports")
    require(not set(MODULES) & set(modules), "A new module is already in accepted imports")
    for module, item in modules.items():
        require(re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", module) is not None,
                "Invalid accepted module")
        stem = module.replace(".", "/")
        require(item["source_path"] == "lean/" + stem + ".lean"
                and item["object_path"] == "lean/.lake/build/lib/lean/" + stem + ".olean"
                and item["trace_path"] == "lean/.lake/build/lib/lean/" + stem + ".trace",
                "Accepted module path mismatch: " + module)
        require(valid_sha(item["source_sha256"]) and valid_sha(item["accepted_kernel_key"]),
                "Malformed accepted hash: " + module)
        require(set(item["p196_imports"]) <= set(modules), "Incomplete accepted import closure")
    reached, pending = set(), list(value["roots"])
    while pending:
        module = pending.pop()
        require(module in modules, "Missing accepted root")
        if module not in reached:
            reached.add(module)
            pending.extend(modules[module]["p196_imports"])
    require(reached == set(modules), "Accepted manifest includes unrelated modules")

def bind_runtime(args: argparse.Namespace) -> tuple[dict, dict]:
    receipt_raw = read_regular(args.toolchain_receipt, MAX_JSON)
    require(valid_sha(args.expected_toolchain_receipt)
            and sha(receipt_raw) == args.expected_toolchain_receipt,
            "Toolchain provenance receipt digest mismatch")
    receipt = parse_json(receipt_raw)
    provenance = receipt["install_provenance"]
    require(provenance["release_tag"] == "v4.19.0"
            and provenance["source_git_commit"] == LEAN_COMMIT
            and provenance["archive_sha256"] == LEAN_ARCHIVE_SHA256
            and provenance["actual_lean_version"] == LEAN_VERSION
            and receipt["checker_source_commit"] == CHECKER_COMMIT,
            "Official Lean/checker provenance mismatch")
    require(receipt["lean_binary"]["sha256"] == LEAN_BINARY_SHA256,
            "Nonofficial Lean 4.19 binary receipt")
    bound = {}
    for path, expected in ((args.toolchain / "bin/lean", receipt["lean_binary"]["sha256"]),
                           (args.checker, receipt["checker_binary"]["sha256"])):
        require(valid_sha(expected) and sha(read_regular(path, MAX_BINARY)) == expected,
                "Runtime binary disagrees with pinned provenance: " + str(path))
        require(os.access(path, os.X_OK), "Runtime binary is not executable")
        bound[path] = (expected, MAX_BINARY)
    require((args.toolchain / "lib/lean/Init.olean").is_file(), "Missing Lean runtime objects")
    require(not (args.toolchain / "lib/lean/P196").exists(), "P196 module shadowing in runtime")
    bound[args.toolchain_receipt] = (sha(receipt_raw), MAX_JSON)
    return {"toolchain": TOOLCHAIN, "compiler_source_commit": LEAN_COMMIT,
            "checker_source_commit": CHECKER_COMMIT,
            "provenance_receipt_sha256": sha(receipt_raw),
            "lean_binary_sha256": receipt["lean_binary"]["sha256"],
            "checker_binary_sha256": receipt["checker_binary"]["sha256"],
            "official_release_archive_sha256": LEAN_ARCHIVE_SHA256}, bound

BOOTSTRAP_SCHEMA = "p196-x07-unchanged-import-bootstrap-v1"


def bind_sources(args):
    raw = read_regular(args.manifest, MAX_JSON)
    require(valid_sha(args.expected_manifest) and sha(raw) == args.expected_manifest,
            "Manifest digest mismatch")
    manifest = parse_json(raw)
    validate_manifest(manifest)
    require(len(manifest["roots"]) == 6, "Expected exactly six import roots")
    order = manifest["import_order"]
    require(len(order) == 38 and set(order) == set(manifest["modules"]), "Invalid import order")
    original_raw = read_regular(args.original_receipt, MAX_JSON)
    require(len(original_raw) == RECEIPT_BYTES and sha(original_raw) == RECEIPT_SHA256,
            "Original full receipt digest mismatch")
    require(hashlib.sha1(b"blob " + str(len(original_raw)).encode() + b"\0" + original_raw).hexdigest()
            == RECEIPT_BLOB, "Original full receipt Git identity mismatch")
    original = parse_json(original_raw)
    require(original["source_commit"] == ACCEPTED_COMMIT and original["mode"] == "full"
            and original["status"] == "passed" and original["errors"] == []
            and original["toolchain"] == TOOLCHAIN, "Original receipt not accepted")
    require(set(original["allowed_axioms"]) == ALLOWED_AXIOMS, "Original axiom policy mismatch")
    require(all(original["phases"][p]["status"] == "passed"
                for p in ("rules", "build", "kernel_replay", "axioms")), "Original phase failed")
    require(original["phases"]["build"]["selected_module_count"] == 6784
            and original["phases"]["kernel_replay"]["module_count"] == 6784
            and original["phases"]["kernel_replay"]["incomplete_count"] == 0,
            "Original full receipt scope mismatch")
    sources, seen = {}, set()
    for module in order:
        item = manifest["modules"][module]
        require(set(item["p196_imports"]) <= seen, "Import order is not topological")
        source = read_regular(safe_member(args.repo, item["source_path"]), MAX_SOURCE)
        require(sha(source) == item["source_sha256"] == original["source_modules_sha256"][module],
                "Unchanged import source mismatch: " + module)
        require(item["accepted_kernel_key"] ==
                original["phases"]["kernel_replay"]["accepted_module_keys"][module],
                "Historical key reference mismatch")
        sources[module] = source
        seen.add(module)
    require(read_regular(args.repo / "lean/lean-toolchain", 128).decode().strip() == TOOLCHAIN,
            "Repository toolchain mismatch")
    return manifest, sources, raw, original_raw


class Bootstrap:
    def __init__(self, args):
        self.args = args
        self.output = args.output
        self.current = None
        require(not args.output.exists(), "Use a fresh bootstrap output directory")
        require(not args.output.is_relative_to(args.repo)
                and not args.output.is_relative_to(args.toolchain), "Output overlaps inputs")
        args.output.mkdir(parents=True)
        self.manifest = None
        self.sources = {}
        self.accepted = {}
        self.bound = {}
        self.progress = {"schema": BOOTSTRAP_SCHEMA, "status": "INPUT_BINDING",
            "started_utc": utc_now(), "stages": [], "modules": {}, "errors": [],
            "new_mathematical_results": [], "new_full_gauge_modules_built": [],
            "historical_keys_used_as_fresh_acceptance": False,
            "network_requests": [], "publication_actions": []}
        self.receipt = self.progress
        self.progress["native_stages"] = self.progress["stages"]
        self.persist()

    def execute(self):
        self.prepare()
        args = self.args
        lake = str(args.toolchain / "bin/lake")
        cwd = args.repo / "lean"
        self.invoke("compiler_version", [str(args.toolchain / "bin/lean"), "--version"],
                    args.output / "logs/compiler-version.log", cwd)
        require(read_regular(args.output / "logs/compiler-version.log", MAX_JSON).decode().strip() == LEAN_VERSION,
                "Actual compiler version mismatch")
        self.progress["status"] = "BUILDING_UNCHANGED_IMPORTS"
        self.persist()
        self.invoke("lake_restore_unchanged_sources", [lake, "build", *self.manifest["roots"]],
                    args.output / "logs/build.log", cwd)
        for module in self.manifest["import_order"]:
            stem = module.replace(".", "/")
            for relative in ("lean/.lake/build/lib/lean/" + stem + ".olean",
                             "lean/.lake/build/lib/lean/" + stem + ".ilean",
                             "lean/.lake/build/lib/lean/" + stem + ".trace",
                             "lean/.lake/build/ir/" + stem + ".c"):
                require((args.repo / relative).is_file(), "Missing normal Lake artifact: " + relative)
        self.collect_objects()
        self.progress["status"] = "REPLAYING_FRESH_OBJECTS"
        self.persist()
        ledger_path = args.repo / "lean/.lake/kernel-replay-ok.json"
        ledger = parse_json(read_regular(ledger_path, MAX_JSON)) if ledger_path.exists() else {}
        for module in self.manifest["import_order"]:
            item = self.manifest["modules"][module]
            obj = read_regular(args.repo / item["object_path"], MAX_OBJECT)
            trace = read_regular(args.repo / item["trace_path"], 1024**2)
            key = sha(TOOLCHAIN.encode() + obj + trace)
            record = {"module": module, "status": "FRESH_OBJECT_NOT_YET_REPLAYED",
                "source_sha256": sha(self.sources[module]), "object_sha256": sha(obj),
                "trace_sha256": sha(trace), "fresh_kernel_key": key,
                "historical_kernel_key": item["accepted_kernel_key"],
                "historical_key_is_not_acceptance_evidence": True,
                "checker_source_commit": CHECKER_COMMIT,
                "checker_binary_sha256": self.progress["bindings"]["runtime"]["checker_binary_sha256"]}
            self.progress["modules"][module] = record
            receipt = args.output / "receipts" / (module + ".json")
            receipt.parent.mkdir(parents=True, exist_ok=True)
            checkpoint(receipt, record)
            self.persist()
            replay = self.invoke("official_replay:" + module,
                [lake, "env", str(args.checker), "--verbose", module],
                args.output / "logs" / (module + ".replay.log"), cwd)
            text = read_regular(args.output / replay["log"], MAX_BINARY).decode()
            require(re.findall(r"(?m)^replaying\s+(\S+)\s*$", text) == [module],
                    "Replay did not identify exactly the requested module")
            require(read_regular(args.repo / item["object_path"], MAX_OBJECT) == obj
                    and read_regular(args.repo / item["trace_path"], 1024**2) == trace,
                    "Replayed object/trace changed: " + module)
            self.verify_inputs()
            record.update(status="FRESH_OBJECT_OFFICIALLY_REPLAYED", replay=replay,
                accepted_utc=utc_now(), mathematical_credit="unchanged established source")
            self.accepted[module] = key
            ledger[module] = key
            checkpoint(ledger_path, ledger)
            checkpoint(args.output / "accepted-ledger.json", self.accepted)
            checkpoint(args.output / "objects/lean/.lake/kernel-replay-ok.json", self.accepted)
            checkpoint(receipt, record)
            self.bound[args.repo / item["object_path"]] = (sha(obj), MAX_OBJECT)
            self.bound[args.repo / item["trace_path"]] = (sha(trace), 1024**2)
            self.persist()
            print(module + ": fresh object officially replayed", flush=True)
        self.verify_inputs()
        self.collect_objects()
        inventory = [{"path": p.relative_to(args.output).as_posix(),
                      "sha256": sha(read_regular(p, MAX_BINARY)), "bytes": p.stat().st_size}
                     for p in sorted((args.output / "objects").rglob("*")) if p.is_file()]
        bootstrap = {"schema": BOOTSTRAP_SCHEMA, "status": "FRESH_IMPORT_BOOTSTRAP_ACCEPTED",
            "finished_utc": utc_now(), "source_count": 38, "official_replay_count": 38,
            "bindings": self.progress["bindings"], "modules": self.progress["modules"],
            "files": inventory, "fresh_accepted_keys": self.accepted, "new_mathematical_results": [],
            "canonical_full_gauge_gate": "NOT_RUN_BY_THIS_HELPER"}
        write_new(args.output / "bootstrapped-inputs.json", json_bytes(bootstrap), readonly=True)
        self.progress["status"] = "FRESH_IMPORT_BOOTSTRAP_ACCEPTED"
        self.progress["bootstrapped_inputs_sha256"] = sha(read_regular(args.output / "bootstrapped-inputs.json", MAX_JSON))
        self.progress["finished_utc"] = utc_now()
        self.persist()

    def persist(self):
        self.progress["updated_utc"] = utc_now()
        checkpoint(self.args.output / "progress.json", self.progress)

    def verify_inputs(self):
        for path, (expected, maximum) in self.bound.items():
            require(sha(read_regular(path, maximum)) == expected, "Bound input changed: " + str(path))

    def assert_inputs(self):
        self.verify_inputs()

    def collect_objects(self):
        if self.manifest is None:
            return
        for module in self.manifest["import_order"]:
            item = self.manifest["modules"][module]
            stem = module.replace(".", "/")
            paths = [(item["object_path"], MAX_OBJECT), (item["trace_path"], 1024**2)]
            paths.extend(("lean/.lake/build/lib/lean/" + stem + suffix, MAX_OBJECT)
                         for suffix in (".ilean", ".olean.hash", ".ilean.hash"))
            paths.extend(("lean/.lake/build/ir/" + stem + suffix, MAX_OBJECT)
                         for suffix in (".c", ".c.hash", ".bc", ".bc.hash"))
            for relative, maximum in paths:
                source = self.args.repo / relative
                if source.exists():
                    destination = self.args.output / "objects" / relative
                    destination.parent.mkdir(parents=True, exist_ok=True)
                    raw = read_regular(source, maximum)
                    temporary = destination.with_name(destination.name + ".pending")
                    with temporary.open("wb") as handle:
                        handle.write(raw)
                        handle.flush()
                        os.fsync(handle.fileno())
                    os.replace(temporary, destination)

    # Same bounded process execution and cleanup as the sealed reviewed runner.
    def invoke(self, stage: str, command: list[str], log: Path, cwd: Path) -> dict:
        self.assert_inputs()
        item = {"stage": stage, "command": command, "cwd": str(cwd),
                "environment": self.progress.get("execution_environment", {}),
                "started_utc": utc_now(), "finished_utc": None,
                "status": "RUNNING", "log": str(log.relative_to(self.output)),
                "returncode": None, "timed_out": False, "interrupted": False,
                "resource_limits": LIMITS, "cpu_affinity": [self.cpu]}
        self.receipt["native_stages"].append(item)
        if self.current is not None:
            self.current["stages"].append(item)
        self.persist()
        log.parent.mkdir(parents=True, exist_ok=True)
        started = time.monotonic()
        process = None
        interrupted = None

        def child_limits() -> None:
            os.sched_setaffinity(0, {self.cpu})
            resource.setrlimit(resource.RLIMIT_AS, (LIMITS["address_space_bytes"],) * 2)
            resource.setrlimit(resource.RLIMIT_CPU, (LIMITS["cpu_seconds"],) * 2)
            resource.setrlimit(resource.RLIMIT_FSIZE, (LIMITS["file_bytes"],) * 2)
            resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
            signal.pthread_sigmask(signal.SIG_UNBLOCK, {signal.SIGINT, signal.SIGTERM})

        try:
            with log.open("xb") as stream:
                old_mask = signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGINT, signal.SIGTERM})
                try:
                    process = subprocess.Popen(command, cwd=cwd, env=self.env, stdin=subprocess.DEVNULL,
                                               stdout=stream, stderr=subprocess.STDOUT,
                                               start_new_session=True, preexec_fn=child_limits)
                finally:
                    signal.pthread_sigmask(signal.SIG_SETMASK, old_mask)
                item["pid"] = process.pid
                self.persist()
                try:
                    process.wait(timeout=LIMITS["wall_seconds"])
                except subprocess.TimeoutExpired:
                    item["timed_out"] = True
                    os.killpg(process.pid, signal.SIGKILL)
                    process.wait()
                except BaseException as error:
                    item["interrupted"] = True
                    interrupted = error
                    os.killpg(process.pid, signal.SIGKILL)
                    process.wait()
                stream.flush()
                os.fsync(stream.fileno())
        except BaseException as error:
            interrupted = error
            item["interrupted"] = isinstance(error, KeyboardInterrupt)
            item["launch_or_wait_error"] = type(error).__name__ + ": " + str(error)
        finally:
            # Popen may have succeeded before checkpointing or waiting raises.
            # Also reap descendants if the group leader already exited. Never
            # finalize a failure while leaving a detached proof process alive.
            if process is not None:
                previous_handlers = {sig: signal.getsignal(sig) for sig in
                                     (signal.SIGINT, signal.SIGTERM)}
                try:
                    for sig in previous_handlers:
                        signal.signal(sig, signal.SIG_IGN)
                    try:
                        os.killpg(process.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    process.wait(timeout=5)
                    item["process_group_cleanup"] = "REAPED"
                except BaseException as cleanup_error:
                    item["process_group_cleanup"] = "FAILED"
                    item["cleanup_error"] = repr(cleanup_error)
                    if interrupted is None:
                        interrupted = cleanup_error
                finally:
                    for sig, previous in previous_handlers.items():
                        signal.signal(sig, previous)
            item["finished_utc"] = utc_now()
            item["elapsed_seconds"] = round(time.monotonic() - started, 6)
            item["returncode"] = None if process is None else process.returncode
            if log.exists():
                item["log_sha256"] = sha(read_regular(log, LIMITS["file_bytes"]))
                item["log_bytes"] = log.stat().st_size
            item["status"] = ("PASSED" if item["returncode"] == 0
                              and not item["timed_out"] and interrupted is None else "FAILED")
            self.persist()
        if interrupted is not None:
            raise interrupted
        require(item["status"] == "PASSED", stage + " failed; see " + str(log))
        return item

    def prepare(self):
        args = self.args
        memory, cpu = resource.getrlimit(resource.RLIMIT_AS), resource.getrlimit(resource.RLIMIT_CPU)
        affinity = sorted(os.sched_getaffinity(0))
        require(all(0 < x <= 8 * 1024**3 for x in memory), "Require <=8 GiB soft/hard RLIMIT_AS")
        require(all(0 < x <= 1200 for x in cpu), "Require <=1200 s soft/hard RLIMIT_CPU")
        require(len(affinity) == 1, "Require exactly one CPU affinity")
        self.cpu = affinity[0]
        self.progress["resource_limits"] = {"address_space_soft_hard_bytes": memory,
            "cpu_soft_hard_seconds": cpu, "cpu_affinity": affinity,
            "whole_batch_wall_limit_required_seconds": 1200}
        self.manifest, self.sources, manifest_raw, original_raw = bind_sources(args)
        runtime, self.bound = bind_runtime(args)
        self.bound[args.manifest] = (args.expected_manifest, MAX_JSON)
        self.bound[args.original_receipt] = (RECEIPT_SHA256, MAX_JSON)
        self.bound[absolute(Path(__file__))] = (sha(read_regular(Path(__file__), MAX_SOURCE)), MAX_SOURCE)
        self.progress["bindings"] = {"manifest_sha256": args.expected_manifest,
            "original_full_receipt_sha256": RECEIPT_SHA256, "runtime": runtime,
            "helper_sha256": self.bound[absolute(Path(__file__))][0],
            "historical_source_commit": ACCEPTED_COMMIT,
            "source_sha256": {m: sha(raw) for m, raw in self.sources.items()}}
        self.progress["roots"] = self.manifest["roots"]
        for name, raw in (("input-manifest.json", manifest_raw),
                          ("original-verification.json", original_raw),
                          ("runtime-receipt.json", read_regular(args.toolchain_receipt, MAX_JSON))):
            write_new(args.output / "evidence" / name, raw, readonly=True)
        for module, source in self.sources.items():
            path = self.manifest["modules"][module]["source_path"]
            write_new(args.output / "objects" / path, source, readonly=True)
            self.bound[args.repo / path] = (sha(source), MAX_SOURCE)
        tc_raw = read_regular(args.repo / "lean/lean-toolchain", 128)
        write_new(args.output / "objects/lean/lean-toolchain", tc_raw, readonly=True)
        self.bound[args.repo / "lean/lean-toolchain"] = (sha(tc_raw), 128)
        self.env = dict(os.environ)
        for name in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_GITHASH", "LEAN4CHECKER", "LEAN"):
            self.env.pop(name, None)
        self.env.update(PATH=str(args.toolchain / "bin") + ":/usr/bin:/bin",
            LEAN_SYSROOT=str(args.toolchain), LAKE_OVERRIDE_LEAN="true", LAKE_NO_CACHE="true",
            LEAN_NUM_THREADS="1", KERNEL_REPLAY_JOBS="1", KERNEL_REPLAY_BATCH_SIZE="1")
        self.progress["execution_environment"] = {k: self.env[k] for k in
            ("PATH", "LEAN_SYSROOT", "LAKE_OVERRIDE_LEAN", "LAKE_NO_CACHE",
             "LEAN_NUM_THREADS", "KERNEL_REPLAY_JOBS", "KERNEL_REPLAY_BATCH_SIZE")}
        self.persist()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('repo', 'manifest', 'original-receipt', 'toolchain', 'checker', 'output'):
        parser.add_argument('--' + name, type=Path, required=True)
    parser.add_argument('--runtime-receipt', dest='toolchain_receipt', type=Path, required=True)
    parser.add_argument('--expected-runtime-receipt', dest='expected_toolchain_receipt', required=True)
    parser.add_argument('--expected-manifest', required=True)
    args = parser.parse_args()
    for key, value in vars(args).items():
        if isinstance(value, Path):
            setattr(args, key, absolute(value))
    def interrupted(signum, frame):
        raise KeyboardInterrupt('Received signal ' + str(signum))
    signal.signal(signal.SIGTERM, interrupted)
    signal.signal(signal.SIGINT, interrupted)
    bootstrap = None
    try:
        bootstrap = Bootstrap(args)
        bootstrap.execute()
        print(json.dumps({'status': 'FRESH_IMPORT_BOOTSTRAP_ACCEPTED',
            'output': str(args.output), 'new_mathematical_results': []}), flush=True)
        return 0
    except BaseException as error:
        if bootstrap is not None:
            bootstrap.progress['status'] = 'INCOMPLETE_IMPORT_BOOTSTRAP'
            bootstrap.progress['errors'].append({'type': type(error).__name__,
                'message': str(error), 'observed_utc': utc_now()})
            try:
                bootstrap.collect_objects()
            except BaseException as capture_error:
                bootstrap.progress['errors'].append({'capture_error': repr(capture_error)})
            bootstrap.progress['finished_utc'] = utc_now()
            bootstrap.persist()
        print(type(error).__name__ + ': ' + str(error), file=sys.stderr, flush=True)
        return 130 if isinstance(error, KeyboardInterrupt) else 1


if __name__ == '__main__':
    raise SystemExit(main())

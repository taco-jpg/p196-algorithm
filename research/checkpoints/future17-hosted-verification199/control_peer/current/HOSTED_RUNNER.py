#!/usr/bin/env python3
"""One hosted future17 verification; no repository build, ref write, or credential use."""
import argparse
import hashlib
import json
import os
import re
import resource
import signal
import stat
import subprocess
import sys
import tarfile
import time
import traceback
import urllib.request
from decimal import Decimal
from pathlib import Path, PurePosixPath

REPOSITORY = "taco-jpg/p196-algorithm"
BRANCH = "p196-custody/f86-v163-recovery"
PACKET = "research/checkpoints/future17-hosted-verification199"
MODULE = "FourteenTwoNinesFutureReturn"
PUBLIC = "P196.Research.FourteenTwoNinesFutureReturn.same_fourteen_two_nines_future_return"
LITERAL = "literal_same_fourteen_two_nines_future_return"
FOUNDATION = "P196.Foundations.LychrelDigitSums"
FOUNDATION_REF = "21b0a49914020c33ad48952b4e40bec32a4de0bb"
FOUNDATION_PATH = "lean/P196/Foundations/LychrelDigitSums.lean"
FOUNDATION_SOURCE = (218799, "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57")
FOUNDATION_OBJECT = (13922984, "a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4")
LEAF_SOURCE = (8366, "94859c7d6a7b5aff57f3f60e9947c44eea2d8d9d64edd0afe44f4db5451e4fdc")
LEAF_AUDIT = (1535, "765be77c71ac8295c4f1eddc5a337813c515b504bbf92096a25246af2cb06708")
STANDARD_PINS = (298950, "3ed3dbdaa60c313d25c44331f1cb4bb492d0053ae7ec79406fa106b2e7bae124")
LEAN_SHA = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_REF = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
SOURCE_REVIEW_BLOB = "be7b7d7f55db60a6ee0370f1a1a06723f5b9b552"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LIMITS = {"memory_bytes": 8 * 1024**3, "cpu_seconds": 600,
          "wall_seconds": 600, "stack_bytes": 64 * 1024**2,
          "output_file_bytes": 64 * 1024**2,
          "tooling_file_bytes": 512 * 1024**2, "cpu_count": 1}
RUNNER_BUDGET_NS = 750 * 10**9
FINAL_RESERVE_NS = 30 * 10**9
CHUNK = 1024 * 1024

class VerificationError(RuntimeError):
    pass

class StoppedBySignal(VerificationError):
    pass

def require(ok, message):
    if not ok:
        raise VerificationError(message)

def sha_bytes(raw):
    return hashlib.sha256(raw).hexdigest()

def fingerprint(path):
    require(path.is_file() and not path.is_symlink(), "Expected regular file: " + str(path))
    before = path.stat()
    h = hashlib.sha256()
    count = 0
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(CHUNK), b""):
            h.update(chunk)
            count += len(chunk)
    after = path.stat()
    require((before.st_size, before.st_mtime_ns, before.st_ino) ==
            (after.st_size, after.st_mtime_ns, after.st_ino), "File changed during read")
    return {"bytes": count, "sha256": h.hexdigest(),
            "permissions": stat.S_IMODE(after.st_mode)}

def bind_raw(raw, pin, label):
    require(len(raw) == pin[0] and sha_bytes(raw) == pin[1], "Wrong exact bytes: " + label)

def bind_file(path, pin):
    got = fingerprint(path)
    require((got["bytes"], got["sha256"]) == pin, "Wrong file: " + str(path))
    return got

def atomic_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()
    temporary = path.with_name(path.name + ".partial")
    with temporary.open("wb") as f:
        f.write(raw)
        f.flush()
        os.fsync(f.fileno())
    os.replace(temporary, path)

def exact_write(path, raw, mode=0o644):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as f:
        f.write(raw)
        f.flush()
        os.fsync(f.fileno())
    os.chmod(path, mode)

def unique_json(raw):
    def hook(items):
        result = {}
        for key, value in items:
            require(key not in result, "Duplicate JSON key")
            result[key] = value
        return result
    return json.loads(raw, object_pairs_hook=hook)

def seconds(ns):
    return format(Decimal(ns) / Decimal(10**9), ".9f")

def safe_member(name):
    p = PurePosixPath(name)
    require(not p.is_absolute() and ".." not in p.parts, "Unsafe archive member")
    return p

def parse_queries(raw, expected):
    text = raw.decode("utf-8", errors="strict")
    require("\x00" not in text, "NUL in Lean output")
    require(not re.search(r"(?m)^.*\b(?:error|warning):", text),
            "Unexpected Lean diagnostic in successful query stage")
    def canonical(name):
        if name == PUBLIC.rsplit(".", 1)[1]:
            return PUBLIC
        return name
    events = []
    ax = re.compile(r"(?m)^'([A-Za-z0-9_.]+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$")
    for match in ax.finditer(text):
        values = [x.strip() for x in (match.group(2) or "").split(",") if x.strip()]
        require(set(values) <= ALLOWED_AXIOMS, "Unapproved axiom in actual output")
        events.append({"kind": "axioms", "name": canonical(match.group(1)),
                       "axioms": values, "start": match.start(), "end": match.end()})
    accepted_check_names = [PUBLIC, PUBLIC.rsplit(".", 1)[1], LITERAL]
    check = re.compile(r"(?m)^(" + "|".join(re.escape(x) for x in accepted_check_names) + r")(?=\s|:|\()")
    for match in check.finditer(text):
        events.append({"kind": "check", "name": canonical(match.group(1)),
                       "start": match.start(), "end": match.end()})
    events.sort(key=lambda row: row["start"])
    observed = [(row["kind"], row["name"]) for row in events]
    require(observed == expected, "Ordered full-query output mismatch: " + repr(observed))
    for index, row in enumerate(events):
        if row["kind"] == "check":
            end = events[index + 1]["start"] if index + 1 < len(events) else len(text)
            body = text[row["start"]:end].strip()
            require(":" in body and len(body) > len(row["name"]), "Incomplete #check output")
            row["complete_type_output"] = body
    return {"status": "PASS_ALL_ORDERED_QUERIES", "events": events,
            "raw_log_bytes": len(raw), "raw_log_sha256": sha_bytes(raw)}

class Run:
    def __init__(self, root, activation, bootstrap):
        self.root, self.evidence = root, root / "evidence"
        self.work = root / "work"
        self.work.mkdir(exist_ok=False)
        self.start_ns = bootstrap["started_monotonic_ns"]
        require(isinstance(self.start_ns, int) and self.start_ns <= time.monotonic_ns(),
                "Invalid bootstrap monotonic origin")
        self.activation = activation
        self.active_pid = None
        self.allowed_cpus = sorted(os.sched_getaffinity(0))
        require(self.allowed_cpus, "No allowed CPU")
        self.cpu = self.allowed_cpus[0]
        self.report = {
            "schema": "p196-future17-hosted-native-result-v1", "status": "RUNNING",
            "target_module": MODULE, "leaf_accepted": False, "canonical_pool_admission": False,
            "source_review_blob": SOURCE_REVIEW_BLOB,
            "github": {k: os.environ.get(k) for k in
                       ("GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_REF_NAME",
                        "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT")},
            "activation_id": activation["activation_id"], "task": activation["task"],
            "prior_accounting": activation["prior_accounting"],
            "limits": LIMITS, "job_timeout_minutes": 14,
            "runner_budget_seconds": 750, "finalization_reserve_seconds": 30,
            "allowed_cpu_list_before": self.allowed_cpus, "selected_cpu": self.cpu,
            "stages": [], "downloads": [], "foundation_mode": None,
            "provider_reconstruction_attempts": 0,
            "provider_verification_is_repeated": True,
            "provider_mathematical_credit": 0,
            "original70705_status_not_reinterpreted": True,
            "runner_started_unix_ns": time.time_ns()}
        self.save()

    def save(self):
        rows = self.report["stages"]
        self.report["controlled_subprocesses_started"] = sum(bool(r.get("started")) for r in rows)
        self.report["p196_verification_subprocesses_started"] = sum(
            bool(r.get("started")) and r["role"] in ("provider", "leaf") for r in rows)
        self.report["accepted_provider_stage_reruns_started"] = sum(
            bool(r.get("started")) and r["role"] == "provider" for r in rows)
        self.report["accepted_source_recompilations_started"] = sum(
            bool(r.get("started")) and r["role"] == "provider" and r["kind"] == "compile" for r in rows)
        self.report["accepted_provider_replays_started"] = sum(
            bool(r.get("started")) and r["role"] == "provider" and r["kind"] == "default_replay" for r in rows)
        self.report["process_count_scope"] = "Direct controlled subprocesses only; no historical or descendant process count inferred"
        self.report["current_runner_charge_ns"] = time.monotonic_ns() - self.start_ns
        self.report["current_runner_charge_seconds"] = seconds(self.report["current_runner_charge_ns"])
        self.report["charge_scope"] = "From bootstrap monotonic start to this observation; final JSON write and artifact upload excluded"
        atomic_json(self.evidence / "LEAN_VERIFICATION.json", self.report)

    def remaining(self):
        return self.start_ns + RUNNER_BUDGET_NS - time.monotonic_ns()

    def check_lease(self):
        require(int(time.time() * 1000) < self.activation["task"]["expiresAt"],
                "Current supplied lease expired before subprocess launch")

    def download(self, url, destination, max_bytes):
        require(url.startswith(("https://raw.githubusercontent.com/",
                                "https://github.com/leanprover/",
                                "https://codeload.github.com/leanprover/")),
                "Unexpected download origin")
        require(self.remaining() > FINAL_RESERVE_NS + 5 * 10**9, "No setup time remains")
        destination.parent.mkdir(parents=True, exist_ok=True)
        begin, wall = time.monotonic_ns(), time.time_ns()
        row = {"url": url, "destination": str(destination),
               "started_unix_ns": wall, "status": "INCOMPLETE"}
        self.report["downloads"].append(row)
        try:
            timeout = max(1, min(60, int((self.remaining() - FINAL_RESERVE_NS) / 10**9)))
            request = urllib.request.Request(url, headers={"User-Agent": "P196-pinned-public-verification"})
            h, count = hashlib.sha256(), 0
            with urllib.request.urlopen(request, timeout=timeout) as response, destination.open("xb") as out:
                row["resolved_url"] = response.geturl()
                while True:
                    require(self.remaining() > FINAL_RESERVE_NS, "Setup cumulative deadline reached")
                    chunk = response.read(CHUNK)
                    if not chunk:
                        break
                    count += len(chunk)
                    require(count <= max_bytes, "Download exceeds declared size envelope")
                    out.write(chunk)
                    h.update(chunk)
                out.flush()
                os.fsync(out.fileno())
            row.update({"status": "COMPLETE", "bytes": count, "sha256": h.hexdigest()})
        finally:
            row["ended_unix_ns"] = time.time_ns()
            row["elapsed_ns"] = time.monotonic_ns() - begin
            self.save()
        return destination.read_bytes() if max_bytes <= 2 * CHUNK else None

    def native_environment(self, toolchain, objects):
        env = {key: os.environ[key] for key in ("HOME", "LANG", "LC_ALL", "TMPDIR", "TZ")
               if key in os.environ}
        env.update({"PATH": str(toolchain / "bin") + ":/usr/bin:/bin",
                    "LEAN_PATH": str(objects) + ":" + str(toolchain / "lib/lean"),
                    "LEAN_SYSROOT": str(toolchain),
                    "LD_LIBRARY_PATH": str(toolchain / "lib/lean"),
                    "LEAN_NUM_THREADS": "1", "NO_COLOR": "1", "TERM": "dumb",
                    "MAKEFLAGS": "-j1", "CMAKE_BUILD_PARALLEL_LEVEL": "1"})
        return env

    def stop_group(self, pid, sig):
        try:
            os.killpg(pid, sig)
            return True
        except ProcessLookupError:
            return False

    def stage(self, label, role, kind, command, cwd, env, queries=None, protected=None):
        self.check_lease()
        available = self.remaining() - FINAL_RESERVE_NS
        require(available >= 2 * 10**9, "Insufficient cumulative budget for another subprocess")
        wall_ns = min(LIMITS["wall_seconds"] * 10**9, available)
        before = {str(p): fingerprint(p) for p in (protected or [])}
        row = {
            "label": label, "role": role, "kind": kind, "command": command,
            "cwd": str(cwd), "environment": {k: env.get(k) for k in
                ("PATH", "LEAN_PATH", "LEAN_SYSROOT", "LD_LIBRARY_PATH", "LEAN_NUM_THREADS",
                 "NO_COLOR", "TERM", "MAKEFLAGS", "CMAKE_BUILD_PARALLEL_LEVEL")},
            "effective_limits": {**LIMITS, "wall_seconds": seconds(wall_ns)},
            "selected_cpu": self.cpu, "started": False, "status": "INCOMPLETE",
            "protected_before": before, "returncode": None, "timed_out": False,
            "measured_wall_overrun": False, "output_limit_exceeded": False,
            "query_status": "NOT_EVALUATED",
            "effective_file_limit_bytes": (LIMITS["tooling_file_bytes"] if role == "tooling"
                                           else LIMITS["output_file_bytes"])}
        self.report["stages"].append(row)
        log = self.evidence / "logs" / (label + ".log")
        log.parent.mkdir(parents=True, exist_ok=True)
        begin, unix = time.monotonic_ns(), time.time_ns()
        row["launch_unix_ns"], row["launch_monotonic_ns"] = unix, begin
        self.save()
        def limits():
            os.setsid()
            os.sched_setaffinity(0, {self.cpu})
            resource.setrlimit(resource.RLIMIT_AS, (LIMITS["memory_bytes"], LIMITS["memory_bytes"]))
            resource.setrlimit(resource.RLIMIT_CPU, (600, 600))
            resource.setrlimit(resource.RLIMIT_STACK, (LIMITS["stack_bytes"], LIMITS["stack_bytes"]))
            resource.setrlimit(resource.RLIMIT_FSIZE,
                               (row["effective_file_limit_bytes"], row["effective_file_limit_bytes"]))
        proc, usage, status = None, None, None
        cleanup = []
        try:
            with log.open("xb") as output:
                proc = subprocess.Popen(command, cwd=cwd, env=env, stdout=output,
                                        stderr=subprocess.STDOUT, preexec_fn=limits)
                self.active_pid = proc.pid
                row["started"], row["pid"] = True, proc.pid
                self.save()
                deadline = begin + wall_ns
                while True:
                    pid, observed, measured = os.wait4(proc.pid, os.WNOHANG)
                    if pid:
                        status, usage = observed, measured
                        break
                    output_overrun = log.stat().st_size > LIMITS["output_file_bytes"]
                    if time.monotonic_ns() >= deadline or output_overrun:
                        row["timed_out"] = time.monotonic_ns() >= deadline
                        row["output_limit_exceeded"] = output_overrun
                        cleanup.append({"signal": "SIGTERM", "unix_ns": time.time_ns(),
                                        "sent": self.stop_group(proc.pid, signal.SIGTERM)})
                        grace = time.monotonic_ns() + 2 * 10**9
                        while time.monotonic_ns() < grace:
                            pid, observed, measured = os.wait4(proc.pid, os.WNOHANG)
                            if pid:
                                status, usage = observed, measured
                                break
                            time.sleep(0.02)
                        if status is None:
                            cleanup.append({"signal": "SIGKILL", "unix_ns": time.time_ns(),
                                            "sent": self.stop_group(proc.pid, signal.SIGKILL)})
                            _, status, usage = os.wait4(proc.pid, 0)
                        break
                    time.sleep(0.02)
                proc.returncode = os.waitstatus_to_exitcode(status)
                row["returncode"] = proc.returncode
                row["process_end_monotonic_ns"] = time.monotonic_ns()
                row["process_end_unix_ns"] = time.time_ns()
                row["wait_elapsed_ns"] = row["process_end_monotonic_ns"] - begin
                row["wait_elapsed_seconds"] = seconds(row["wait_elapsed_ns"])
                row["measured_wall_overrun"] = row["wait_elapsed_ns"] > wall_ns
                row["child_user_seconds"] = usage.ru_utime
                row["child_system_seconds"] = usage.ru_stime
                row["child_maxrss_kib"] = usage.ru_maxrss
                row["measured_cpu_overrun"] = usage.ru_utime + usage.ru_stime > 600
                output.flush()
                os.fsync(output.fileno())
        except BaseException as error:
            row["status"] = "FAILED_SUBPROCESS_EXCEPTION"
            row["exception_type"], row["exception"] = type(error).__name__, str(error)
            if proc is not None and proc.returncode is None:
                cleanup.append({"signal": "SIGKILL", "unix_ns": time.time_ns(),
                                "sent": self.stop_group(proc.pid, signal.SIGKILL)})
                try:
                    _, status, usage = os.wait4(proc.pid, 0)
                    proc.returncode = os.waitstatus_to_exitcode(status)
                    row["returncode"] = proc.returncode
                except ChildProcessError:
                    row["wait_recovery"] = "No waitable child; result not inferred"
            raise
        finally:
            if proc is not None:
                cleanup.append({"signal": "SIGKILL_REMAINING_GROUP", "unix_ns": time.time_ns(),
                                "sent": self.stop_group(proc.pid, signal.SIGKILL)})
            self.active_pid = None
            row["cleanup"] = cleanup
            row["terminal_observed_unix_ns"] = time.time_ns()
            row["stage_elapsed_ns"] = time.monotonic_ns() - begin
            row["stage_elapsed_seconds"] = seconds(row["stage_elapsed_ns"])
            if log.exists():
                row["log"] = {"path": str(log.relative_to(self.evidence)), **fingerprint(log)}
            row["protected_after"] = {str(p): fingerprint(p) for p in (protected or [])}
            row["protected_unchanged"] = row["protected_after"] == before
            atomic_json(self.evidence / "resources" / (label + ".json"), row)
            self.save()
        row["output_limit_exceeded"] = (row["output_limit_exceeded"] or
                                        log.stat().st_size > LIMITS["output_file_bytes"])
        rejection = []
        if row["returncode"] != 0:
            rejection.append("actual_nonzero_returncode")
        for key in ("timed_out", "measured_wall_overrun", "measured_cpu_overrun", "output_limit_exceeded"):
            if row[key]:
                rejection.append(key)
        if not row["protected_unchanged"]:
            rejection.append("protected_input_changed")
        if rejection:
            row["status"], row["rejection_reasons"] = "FAILED_ACTUAL_STAGE", rejection
            atomic_json(self.evidence / "resources" / (label + ".json"), row)
            self.save()
            raise VerificationError("Subprocess rejected; actual process result retained: " + label)
        if queries is not None:
            try:
                result = parse_queries(log.read_bytes(), queries)
            except BaseException as error:
                row["status"], row["query_status"] = "FAILED_QUERY_VALIDATION", "FAILED"
                row["query_error"] = str(error)
                atomic_json(self.evidence / "resources" / (label + ".json"), row)
                self.save()
                raise
            atomic_json(self.evidence / "queries" / (label + ".json"), result)
            row["query_status"] = result["status"]
            row["query_outputs"] = len(result["events"])
        row["status"] = "PASS"
        atomic_json(self.evidence / "resources" / (label + ".json"), row)
        self.save()
        return row

    def fetch_source(self, ref, path, destination, pin):
        require(re.fullmatch(r"[0-9a-f]{40}", ref), "Unpinned source commit")
        require(re.fullmatch(r"[A-Za-z0-9_./-]+", path) and ".." not in path,
                "Invalid source path")
        raw = self.download("https://raw.githubusercontent.com/" + REPOSITORY + "/" +
                            ref + "/" + path, destination, max(2 * CHUNK, pin[0]))
        if raw is None:
            raw = destination.read_bytes()
        bind_raw(raw, pin, path)
        return raw

    def execute(self):
        commit = os.environ["GITHUB_SHA"]
        source_root = self.work / "source"
        objects = self.work / "objects"
        source_root.mkdir()
        objects.mkdir()
        leaf = source_root / (MODULE + ".lean")
        audit = source_root / (MODULE + "Audit.lean")
        foundation_source = source_root / "P196/Foundations/LychrelDigitSums.lean"
        leaf_raw = self.fetch_source(commit, PACKET + "/source/" + MODULE + ".lean.txt", leaf, LEAF_SOURCE)
        audit_raw = self.fetch_source(commit, PACKET + "/source/" + MODULE + "Audit.lean.txt", audit, LEAF_AUDIT)
        foundation_raw = self.fetch_source(FOUNDATION_REF, FOUNDATION_PATH,
                                           foundation_source, FOUNDATION_SOURCE)
        pins_path = self.work / "STANDARD_LIBRARY_PINS.json"
        pins_raw = self.fetch_source(commit, PACKET + "/STANDARD_LIBRARY_PINS.json",
                                    pins_path, STANDARD_PINS)
        expected_source_queries = ["#check same_fourteen_two_nines_future_return",
                                   "#print axioms same_fourteen_two_nines_future_return"]
        expected_audit_queries = [*expected_source_queries,
                                 "#check " + LITERAL, "#print axioms " + LITERAL]
        require([x for x in leaf_raw.decode().splitlines() if x.startswith("#")] ==
                expected_source_queries, "Changed source query inventory")
        require([x for x in audit_raw.decode().splitlines() if x.startswith("#")] ==
                expected_audit_queries, "Changed complete audit query inventory")
        require(re.findall(r"(?m)^import\s+(.+)$", leaf_raw.decode()) == [FOUNDATION],
                "Unexpected leaf dependency")
        require(re.findall(r"(?m)^import\s+(.+)$", foundation_raw.decode()) == ["Std"],
                "Unexpected reconstructed Foundation import")
        require(re.findall(r"(?m)^import\s+(.+)$", audit_raw.decode()) == [MODULE],
                "Unexpected audit import")
        for name, raw in [(MODULE + ".lean", leaf_raw), (MODULE + "Audit.lean", audit_raw),
                          ("P196/Foundations/LychrelDigitSums.lean", foundation_raw),
                          ("STANDARD_LIBRARY_PINS.json", pins_raw)]:
            exact_write(self.evidence / "source" / name, raw)
        toolchain, checker_root = self.work / "toolchain", self.work / "checker"
        toolchain.mkdir()
        checker_root.mkdir()
        lean_archive = self.work / "lean-4.19.0-linux.tar.zst"
        self.download("https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst",
                      lean_archive, 700 * CHUNK)
        env = self.native_environment(toolchain, objects)
        self.stage("setup01_unpack_lean", "tooling", "unpack",
                   ["/usr/bin/tar", "--zstd", "-xf", str(lean_archive),
                    "--strip-components=1", "-C", str(toolchain)],
                   self.work, env)
        lean = toolchain / "bin/lean"
        require(fingerprint(lean)["sha256"] == LEAN_SHA, "Pinned Lean executable mismatch")
        for library, size, sha in [
            ("libleanshared.so", 153918616, "2ab605c74c78f9ba4431a7b5305a4b28a9071d8a826f223eb14fe5530f78e14d"),
            ("libleanshared_1.so", 6120, "44bc5837306f8e24a5db0db56d56ca3114415bd65e3b107426d3c93e21d20098"),
            ("libInit_shared.so", 6120, "44bc5837306f8e24a5db0db56d56ca3114415bd65e3b107426d3c93e21d20098")]:
            bind_file(toolchain / "lib/lean" / library, (size, sha))
        checker_archive = self.work / "lean4checker.tar.gz"
        self.download("https://codeload.github.com/leanprover/lean4checker/tar.gz/" + CHECKER_REF,
                      checker_archive, 64 * CHUNK)
        with tarfile.open(checker_archive, "r:gz") as tar:
            for member in tar:
                parts = safe_member(member.name).parts
                require(parts and parts[0] == "lean4checker-" + CHECKER_REF,
                        "Checker source archive prefix differs from pinned commit")
                require(not member.issym() and not member.islnk() and
                        (member.isdir() or member.isfile()), "Unexpected checker source member")
                if len(parts) == 1:
                    continue
                dst = checker_root.joinpath(*parts[1:])
                if member.isdir():
                    dst.mkdir(parents=True, exist_ok=True)
                else:
                    inp = tar.extractfile(member)
                    require(inp is not None, "Missing checker source bytes")
                    with inp:
                        exact_write(dst, inp.read(), member.mode & 0o777)
        require((checker_root / "lean-toolchain").read_text().strip() ==
                "leanprover/lean4:v4.19.0", "Checker toolchain mismatch")
        self.stage("setup02_build_official_checker", "tooling", "build_checker",
                   [str(toolchain / "bin/lake"), "build", "Lean4Checker", "lean4checker"],
                   checker_root, env)
        checker = checker_root / ".lake/build/bin/lean4checker"
        require(checker.is_file(), "Official checker did not build")
        standard_pins = unique_json(pins_raw)["files"]
        require(len(standard_pins) == 1471, "Wrong standard-library inventory size")
        observed_runtime = []
        for row in standard_pins:
            safe_member(row["path"])
            path = toolchain / row["path"]
            got = bind_file(path, (row["bytes"], row["sha256"]))
            require(got["permissions"] == row["permissions"], "Standard input permissions changed")
            observed_runtime.append({"path": str(path), **got})
        require(len({row["path"] for row in observed_runtime}) == 1471,
                "Duplicate standard input")
        for path in (lean, checker, toolchain / "lib/lean/libleanshared.so",
                     toolchain / "lib/lean/libleanshared_1.so", toolchain / "lib/lean/libInit_shared.so"):
            observed_runtime.append({"path": str(path), **fingerprint(path)})
        atomic_json(self.evidence / "RUNTIME_BINDINGS.json", {
            "toolchain": "leanprover/lean4:v4.19.0", "checker_source_commit": CHECKER_REF,
            "checker_build_status": "PASS_OFFICIAL_SOURCE_BUILD",
            "historical_checker_binary_equality_required": False,
            "records": observed_runtime})
        self.report["runtime_inputs"] = len(observed_runtime)
        self.report["checker_object"] = fingerprint(checker)
        foundation_object = objects / "P196/Foundations/LychrelDigitSums.olean"
        foundation_object.parent.mkdir(parents=True, exist_ok=True)
        cached = self.activation.get("cached_foundation_path")
        common = [str(lean), "-j1", "-s65536", "-DElab.async=false"]
        if cached:
            cached_path = Path(cached)
            require(cached_path.is_absolute(), "Cached Foundation path must be absolute")
            bind_file(cached_path, FOUNDATION_OBJECT)
            with cached_path.open("rb") as inp, foundation_object.open("xb") as out:
                for chunk in iter(lambda: inp.read(CHUNK), b""):
                    out.write(chunk)
            bind_file(foundation_object, FOUNDATION_OBJECT)
            self.report["foundation_mode"] = "EXACT_ACCEPTED_OBJECT_REUSED"
        else:
            require(self.activation["restoration"]["allow_foundation_reconstruction"] is True,
                    "Provider reconstruction is not authorized")
            self.report["foundation_mode"] = "REPEATED_PROVIDER_RECONSTRUCTION_AND_REPLAY"
            self.report["provider_reconstruction_attempts"] = 1
            self.save()
            self.stage("provider01_foundation_compile", "provider", "compile",
                       [*common, "-o", str(foundation_object),
                        "P196/Foundations/LychrelDigitSums.lean"],
                       source_root, env, protected=[foundation_source, lean, checker])
            require(foundation_object.is_file(), "Foundation compilation produced no object")
            self.stage("provider02_foundation_default_replay", "provider", "default_replay",
                       [str(checker), FOUNDATION], source_root, env,
                       protected=[foundation_source, foundation_object, lean, checker])
        self.report["foundation_object"] = fingerprint(foundation_object)
        self.report["foundation_matches_historical_object"] = (
            self.report["foundation_object"]["bytes"],
            self.report["foundation_object"]["sha256"]) == FOUNDATION_OBJECT
        self.report["provider_mathematical_credit"] = 0
        exact_write(self.evidence / "objects/P196/Foundations/LychrelDigitSums.olean",
                    foundation_object.read_bytes())
        target = objects / (MODULE + ".olean")
        strict = [*common, "-DwarningAsError=true", "-DautoImplicit=false"]
        source_queries = [("check", PUBLIC), ("axioms", PUBLIC)]
        audit_queries = [*source_queries, ("check", LITERAL), ("axioms", LITERAL)]
        self.stage("leaf01_compile", "leaf", "compile",
                   [*strict, "-o", str(target), MODULE + ".lean"],
                   source_root, env, source_queries,
                   [leaf, audit, foundation_object, lean, checker])
        require(target.is_file(), "Leaf compilation produced no object")
        target_pin = fingerprint(target)
        self.stage("leaf02_default_same_object_replay", "leaf", "default_replay",
                   [str(checker), MODULE], source_root, env,
                   protected=[leaf, audit, target, foundation_object, lean, checker])
        require(fingerprint(target) == target_pin, "Leaf object changed after official replay")
        self.stage("leaf03_full_literal_audit", "leaf", "full_literal_audit",
                   [*strict, MODULE + "Audit.lean"], source_root, env, audit_queries,
                   [leaf, audit, target, foundation_object, lean, checker])
        require(fingerprint(target) == target_pin, "Leaf object changed after full literal audit")
        self.report["leaf_object"] = target_pin
        exact_write(self.evidence / "objects" / (MODULE + ".olean"), target.read_bytes())
        changed = []
        for row in observed_runtime:
            if fingerprint(Path(row["path"])) != {k: row[k] for k in
                                                  ("bytes", "sha256", "permissions")}:
                changed.append(row["path"])
        self.report["runtime_inputs_unchanged"] = not changed
        require(not changed, "Runtime mutation during verification")
        self.report["leaf_accepted"] = True
        self.report["status"] = "PASS_LEAF_COMPILE_DEFAULT_REPLAY_FULL17_LITERAL_AUDIT"
        self.report["source_queries_passed"] = 2
        self.report["full_audit_queries_passed"] = 4
        self.save()

def validate_activation(activation, script_path):
    require(activation["enabled"] is True and activation["status"] ==
            "ROOT_APPROVED_SINGLE_HOSTED_FUTURE17", "Activation is disabled")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "Wrong repository")
    require(os.environ.get("GITHUB_REF_NAME") == BRANCH == activation["expected_branch"],
            "Wrong existing custody branch")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push", "Only the reviewed push route is allowed")
    require(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Automatic reruns are not authorized")
    require(re.fullmatch(r"[0-9a-f]{40}", os.environ["GITHUB_SHA"]), "No actual commit identity")
    require(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]{7,100}", activation["activation_id"]),
            "Invalid unique activation identifier")
    require(re.fullmatch(r"[0-9a-f]{40}", activation["approved_preparation_commit"]),
            "Missing already-existing reviewed preparation commit")
    require(activation["approved_runner_sha256"] == fingerprint(script_path)["sha256"],
            "Current runner is not the approved runner")
    require(activation["source_review_blob"] == SOURCE_REVIEW_BLOB, "Wrong genuine source peer")
    require(activation["target_module"] == MODULE and activation["maximum_leaf_targets"] == 1,
            "Broadened native scope")
    require(activation["source_sha256"] == LEAF_SOURCE[1] and
            activation["audit_sha256"] == LEAF_AUDIT[1] and
            activation["foundation_source_sha256"] == FOUNDATION_SOURCE[1] and
            activation["standard_pins_sha256"] == STANDARD_PINS[1], "Wrong approved source/provider pins")
    require(activation["limits"] == LIMITS, "Resource envelope differs from approved proposal")
    task = activation["task"]
    require(isinstance(task, dict) and isinstance(task.get("taskId"), str) and
            bool(task["taskId"].strip()) and isinstance(activation.get("approved_task_id"), str) and
            bool(activation["approved_task_id"].strip()), "Missing actual nonempty task identity")
    require(task["owner"] == "bowen" and task["agentNumber"] == 516 and
            isinstance(task["fence"], int) and task["fence"] >= 1 and
            task["taskId"] == activation["approved_task_id"] and task["status"] == "active" and
            task["resultEventId"] is None, "Wrong current Root claim")
    require(isinstance(task["expiresAt"], int) and int(time.time() * 1000) < task["expiresAt"],
            "Current Root lease has expired")
    require(activation["deduplication"]["no_other_future17_launch_active"] is True and
            activation["deduplication"]["no_existing_future17_acceptance"] is True and
            activation["deduplication"]["worker615_and630_checked"] is True,
            "Native ownership deduplication has not been confirmed")
    restore = activation["restoration"]
    require(restore["maximum_foundation_reconstructions"] == 1 and
            restore["maximum_foundation_replays"] == 1 and
            restore["new_mathematical_credit"] == 0, "Provider restoration scope differs")
    require(isinstance(activation.get("prior_accounting"), dict),
            "Prior history must remain an explicit accounting object")

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, required=True)
    args = parser.parse_args()
    root = args.root.resolve(strict=True)
    evidence = root / "evidence"
    run = None
    try:
        activation_raw = (evidence / "control/ACTIVATION.json").read_bytes()
        bootstrap_raw = (evidence / "control/BOOTSTRAP.json").read_bytes()
        activation, bootstrap = unique_json(activation_raw), unique_json(bootstrap_raw)
        validate_activation(activation, Path(__file__).resolve())
        exact_write(evidence / "control/ACTIVATION_CONSUMED.json",
                    (json.dumps({"activation_id": activation["activation_id"],
                                 "actual_commit": os.environ["GITHUB_SHA"],
                                 "run_id": os.environ["GITHUB_RUN_ID"],
                                 "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
                                 "consumed_unix_ns": time.time_ns(),
                                 "activation_sha256": sha_bytes(activation_raw)},
                                indent=2) + "\n").encode())
        run = Run(root, activation, bootstrap)
        def interrupted(signum, _frame):
            if run.active_pid is not None:
                run.stop_group(run.active_pid, signal.SIGKILL)
            raise StoppedBySignal("Parent received signal " + str(signum))
        signal.signal(signal.SIGTERM, interrupted)
        signal.signal(signal.SIGINT, interrupted)
        run.execute()
    except BaseException as error:
        failure = {"status": "FAILED_NO_LEAF_ADMISSION", "error_type": type(error).__name__,
                   "error": str(error), "traceback": traceback.format_exc(),
                   "observed_unix_ns": time.time_ns()}
        atomic_json(evidence / "FAILURE.json", failure)
        if run is not None:
            run.report["status"] = "FAILED_NO_LEAF_ADMISSION"
            run.report["leaf_accepted"] = False
            run.report["failure"] = failure
            run.save()
        else:
            atomic_json(evidence / "PREACTIVATION_FAILURE.json", failure)
        raise
    finally:
        if run is not None:
            generated = []
            for path in run.work.glob("objects/**/*.olean"):
                relative = path.relative_to(run.work / "objects")
                target = evidence / "objects" / relative
                if not target.exists():
                    exact_write(target, path.read_bytes())
                generated.append({"path": str(relative), **fingerprint(target),
                                  "leaf_admitted": bool(run.report["leaf_accepted"] and
                                                        str(relative) == MODULE + ".olean")})
            for path in run.work.glob("source/**/*.lean"):
                target = evidence / "source" / path.relative_to(run.work / "source")
                if not target.exists():
                    exact_write(target, path.read_bytes())
            run.report["generated_objects_preserved"] = generated
            run.report["terminal_observed_unix_ns"] = time.time_ns()
            run.save()

if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""One exact P196 source: strict compile, official replay, full imported audit."""
import base64, gzip, hashlib, io, json, os, re, resource, signal
import subprocess, sys, tarfile, time, traceback, urllib.request
from pathlib import Path, PurePosixPath
MODULE = "P196.Direct196Nongrowth.KFourUnitFourThreeFourTenAncestryCore"
REPO = "taco-jpg/p196-algorithm"
TASK = "p196-root949-three-four-ten-ancestry-core-native"
BRANCH = "ci/root949-three-four-ten-native"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CHECKER_REF = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
QUERY_NAMES = [
 "Direct196Nongrowth.KFourUnitFourThreeFourTenAncestryCore.image_outer_one_second_le_ten",
 "Direct196Nongrowth.KFourUnitFourThreeFourTenAncestryCore.two_step_three_four_ten_source_lower"]
CHUNK = 1024 * 1024

class WholeDeadline(BaseException):
    pass

def require(value, message):
    if not value:
        raise RuntimeError(message)

def sha_bytes(raw):
    return hashlib.sha256(raw).hexdigest()

def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def check(raw, expected, label):
    got = identity(raw)
    for key in ("bytes", "sha256", "git_blob"):
        if key in expected:
            require(got[key] == expected[key], "Identity mismatch: " + label + ":" + key)
    return got

def write_exact(path, raw, mode=0o644):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    path.chmod(mode)

def json_bytes(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()

def atomic_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_name(path.name + ".partial")
    with temp.open("wb") as stream:
        stream.write(json_bytes(value))
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temp, path)

def unique_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "Duplicate JSON key")
            result[key] = value
        return result
    return json.loads(raw, object_pairs_hook=pairs)

def fingerprint(path):
    require(path.is_file() and not path.is_symlink(), "Missing regular file: " + str(path))
    before = path.stat()
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for part in iter(lambda: stream.read(CHUNK), b""):
            digest.update(part)
    after = path.stat()
    require((before.st_size, before.st_mtime_ns, before.st_ino) ==
            (after.st_size, after.st_mtime_ns, after.st_ino), "Changed file during read")
    return {"bytes": after.st_size, "sha256": digest.hexdigest(),
            "permissions": after.st_mode & 0o777}

def proc_group_rss(pgid):
    total = 0
    for path in Path("/proc").glob("[0-9]*/stat"):
        try:
            raw = path.read_text()
            fields = raw[raw.rfind(")") + 2:].split()
            if int(fields[2]) == pgid:
                total += int(fields[21]) * os.sysconf("SC_PAGE_SIZE")
        except (OSError, ValueError, IndexError):
            pass
    return total

def proc_group_members(pgid):
    members = []
    for path in Path("/proc").glob("[0-9]*/stat"):
        try:
            text = path.read_text()
            fields = text[text.rfind(")") + 2:].split()
            if int(fields[2]) == pgid:
                members.append(int(path.parent.name))
        except (OSError, ValueError, IndexError):
            pass
    return members

def stop_group(pgid):
    for sig in (signal.SIGTERM, signal.SIGKILL):
        try:
            os.killpg(pgid, sig)
        except ProcessLookupError:
            return
        time.sleep(0.1)

class Run:
    def __init__(self, root, manifest, activation):
        self.root, self.manifest, self.activation = root, manifest, activation
        self.work, self.evidence = root / "work", root / "evidence"
        self.work.mkdir(parents=True, exist_ok=False)
        self.evidence.mkdir(exist_ok=False)
        self.start_ns = time.monotonic_ns()
        self.deadline_fired = False
        self.cpu = min(os.sched_getaffinity(0))
        self.runtime_records, self.protected, self.products = [], [], []
        self.input_pins, self.compiled_target, self.compiled_pin = {}, None, None
        self.current_process = None
        self.report = {"schema": "P196_ROOT949_3410_NATIVE_RESULT_V1",
          "status": "PREPARING", "module": MODULE, "task": activation["live_claim"],
          "github": {k: os.environ.get(k) for k in
            ("GITHUB_SHA", "GITHUB_REF_NAME", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_REPOSITORY")},
          "source": manifest["source"], "audit": manifest["audit"],
          "stages": [], "downloads": [], "proof_invocations_started": 0,
          "provider_compile_replay": 0, "allowed_axioms": sorted(ALLOWED_AXIOMS),
          "limits": manifest["limits"], "native_acceptance": False}
        self.save()

    def save(self):
        self.report["elapsed_seconds"] = (time.monotonic_ns() - self.start_ns) / 1e9
        atomic_json(self.evidence / "RESULT.json", self.report)

    def remaining(self):
        return self.manifest["limits"]["whole_seconds"] - (time.monotonic_ns() - self.start_ns) / 1e9

    def check_deadline(self):
        if self.deadline_fired or self.remaining() <= 0:
            self.deadline_fired = True
            raise WholeDeadline("Absolute whole controller deadline")

    def authority(self):
        self.check_deadline()
        claim = self.activation["live_claim"]
        require(claim["agentNumber"] == 949 and claim["owner"] == "bowen", "Wrong principal")
        require(claim["taskId"] == TASK and claim["status"] == "active", "Wrong live claim")
        require(claim["fence"] == self.activation["fence"], "Wrong fence")
        require(time.time() * 1000 < claim["expiresAt"], "Captured authority expired")
        require(self.activation["status"] == "AUTHORIZED_ONE_NATIVE_RUN", "Inactive authorization")
        require(self.activation["module"] == MODULE, "Wrong target module")
        require(os.environ["GITHUB_REPOSITORY"] == REPO, "Wrong repository")
        require(os.environ["GITHUB_REF_NAME"] == BRANCH, "Wrong branch")
        require(os.environ["GITHUB_RUN_ATTEMPT"] == "1", "Rerun requires fresh authority")
        require(str(self.activation["run_id"]) == os.environ["GITHUB_RUN_ID"], "Wrong exact run")
        require(self.activation["run_attempt"] == 1, "Wrong bound attempt")
        require(self.activation["expected_head_sha"] == os.environ["GITHUB_SHA"], "Wrong bound head")
        require(self.remaining() > self.manifest["limits"]["reserve_seconds"], "No remaining budget")


    def download(self, url, path, expected):
        self.authority()
        require(url.startswith(("https://raw.githubusercontent.com/", "https://github.com/leanprover/",
                                "https://codeload.github.com/leanprover/")), "Unexpected download origin")
        path.parent.mkdir(parents=True, exist_ok=True)
        digest = hashlib.sha256()
        git = hashlib.sha1(b"blob " + str(expected["bytes"]).encode() + b"\0")
        count, start = 0, time.monotonic_ns()
        request = urllib.request.Request(url, headers={"User-Agent": "P196-Root949-Native3410"})
        with urllib.request.urlopen(request, timeout=20) as response, path.open("xb") as stream:
            while True:
                self.authority()
                part = response.read(CHUNK)
                if not part:
                    break
                count += len(part)
                require(count <= expected["bytes"], "Download exceeds pinned size")
                stream.write(part)
                digest.update(part)
                git.update(part)
            stream.flush()
            os.fsync(stream.fileno())
        got = {"bytes": count, "sha256": digest.hexdigest(), "git_blob": git.hexdigest()}
        for key in ("bytes", "sha256", "git_blob"):
            if key in expected:
                require(got[key] == expected[key], "Download identity mismatch: " + str(path.name))
        self.report["downloads"].append({"url": url, **got,
            "seconds": (time.monotonic_ns() - start) / 1e9})
        self.save()
        return got

    def environment(self, toolchain, objects):
        env = {key: os.environ[key] for key in ("HOME", "LANG", "LC_ALL", "TMPDIR", "TZ")
               if key in os.environ}
        env.update({"PATH": str(toolchain / "bin") + ":/usr/bin:/bin",
                    "LEAN_PATH": str(objects) + ":" + str(toolchain / "lib/lean"),
                    "LEAN_SYSROOT": str(toolchain), "LD_LIBRARY_PATH": str(toolchain / "lib/lean"),
                    "LEAN_NUM_THREADS": "1", "NO_COLOR": "1", "TERM": "dumb",
                    "MAKEFLAGS": "-j1", "CMAKE_BUILD_PARALLEL_LEVEL": "1"})
        return env

    def stage(self, name, argv, cwd, env, proof=False, query=False, protected=()):
        self.authority()
        limits = self.manifest["limits"]
        if proof:
            require(all(fingerprint(Path(p)) == pin for p, pin in self.input_pins.items()),
                    "Source/provider changed before proof stage")
        before = {str(p): fingerprint(p) for p in protected}
        cap = limits["proof_stage_wall_seconds"] if proof else limits["tooling_wall_seconds"]
        cap = min(cap, self.remaining() - limits["reserve_seconds"])
        require(cap >= 2, "Insufficient stage budget")
        cpu_cap = limits["proof_cpu_seconds"] if proof else limits["tooling_wall_seconds"]
        row = {"name": name, "argv": argv, "cwd": str(cwd), "proof": proof,
               "started": False, "returncode": None, "status": "PREPARED",
               "wall_cap_seconds": cap, "cpu_cap_seconds": cpu_cap,
               "cpu": self.cpu, "child_umask": "0022", "peak_group_rss": 0, "limit_reason": None,
               "protected_before": before, "process_group_members_after": None}
        self.report["stages"].append(row)
        self.save()
        stdout_path, stderr_path = self.evidence / (name + ".stdout"), self.evidence / (name + ".stderr")
        def child_limits():
            os.umask(0o022)
            os.sched_setaffinity(0, {self.cpu})
            resource.setrlimit(resource.RLIMIT_AS, (limits["address_space_bytes"],) * 2)
            resource.setrlimit(resource.RLIMIT_STACK, (limits["stack_bytes"],) * 2)
            resource.setrlimit(resource.RLIMIT_CPU, (int(cpu_cap), int(cpu_cap) + 1))
            size = 64 * CHUNK if proof else 512 * CHUNK
            resource.setrlimit(resource.RLIMIT_FSIZE, (size, size))
        proc, start_ns, end_ns, stage_error = None, None, None, None
        usage_before = resource.getrusage(resource.RUSAGE_CHILDREN)
        try:
            with stdout_path.open("xb") as out, stderr_path.open("xb") as err:
                self.authority()
                cap = min(cap, self.remaining() - limits["reserve_seconds"])
                require(cap >= 2, "Insufficient budget at process entry")
                row["wall_cap_seconds"] = cap
                start_ns = time.monotonic_ns()
                row["started_unix_ns"] = time.time_ns()
                row["started_utc"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
                row["launch_state"] = "DURABLE_LAUNCH_INTENT"
                row["launch_intent_unix_ns"] = time.time_ns()
                self.save()
                self.authority()
                proc = subprocess.Popen(argv, cwd=str(cwd), env=env, stdin=subprocess.DEVNULL,
                    stdout=out, stderr=err, start_new_session=True, preexec_fn=child_limits)
                row["launch_state"] = "PID_OBSERVED"
                row["spawn_observed_unix_ns"] = time.time_ns()
                self.current_process = proc
                row.update({"started": True, "pid": proc.pid, "pgid": proc.pid, "status": "RUNNING"})
                if proof:
                    self.report["proof_invocations_started"] += 1
                self.save()
                while proc.poll() is None:
                    elapsed = (time.monotonic_ns() - start_ns) / 1e9
                    rss = proc_group_rss(proc.pid)
                    row["peak_group_rss"] = max(row["peak_group_rss"], rss)
                    reason = None
                    if elapsed >= cap:
                        reason = "STAGE_WALL_LIMIT"
                    elif rss > limits["rss_bytes"]:
                        reason = "GROUP_RSS_LIMIT"
                    elif stdout_path.stat().st_size + stderr_path.stat().st_size > limits["output_bytes"]:
                        reason = "OUTPUT_LIMIT"
                    elif time.time() * 1000 >= self.activation["live_claim"]["expiresAt"]:
                        reason = "CAPTURED_AUTHORITY_EXPIRED"
                    if reason:
                        row["limit_reason"] = reason
                        stop_group(proc.pid)
                        break
                    time.sleep(0.05)
                row["returncode"] = proc.wait(timeout=3)
        except BaseException as error:
            stage_error = error
            row["exception"] = type(error).__name__ + ":" + str(error)
        finally:
            end_ns = time.monotonic_ns()
            row["ended_unix_ns"] = time.time_ns()
            row["ended_utc"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
            row["elapsed_seconds"] = 0 if start_ns is None else (end_ns - start_ns) / 1e9
            cleanup_ns = time.monotonic_ns()
            if proc is not None:
                row["group_members_before_cleanup"] = proc_group_members(proc.pid)
                if proc.poll() is None or row["group_members_before_cleanup"]:
                    stop_group(proc.pid)
                try:
                    row["returncode"] = proc.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    row["cleanup_failed"] = True
                row["process_group_members_after"] = proc_group_members(proc.pid)
                if row["process_group_members_after"]:
                    row["cleanup_failed"] = True
            elif row.get("launch_state") == "DURABLE_LAUNCH_INTENT":
                row["launch_state"] = "UNKNOWN_NO_RETURNED_PID"
                row["started"] = None
                row["process_group_members_after"] = None
                row["cleanup_failed"] = True
                self.report.setdefault("unknown_launches", []).append(name)
            else:
                row["launch_state"] = "NOT_ENTERED"
                row["process_group_members_after"] = []
            row["cleanup_seconds"] = (time.monotonic_ns() - cleanup_ns) / 1e9
            self.current_process = None
            usage_after = resource.getrusage(resource.RUSAGE_CHILDREN)
            row["cpu_seconds"] = ((usage_after.ru_utime + usage_after.ru_stime) -
                                  (usage_before.ru_utime + usage_before.ru_stime))
            row["reaped_children_peak_rss_bytes"] = usage_after.ru_maxrss * 1024
            row["raw_log_paths"] = [str(stdout_path), str(stderr_path)]
            if self.deadline_fired:
                row["status"] = "WHOLE_DEADLINE_REACHED"
                raise WholeDeadline("Deadline reached during stage: " + name)
            outputs = [p.read_bytes() if p.exists() else b"" for p in (stdout_path, stderr_path)]
            for key, raw in zip(("stdout", "stderr"), outputs):
                row[key + "_identity"] = identity(raw)
                row[key + "_inline_complete"] = len(raw) <= limits["output_bytes"]
                try:
                    row[key] = raw.decode("utf-8", errors="strict") if row[key + "_inline_complete"] else ""
                except UnicodeDecodeError:
                    row[key] = ""
                    row[key + "_utf8_error"] = True
            violations = []
            if sum(map(len, outputs)) > limits["output_bytes"]:
                violations.append("FINAL_OUTPUT_LIMIT")
            if row["elapsed_seconds"] > cap:
                violations.append("FINAL_WALL_LIMIT")
            if row["cpu_seconds"] > cpu_cap:
                violations.append("FINAL_CPU_LIMIT")
            if row["reaped_children_peak_rss_bytes"] > limits["rss_bytes"]:
                violations.append("FINAL_REAPED_RSS_LIMIT")
            if row["ended_unix_ns"] >= self.activation["live_claim"]["expiresAt"] * 1000000:
                violations.append("FINAL_AUTHORITY_EXPIRED")
            row["final_limit_violations"] = violations
            if violations and row["limit_reason"] is None:
                row["limit_reason"] = violations[0]
            try:
                row["protected_after"] = {str(p): fingerprint(p) for p in protected}
                row["protected_unchanged"] = row["protected_after"] == before
            except WholeDeadline:
                raise
            except Exception as error:
                row["protected_unchanged"] = False
                row["integrity_exception"] = str(error)
            row["status"] = "TERMINAL_PENDING_VALIDATION"
            self.save()
        try:
            if stage_error is not None:
                raise stage_error
            require(row["started"] and row["returncode"] == 0 and row["limit_reason"] is None,
                    "Stage failed: " + name)
            require(not row.get("cleanup_failed") and not row["process_group_members_after"],
                    "Stage process group not vacant")
            require(row["protected_unchanged"], "Stage input changed")
            require(not row.get("stdout_utf8_error") and not row.get("stderr_utf8_error"),
                    "Non-UTF8 stage output")
            if query:
                row["queries"] = parse_queries((row["stdout"] + row["stderr"]).encode(),
                                              [("axioms", symbol) for symbol in QUERY_NAMES])
            row["status"] = "PASS"
            self.save()
        except BaseException as error:
            row["status"] = "FAILED"
            row["validation_failure"] = type(error).__name__ + ":" + str(error)
            self.save()
            raise

    def public_blob(self, sha, path, expected):
        self.authority()
        require(re.fullmatch(r"[0-9a-f]{40}", sha) is not None, "Invalid blob identity")
        url = "https://api.github.com/repos/" + REPO + "/git/blobs/" + sha
        request = urllib.request.Request(url, headers={"User-Agent": "P196-Root949-Native3410"})
        with urllib.request.urlopen(request, timeout=20) as response:
            encoded = response.read(CHUNK + 1)
        require(len(encoded) <= CHUNK, "Blob JSON too large")
        value = unique_json(encoded)
        require(value["sha"] == sha and value["encoding"] == "base64", "Wrong blob response")
        raw = base64.b64decode("".join(value["content"].split()), validate=True)
        got = check(raw, expected, "Foundation source")
        write_exact(path, raw, 0o444)
        self.report["downloads"].append({"url": url, "decoded": got})
        self.save()

    def execute(self):
        self.authority()
        m = self.manifest
        source_root, objects = self.work / "sources", self.work / "objects"
        source_root.mkdir()
        objects.mkdir()
        rel = Path(*MODULE.split("."))
        source = source_root / rel.with_suffix(".lean")
        audit = source_root / "Native3410FullAudit.lean"
        for kind, path in (("source", source), ("audit", audit)):
            origin = m[kind + "_origin"]
            url = "https://raw.githubusercontent.com/" + REPO + "/" + origin["commit"] + "/" + origin["path"]
            self.download(url, path, m[kind])
            path.chmod(0o444)
            write_exact(self.evidence / (kind + ".lean"), path.read_bytes())
        require(re.findall(r"(?m)^import\s+(\S+)\s*$", source.read_text()) ==
                ["P196.Foundations.LychrelDigitSums"], "Changed source imports")
        require(re.findall(r"(?m)^import\s+(\S+)\s*$", audit.read_text()) == [MODULE],
                "Changed audit imports")
        require(len(re.findall(r"(?m)^example\s*$", audit.read_text())) == 2, "Changed complete audit")
        foundation = Path("P196/Foundations/LychrelDigitSums")
        lean_route, object_route = m["provider_routes"]
        require(lean_route["extension"] == "lean" and object_route["extension"] == "olean",
                "Wrong Foundation route order")
        provider_source = objects / foundation.with_suffix(".lean")
        provider_object = objects / foundation.with_suffix(".olean")
        self.public_blob(lean_route["expected"]["git_blob"], provider_source, lean_route["expected"])
        parts = []
        for part in object_route["transport"]["parts"]:
            destination = self.work / "parts" / (str(part["order"]) + ".b64")
            url = "https://raw.githubusercontent.com/" + REPO + "/" + part["commit"] + "/" + part["path"]
            expected = {"bytes": part["bytes"], "sha256": part["sha256"], "git_blob": part["git_blob_sha1"]}
            self.download(url, destination, expected)
            parts.append(destination.read_bytes())
        compressed = base64.b64decode(b"".join(b"".join(parts).split()), validate=True)
        with gzip.GzipFile(fileobj=io.BytesIO(compressed), mode="rb") as stream:
            raw = stream.read(object_route["expected"]["bytes"] + 1)
            require(stream.read(1) == b"", "Foundation decode exceeds pinned extent")
        check(raw, object_route["expected"], "Foundation object")
        write_exact(provider_object, raw, 0o444)
        self.report["provider"] = {"module": "P196.Foundations.LychrelDigitSums",
             "source": check(provider_source.read_bytes(), lean_route["expected"], "Foundation source"),
             "object": identity(raw), "restored_mode": 0o444, "compile_replay": 0,
             "route": object_route["transport"]}
        self.protected = [source, audit, provider_source, provider_object]
        self.input_pins = {str(p): fingerprint(p) for p in self.protected}
        standard_file = self.work / "STANDARD_LIBRARY_PINS.json"
        self.download(m["standard_url"], standard_file, m["standard"])
        write_exact(self.evidence / "STANDARD_LIBRARY_PINS.json", standard_file.read_bytes())
        toolchain, checker_root = self.work / "toolchain", self.work / "checker"
        toolchain.mkdir()
        checker_root.mkdir()
        archive = self.work / "lean-4.19.0-linux.tar.zst"
        self.download("https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst",
                      archive, {"bytes":343842845,"sha256":"6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"})
        env = self.environment(toolchain, objects)
        self.stage("setup01_unpack", ["/usr/bin/tar", "--zstd", "-xf", str(archive),
                   "--strip-components=1", "-C", str(toolchain)], self.work, env)
        lean = toolchain / "bin/lean"
        require(fingerprint(lean)["sha256"] == "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
                "Lean executable pin mismatch")


        checker_archive = self.work / "checker.tar.gz"
        self.download("https://codeload.github.com/leanprover/lean4checker/tar.gz/" + CHECKER_REF,
                      checker_archive, {"bytes":13846,"sha256":"232175865b9e207480425051373d50d68328aa21eeaf2c1b438f2bd686a1aa85"})
        with tarfile.open(checker_archive, "r:gz") as archive_in:
            for member in archive_in:
                parts = PurePosixPath(member.name).parts
                require(parts and parts[0] == "lean4checker-" + CHECKER_REF and
                        not PurePosixPath(member.name).is_absolute() and ".." not in parts,
                        "Invalid checker archive path")
                require(not member.issym() and not member.islnk() and
                        (member.isdir() or member.isfile()), "Unexpected checker member")
                if len(parts) == 1:
                    continue
                path = checker_root.joinpath(*parts[1:])
                if member.isdir():
                    path.mkdir(parents=True, exist_ok=True)
                else:
                    stream = archive_in.extractfile(member)
                    require(stream is not None, "Missing checker archive data")
                    with stream:
                        write_exact(path, stream.read(), member.mode & 0o777)
        require((checker_root / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.19.0",
                "Checker source uses different Lean")
        self.stage("setup02_checker_build", [str(toolchain / "bin/lake"), "build", "Lean4Checker", "lean4checker"],
                   checker_root, env, protected=self.protected)
        checker = checker_root / ".lake/build/bin/lean4checker"
        checker_identity = identity(checker.read_bytes())
        checker_mode = fingerprint(checker)["permissions"]
        self.report["checker_build_identity"] = {
            "source_commit": CHECKER_REF,
            "source_archive": identity(checker_archive.read_bytes()),
            "output": checker_identity, "permissions": checker_mode,
            "successful_build_stage": "setup02_checker_build",
            "historical_comparison_not_an_operative_pin": m["historical_checker_output"]}
        atomic_json(self.evidence / "CHECKER_BUILD_IDENTITY.json",
                    self.report["checker_build_identity"])
        self.save()
        policy = m["checker_build_policy"]
        require(policy["kind"] == "EXACT_OFFICIAL_SOURCE_BUILD_OBSERVED_OUTPUT",
                "Wrong checker build policy")
        require(policy["source_commit"] == CHECKER_REF and
                self.report["checker_build_identity"]["source_archive"]["sha256"] ==
                policy["source_archive_sha256"], "Checker source provenance mismatch")
        require(checker_identity["bytes"] > 0 and checker_mode == 0o755,
                "Checker object missing or wrong mode")
        checker_fixed = fingerprint(checker)
        require(checker_fixed["bytes"] == checker_identity["bytes"] and
                checker_fixed["sha256"] == checker_identity["sha256"] and
                checker_fixed["permissions"] == checker_mode,
                "Checker changed before fixed input binding")
        self.input_pins[str(checker)] = checker_fixed
        require(m["prior_controller_seconds"] + m["limits"]["whole_seconds"] <=
                m["cumulative_controller_cap_seconds"] + 1e-9,
                "Controller history would exceed cumulative budget")
        standards = unique_json(standard_file.read_bytes())["files"]
        require(len(standards) == 1471 and len({r["path"] for r in standards}) == 1471,
                "Wrong standard-library inventory")
        for row in standards:
            parts = PurePosixPath(row["path"])
            require(not parts.is_absolute() and ".." not in parts.parts, "Invalid standard path")
            path = toolchain / row["path"]
            got = fingerprint(path)
            require(got == {k: row[k] for k in ("bytes", "sha256", "permissions")}, "Changed standard library")
            self.runtime_records.append({"path": str(path), **got})
        for filename, size, sha in [
            ("libleanshared.so",153918616,"2ab605c74c78f9ba4431a7b5305a4b28a9071d8a826f223eb14fe5530f78e14d"),
            ("libleanshared_1.so",6120,"44bc5837306f8e24a5db0db56d56ca3114415bd65e3b107426d3c93e21d20098"),
            ("libInit_shared.so",6120,"44bc5837306f8e24a5db0db56d56ca3114415bd65e3b107426d3c93e21d20098")]:
            path = toolchain / "lib/lean" / filename
            got = fingerprint(path)
            require(got["bytes"] == size and got["sha256"] == sha, "Shared-library pin mismatch")
            self.runtime_records.append({"path": str(path), **got})
        self.runtime_records.extend({"path": str(p), **fingerprint(p)} for p in (lean, checker))
        require(self.runtime_records[-1]["bytes"] == checker_identity["bytes"] and
                self.runtime_records[-1]["sha256"] == checker_identity["sha256"],
                "Checker changed between build record and protected proof gate")
        self.protected.extend(Path(r["path"]) for r in self.runtime_records[-5:])
        self.report["runtime_input_count"] = len(self.runtime_records)
        self.report["official_checker_source_commit"] = CHECKER_REF
        self.report["checker_object"] = fingerprint(checker)
        atomic_json(self.evidence / "RUNTIME_BINDINGS.json", self.runtime_records)
        target, ilean = objects / rel.with_suffix(".olean"), objects / rel.with_suffix(".ilean")
        target.parent.mkdir(parents=True, exist_ok=True)
        strict = [str(lean), "-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true", "-DautoImplicit=false"]
        self.stage("proof01_compile", [*strict, "-o", str(target), "-i", str(ilean), str(rel.with_suffix(".lean"))],
                   source_root, env, proof=True, query=True, protected=self.protected)
        pin = fingerprint(target)
        self.report["compiled_object"] = pin
        self.compiled_target, self.compiled_pin = target, pin
        self.products = [target, ilean]
        self.stage("proof02_default_replay", [str(checker), MODULE], source_root, env,
                   proof=True, protected=[*self.protected, target])
        require(fingerprint(target) == pin, "Object changed after official replay")
        audit_object = objects / "ImportedAudits/Native3410FullAudit.olean"
        audit_object.parent.mkdir(parents=True, exist_ok=True)
        self.stage("proof03_full2_19_audit", [*strict, "-o", str(audit_object), "Native3410FullAudit.lean"],
                   source_root, env, proof=True, query=True, protected=[*self.protected, target])
        require(fingerprint(target) == pin, "Object changed after imported audit")
        self.products.append(audit_object)
        self.report["status"] = "THREEPASS_PENDING_FINAL_INTEGRITY"


    def minimal_failure(self, reason):
        """No product capture or integrity rehash after the absolute deadline."""
        cleanup_started = time.monotonic_ns()
        proc = self.current_process
        cleanup = {"pid": None, "members_after": None}
        if proc is not None:
            cleanup["pid"] = proc.pid
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            try:
                proc.wait(timeout=1)
            except subprocess.TimeoutExpired:
                cleanup["wait_timeout"] = True
            cleanup["members_after"] = proc_group_members(proc.pid)
        cleanup["seconds"] = (time.monotonic_ns() - cleanup_started) / 1e9
        previous = self.evidence / "RESULT.json"
        if previous.exists():
            os.replace(previous, self.evidence / "RESULT_BEFORE_FAILURE.json")
        stage_keys = ("name", "status", "started", "launch_state", "pid", "pgid",
                      "started_unix_ns", "ended_unix_ns", "elapsed_seconds",
                      "returncode", "limit_reason", "raw_log_paths", "cleanup_seconds",
                      "process_group_members_after", "cpu_seconds", "exception")
        minimal = {"schema": self.report["schema"], "status": reason,
          "native_acceptance": False, "module": MODULE, "github": self.report["github"],
          "task": self.report["task"], "source": self.manifest["source"],
          "audit": self.manifest["audit"], "limits": self.manifest["limits"],
          "elapsed_seconds": (time.monotonic_ns() - self.start_ns) / 1e9,
          "proof_invocations_started": self.report["proof_invocations_started"],
          "unknown_launches": self.report.get("unknown_launches", []),
          "provider_compile_replay": 0, "failure": self.report.get("failure"),
          "stages": [{k: row.get(k) for k in stage_keys} for row in self.report["stages"]],
          "heavy_finalization_skipped": True, "failure_cleanup": cleanup,
          "raw_evidence_directory": str(self.evidence),
          "previous_state": "RESULT_BEFORE_FAILURE.json"}
        self.report = minimal
        self.save()
        print("ROOT949_NATIVE3410_RESULT_BEGIN", flush=True)
        print(json.dumps(minimal, sort_keys=True), flush=True)
        print("ROOT949_NATIVE3410_RESULT_END", flush=True)

    def finalize(self):
        self.check_deadline()
        proc = getattr(self, "current_process", None)
        if proc is not None and proc.poll() is None:
            stop_group(proc.pid)
            proc.wait(timeout=3)
        errors = []
        for path, expected in self.input_pins.items():
            self.check_deadline()
            try:
                if fingerprint(Path(path)) != expected:
                    errors.append("source_or_provider:" + path)
            except WholeDeadline:
                raise
            except Exception as error:
                errors.append(str(error))
        if self.compiled_target is not None:
            try:
                if fingerprint(self.compiled_target) != self.compiled_pin:
                    errors.append("compiled_target_changed")
            except WholeDeadline:
                raise
            except Exception as error:
                errors.append(str(error))
        for row in self.runtime_records:
            self.check_deadline()
            try:
                got = fingerprint(Path(row["path"]))
                if got != {k: row[k] for k in ("bytes", "sha256", "permissions")}:
                    errors.append("runtime:" + row["path"])
            except WholeDeadline:
                raise
            except Exception as error:
                errors.append("runtime_read:" + str(error))
        for kind, name in (("source", "source.lean"), ("audit", "audit.lean")):
            path = self.evidence / name
            if path.exists():
                try:
                    check(path.read_bytes(), self.manifest[kind], kind)
                except WholeDeadline:
                    raise
                except Exception as error:
                    errors.append(str(error))
        self.report["final_integrity_errors"] = errors
        self.report["runtime_inputs_unchanged"] = bool(self.runtime_records) and not errors
        self.report["source_audit_unchanged"] = not errors
        paths = [
            self.work / "objects" / Path(*MODULE.split(".")).with_suffix(".olean"),
            self.work / "objects" / Path(*MODULE.split(".")).with_suffix(".ilean"),
            self.work / "objects/ImportedAudits/Native3410FullAudit.olean"]
        products = []
        for index, path in enumerate(paths):
            self.check_deadline()
            if path.exists():
                raw = path.read_bytes()
                product = {"relative_path": str(path.relative_to(self.work / "objects")),
                           **identity(raw), "permissions": path.stat().st_mode & 0o777}
                write_exact(self.evidence / "objects" / product["relative_path"], raw)
                if len(raw) <= 16 * CHUNK:
                    encoded = base64.b64encode(gzip.compress(raw, mtime=0)).decode("ascii")
                    carrier_name = "product" + str(index) + ".b64.txt"
                    write_exact(self.evidence / carrier_name, (encoded + "\n").encode())
                    product.update({"encoding": "base64-gzip", "encoded": encoded,
                                    "carrier": carrier_name,
                                    "carrier_identity": identity((encoded + "\n").encode())})
                else:
                    product["encoding"] = "ARTIFACT_ONLY"
                products.append(product)
        self.check_deadline()
        self.report["generated_products"] = products
        proof = [row for row in self.report["stages"] if row["proof"]]
        passed = (self.report["status"] == "THREEPASS_PENDING_FINAL_INTEGRITY" and
                  len(proof) == 3 and all(row["status"] == "PASS" for row in proof) and
                  len(self.runtime_records) == 1476 and not errors and self.remaining() > 0)
        self.report["native_acceptance"] = passed
        self.report["status"] = "PASS_THREE_GATES_FINAL_INTEGRITY" if passed else "FAILED_OR_INCOMPLETE"
        self.save()
        print("ROOT949_NATIVE3410_RESULT_BEGIN", flush=True)
        print(json.dumps(self.report, sort_keys=True), flush=True)
        print("ROOT949_NATIVE3410_RESULT_END", flush=True)

def parse_queries(raw, expected):
    text = raw.decode("utf-8", errors="strict")
    require("\x00" not in text, "NUL in Lean output")
    require(not re.search(r"(?m)^.*\b(?:error|warning):", text),
            "Unexpected Lean diagnostic in successful query stage")
    expected = [tuple(item) for item in expected]
    aliases = {}
    for _, full in expected:
        for alias in (full, full.rsplit(".", 1)[-1]):
            require(alias not in aliases or aliases[alias] == full, "Ambiguous expected query spelling")
            aliases[alias] = full
    def canonical(name):
        return aliases.get(name, name)
    events = []
    ax = re.compile(r"(?m)^'([A-Za-z0-9_.]+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$")
    for match in ax.finditer(text):
        values = [x.strip() for x in (match.group(2) or "").split(",") if x.strip()]
        require(set(values) <= ALLOWED_AXIOMS, "Unapproved axiom in actual output")
        events.append({"kind": "axioms", "name": canonical(match.group(1)),
                       "axioms": values, "start": match.start(), "end": match.end()})
    check_names = []
    for kind, full in expected:
        if kind == "check":
            check_names.extend((full, full.rsplit(".", 1)[-1]))
    if check_names:
        check = re.compile(r"(?m)^(" + "|".join(re.escape(x) for x in sorted(set(check_names), key=len, reverse=True)) + r")(?=\s|:|\()")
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
            require(":" in body and len(body) > len(row["name"].rsplit(".", 1)[-1]),
                    "Incomplete #check output")
            row["complete_type_output"] = body
    return {"status": "PASS_ALL_ORDERED_QUERIES", "events": events,
            "expected_output_count": len(expected),
            "raw_log_bytes": len(raw), "raw_log_sha256": sha_bytes(raw)}


def main():
    require(len(sys.argv) == 4, "Expected manifest, activation and fresh output root")
    manifest_path, activation_path, root = map(Path, sys.argv[1:])
    manifest_raw, activation_raw = manifest_path.read_bytes(), activation_path.read_bytes()
    manifest, activation = unique_json(manifest_raw), unique_json(activation_raw)
    check(Path(__file__).read_bytes(), activation["runner"], "Runner activation binding")
    check(manifest_raw, activation["manifest"], "Manifest activation binding")
    require(manifest["status"] == "PREPARED_REQUIRES_SEPARATE_ACTIVATION", "Wrong manifest status")
    require(activation["source"] == manifest["source"] and activation["audit"] == manifest["audit"],
            "Activation source/audit mismatch")
    require(activation["expected_proof_stages"] == 3, "Wrong proof stage count")
    run = Run(root.resolve(), manifest, activation)
    def deadline(_signum, _frame):
        run.deadline_fired = True
        raise WholeDeadline("Absolute whole controller deadline")
    signal.signal(signal.SIGALRM, deadline)
    try:
        run.check_deadline()
        signal.setitimer(signal.ITIMER_REAL, run.remaining())
        write_exact(run.evidence / "MANIFEST.json", manifest_raw)
        write_exact(run.evidence / "ACTIVATION.json", activation_raw)
        write_exact(run.evidence / "RUNNER.py", Path(__file__).read_bytes())
        try:
            run.execute()
        except WholeDeadline:
            raise
        except BaseException as error:
            run.report["failure_type"] = type(error).__name__
            run.report["failure"] = str(error)
            run.report["traceback"] = traceback.format_exc()
            run.report["status"] = "FAILED_DURING_EXECUTION"
            run.save()
        run.check_deadline()
        run.finalize()
    except WholeDeadline as error:
        run.report["failure"] = str(error)
        run.minimal_failure("ABSOLUTE_WHOLE_DEADLINE_REACHED")
    except BaseException as error:
        run.report["failure"] = type(error).__name__ + ":" + str(error)
        run.minimal_failure("FINALIZATION_FAILED")
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    return 0 if run.report["native_acceptance"] else 1

if __name__ == "__main__":
    sys.exit(main())

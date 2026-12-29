#!/usr/bin/env python3
"""Selective existing-route continuation; preparation has not run."""
import argparse
import datetime
import hashlib
import json
import os
import pathlib
import platform
import re
import resource
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request
EXPECTED_REPOSITORY = "taco-jpg/p196-algorithm"
EXPECTED_BRANCH = "research/serotine90-zero-gap-predecessor-20261224"
EXPECTED_MANIFEST = "38709d84987cf9df9804cd70ebc0d25bee95ab93"
EXPECTED_TARGET = ("P196.Direct196Nongrowth.Earlier000NeutralFlatSpatial",
                   "bcea600c185845e51859220601469846cf1edd91",
                   "41df0c0c518f3b76250bd18acec5bc10c38c4d38")
EXPECTED_DRIVER = "fc6315a812dd8905164073197ae289cf51a753ba"
EXPECTED_FOUNDATION = ("P196.Foundations.LychrelDigitSums",
                       "8a865176625283648a8a20dd2411ed77670eb0a2",
                       "63f80c5d3211e3835241337b7622593246519fb3")
EXPECTED_SUPPLEMENTAL = [
    ("P196.Direct196Nongrowth.Earlier000TenNineThirdScalar",
     "44485d7863d8f066b363706dcf39569b578d6478",
     "3f038391b6a671805e1650494c2c7c4031dd1f6f"),
    ("P196.Direct196Nongrowth.Earlier000NineFourthScalar",
     "614fd313d9ee8ef9744692255eb45f780f525844",
     "19e8fb037271e081ddb4a73f87d77271ccec1aa6"),
]
def now():
    value = time.time()
    return {"unix": value, "utc": datetime.datetime.fromtimestamp(
        value, datetime.timezone.utc).isoformat()}

def identity(data):
    return {
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob": hashlib.sha1(
            b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
    }

def file_identity(path):
    count = path.stat().st_size
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(count).encode() + b"\0")
    observed = 0
    with path.open("rb") as stream:
        while True:
            chunk = stream.read(1024 * 1024)
            if not chunk:
                break
            observed += len(chunk)
            sha.update(chunk)
            git.update(chunk)
    if observed != count:
        raise RuntimeError("File size changed during authentication: " + str(path))
    return {"bytes": count, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}

def require_identity(actual, pin, label):
    if actual["bytes"] != pin["bytes"] or actual["sha256"] != pin["sha256"]:
        raise RuntimeError("Byte identity mismatch: " + label)
    expected_git = pin.get("git_blob") or pin.get("computed_git_blob")
    if expected_git and actual["git_blob"] != expected_git:
        raise RuntimeError("Git blob mismatch: " + label)

def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n",
                    encoding="utf-8")

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        raise RuntimeError("Unexpected redirect from the fixed GitHub JSON API")

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--manifest", type=pathlib.Path, required=True)
    parser.add_argument("--donor", type=pathlib.Path, required=True)
    parser.add_argument("--blob-cache", type=pathlib.Path, required=True)
    parser.add_argument("--cache-index", type=pathlib.Path, required=True)
    parser.add_argument("--evidence", type=pathlib.Path, required=True)
    parser.add_argument("--execute", action="store_true")
    args = parser.parse_args()
    if not args.execute:
        raise SystemExit("Explicit Root scope adoption via --execute is required.")
    raw_manifest = args.manifest.read_bytes()
    if identity(raw_manifest)["git_blob"] != EXPECTED_MANIFEST:
        raise RuntimeError("Manifest is not the exact reviewed selection")
    M = json.loads(raw_manifest)
    if M["status"] != "NOT_EXECUTED_NOT_DEPLOYED":
        raise RuntimeError("Unexpected preparation status")
    if M["repository"] != EXPECTED_REPOSITORY or M["branch"] != EXPECTED_BRANCH:
        raise RuntimeError("Wrong repository or branch")
    target = M["target"]
    if (target["module"], target["source"]["git_blob"], target["audit"]["git_blob"]) != EXPECTED_TARGET:
        raise RuntimeError("Target source or complete audit differs")
    if len(M["providers"]) != 3:
        raise RuntimeError("Exactly three accepted recursive providers are authorized")
    provider = M["providers"][0]
    if (provider["module"], provider["source"]["git_blob"], provider["object"]["git_blob"]) != EXPECTED_FOUNDATION:
        raise RuntimeError("Foundation identity differs")
    supplemental = M["providers"][1:]
    if [(p["module"], p["source"]["git_blob"], p["object"]["git_blob"])
            for p in supplemental] != EXPECTED_SUPPLEMENTAL:
        raise RuntimeError("Supplemental accepted source/object identities differ")
    if (provider["imports"] != ["Std"]
            or supplemental[0]["imports"] != [provider["module"]]
            or supplemental[1]["imports"] != [supplemental[0]["module"]]
            or target["imports"] != [supplemental[1]["module"]]):
        raise RuntimeError("Recursive source import closure differs")
    if target["audit_imports"] != [target["module"]]:
        raise RuntimeError("Complete imported audit dependency differs")
    if M["driver"]["identity"]["git_blob"] != EXPECTED_DRIVER:
        raise RuntimeError("Existing three-gate driver differs")
    if M["limits"] != {"target_wall_seconds": 210, "target_cpu_seconds": 180,
                       "target_address_space_bytes": 8589934592,
                       "setup_wall_seconds": 900, "api_timeout_seconds": 60}:
        raise RuntimeError("Original resource limits differ")
    if M["allowed_axioms"] != ["propext", "Classical.choice", "Quot.sound"]:
        raise RuntimeError("Allowed axiom set differs")
    if M["donor"]["run_id"] != 52501904599 or M["donor"]["artifact"]["id"] != 18135378743:
        raise RuntimeError("Wrong original hosted donor")
    if platform.system() != M["platform"]["system"] or platform.machine() != M["platform"]["machine"]:
        raise RuntimeError("Donor-compatible Linux x86_64 is required")
    actual_ref = os.environ.get("GITHUB_REF")
    if actual_ref != "refs/heads/" + EXPECTED_BRANCH or os.environ.get("GITHUB_REPOSITORY") != EXPECTED_REPOSITORY:
        raise RuntimeError("Wrong workflow repository or research branch")
    source_commit = os.environ.get("GITHUB_SHA", "")
    if not re.fullmatch(r"[0-9a-f]{40}", source_commit):
        raise RuntimeError("Missing exact workflow source commit")
    token = os.environ.get("P196_BLOB_TOKEN", "")
    if not token:
        raise RuntimeError("The scoped GitHub token is absent")
    donor = args.donor.resolve(strict=True)
    out = args.evidence.resolve()
    out.mkdir(parents=True, exist_ok=False)
    src = out / "setup"
    for path in (src, out / "logs", out / "api", out / "runtime", out / "frozen-cache",
                 out / "prior-run", out / "context" / "lib", out / "context" / "sources"):
        path.mkdir(parents=True, exist_ok=True)
    (src / "lean-toolchain").write_text(M["toolchain"] + "\n", encoding="utf-8")
    (out / "Manifest.json").write_bytes(raw_manifest)
    env = {key: value for key, value in os.environ.items()
           if "TOKEN" not in key and key not in ("LEAN_PATH", "LEAN_SYSROOT")}
    env.update(ELAN_TOOLCHAIN=M["toolchain"], LEAN_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")
    result = {
        "schema": "p196.neutral-flat-spatial-hosted-result.v1", "status": "STARTED_NOT_VERIFIED",
        "source_commit": source_commit, "source_ref": actual_ref,
        "run_id": os.environ.get("GITHUB_RUN_ID"), "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "started_at": now(), "manifest": identity(raw_manifest), "donor": M["donor"],
        "previous_local_attempt": M["previous_local_attempt"], "modules": [], "native_stages": [],
        "accepted_provider_rebuilds": 0, "accepted_provider_replays": 0, "checker_rebuilds": 0,
        "native_retries": 0, "branch_mutations": 0, "ref_mutations": 0, "api_writes": 0
    }
    receipts = []
    api_sequence = 0
    protected = []
    cached_blob_entries = {}
    cached_blob_bytes = {}
    write_json(out / "RESULT.json", result)

    def persist():
        write_json(out / "RESULT.json", result)
        write_json(out / "STAGES.json", receipts)

    def api_json(method, suffix, label, payload=None):
        nonlocal api_sequence
        if method != "GET" or payload is not None or not re.fullmatch(
                r"/actions/artifacts/[0-9]+", suffix):
            raise RuntimeError("Only read-only Actions artifact metadata is authorized")
        api_sequence += 1
        prefix = out / "api" / ("%03d-%s" % (api_sequence, label))
        body = None if payload is None else json.dumps(payload).encode("utf-8")
        observation = {"method": method, "route": suffix, "started_at": now(),
                       "automatic_retries": 0}
        if body is not None:
            observation["request_bytes"] = len(body)
            observation["request_sha256"] = hashlib.sha256(body).hexdigest()
        write_json(prefix.with_suffix(".started.json"), observation)
        request = urllib.request.Request(
            "https://api.github.com/repos/" + EXPECTED_REPOSITORY + suffix,
            data=body, method=method,
            headers={"Authorization": "Bearer " + token,
                     "Accept": "application/vnd.github+json",
                     "X-GitHub-Api-Version": "2022-11-28",
                     "Content-Type": "application/json"})
        response_body = b""
        response_status = None
        try:
            with urllib.request.build_opener(NoRedirect).open(
                    request, timeout=M["limits"]["api_timeout_seconds"]) as response:
                response_status = response.status
                response_body = response.read()
            decoded = json.loads(response_body)
            if response_status != 200:
                raise RuntimeError("Unexpected GitHub JSON API status")
            return decoded
        except urllib.error.HTTPError as error:
            response_status = error.code
            response_body = error.read()
            observation["failure"] = "HTTP " + str(error.code)
            raise
        except BaseException as error:
            observation["failure"] = type(error).__name__ + ": " + str(error)
            raise
        finally:
            prefix.with_suffix(".response.json").write_bytes(response_body)
            observation.update(finished_at=now(), status=response_status,
                               response=identity(response_body))
            write_json(prefix.with_suffix(".json"), observation)

    def get_blob(pin, label):
        """Return exact authenticated UTF8 cache bytes; never use a network route."""
        key = pin["git_blob"]
        if key not in cached_blob_entries or label not in cached_blob_entries[key]["labels"]:
            raise RuntimeError("Unlisted checked-in blob input: " + label)
        data = cached_blob_bytes[key]
        require_identity(identity(data), pin, "checked-in cache " + label)
        return data


    def artifact_file(relative):
        path = donor / relative
        resolved = path.resolve(strict=True)
        if not resolved.is_relative_to(donor) or path.is_symlink() or not path.is_file():
            raise RuntimeError("Invalid artifact file: " + relative)
        return path

    def unchanged():
        for path, pin in protected:
            require_identity(file_identity(path), pin, str(path))

    def command(stage, argv, target=False, override=None):
        stage_env = env.copy()
        if override:
            stage_env.update(override)
        wall = M["limits"]["target_wall_seconds"] if target else M["limits"]["setup_wall_seconds"]
        record = {"stage": stage, "command": list(map(str, argv)), "cwd": str(src),
                  "started_at": now(), "wall_limit_seconds": wall,
                  "target_stage": target, "automatic_retries": 0}
        write_json(out / "logs" / (stage + ".started.json"), record)
        log_path = out / "logs" / (stage + ".log")
        started = time.monotonic()
        before = resource.getrusage(resource.RUSAGE_CHILDREN)
        process = None
        timed_out = False
        def limits():
            cpu = M["limits"]["target_cpu_seconds"]
            resource.setrlimit(resource.RLIMIT_CPU, (cpu, cpu))
            space = M["limits"]["target_address_space_bytes"]
            resource.setrlimit(resource.RLIMIT_AS, (space, space))
        try:
            # Direct file capture preserves partial output during an interruption.
            with log_path.open("wb") as stream:
                process = subprocess.Popen(
                    list(map(str, argv)), cwd=src, env=stage_env,
                    stdout=stream, stderr=subprocess.STDOUT, start_new_session=True,
                    preexec_fn=limits if target else None)
                try:
                    process.wait(timeout=wall)
                except subprocess.TimeoutExpired:
                    timed_out = True
                    os.killpg(process.pid, signal.SIGTERM)
                    try:
                        process.wait(timeout=3)
                    except subprocess.TimeoutExpired:
                        os.killpg(process.pid, signal.SIGKILL)
                        process.wait()
            if process.returncode != 0 or timed_out:
                raise RuntimeError("First stage failure: " + stage)
            return log_path.read_bytes()
        except BaseException as error:
            if process is not None and process.poll() is None:
                os.killpg(process.pid, signal.SIGTERM)
                try:
                    process.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    os.killpg(process.pid, signal.SIGKILL)
                    process.wait()
            record["failure"] = type(error).__name__ + ": " + str(error)
            raise
        finally:
            after = resource.getrusage(resource.RUSAGE_CHILDREN)
            record.update(returncode=None if process is None else process.returncode,
                          timeout=timed_out, finished_at=now(),
                          elapsed_seconds=time.monotonic() - started,
                          child_user_seconds=after.ru_utime - before.ru_utime,
                          child_system_seconds=after.ru_stime - before.ru_stime,
                          cumulative_child_maxrss_kib=after.ru_maxrss,
                          log=file_identity(log_path) if log_path.exists() else None)
            receipts.append(record)
            write_json(out / "logs" / (stage + ".json"), record)
            if target:
                result["native_stages"].append(record)
            persist()
            print("P196_STAGE_RECEIPT " + json.dumps(record, sort_keys=True), flush=True)
            if log_path.exists() and (target or record.get("failure")):
                print(log_path.read_text(encoding="utf-8", errors="replace"), flush=True)

    try:
        raw_cache_index = args.cache_index.read_bytes()
        require_identity(identity(raw_cache_index), M["input_cache"]["index"], "frozen cache index")
        cache_index = json.loads(raw_cache_index)
        required_inputs = [
            (target["source"], "NeutralFlatSpatial-source"),
            (target["audit"], "NeutralFlatSpatial-audit"),
            (M["driver"]["identity"], "existing-three-gate-driver"),
            (M["donor"]["original_result"], "original-main14-result"),
        ]
        for extra in supplemental:
            required_inputs.append((extra["source"], "accepted-source:" + extra["module"]))
            if "audit" in extra:
                required_inputs.append((extra["audit"], "accepted-audit:" + extra["module"]))
        expected_entries = [dict(pin, labels=[label], path=pin["git_blob"] + ".txt")
                            for pin, label in required_inputs]
        if cache_index != {"schema": "p196.neutral-flat-spatial-hosted-cache.v1",
                           "entries": expected_entries} or len(expected_entries) != 7:
            raise RuntimeError("Exact seven-file cache roster differs")
        cache_root = args.blob_cache.resolve(strict=True)
        for entry in expected_entries:
            path = cache_root / entry["path"]
            resolved = path.resolve(strict=True)
            if path.is_symlink() or not resolved.is_relative_to(cache_root) or not path.is_file():
                raise RuntimeError("Invalid checked-in cache member")
            data = path.read_bytes()
            require_identity(identity(data), entry, entry["labels"][0])
            data.decode("utf-8")
            cached_blob_entries[entry["git_blob"]] = entry
            cached_blob_bytes[entry["git_blob"]] = data
            dest = out / "frozen-cache" / entry["path"]
            dest.write_bytes(data)
            protected.append((dest, entry))
        (out / "BlobCacheIndex.json").write_bytes(raw_cache_index)
        protected.extend([(out / "Manifest.json", identity(raw_manifest)),
                          (out / "BlobCacheIndex.json", M["input_cache"]["index"])])
        artifact = api_json("GET", "/actions/artifacts/18135378743", "original-donor")
        for key in ("id", "name", "size_in_bytes", "digest"):
            if artifact[key] != M["donor"]["artifact"][key]:
                raise RuntimeError("Original artifact metadata differs: " + key)
        if artifact["expired"] is not False:
            raise RuntimeError("Original artifact is expired")
        if artifact["workflow_run"]["id"] != M["donor"]["run_id"] or artifact["workflow_run"]["head_sha"] != M["donor"]["source_commit"]:
            raise RuntimeError("Artifact source-run identity differs")
        result["artifact_metadata"] = artifact
        original = get_blob(M["donor"]["original_result"], "original-main14-result")
        donor_result = artifact_file("RESULT.json").read_bytes()
        require_identity(identity(donor_result), M["donor"]["original_result"], "original artifact RESULT")
        if donor_result != original:
            raise RuntimeError("Artifact RESULT differs from published exact original")
        (out / "prior-run" / "RESULT.json").write_bytes(original)
        protected.append((out / "prior-run" / "RESULT.json", M["donor"]["original_result"]))
        prior = json.loads(original)
        if int(prior["run_id"]) != M["donor"]["run_id"] or prior["source_commit"] != M["donor"]["source_commit"]:
            raise RuntimeError("Original RESULT source identity differs")
        if prior["status"] != M["donor"]["original_result_status"]:
            raise RuntimeError("Original donor status differs")
        rows = [x for x in prior["accepted_providers"] if x["module"] == provider["module"]]
        if rows != [provider["accepted_receipt"]] or rows[0]["recompiled"] is not False or rows[0]["replayed"] is not False:
            raise RuntimeError("Original accepted Foundation receipt differs")
        sums_raw = artifact_file("SHA256SUMS.json").read_bytes()
        original_sums = json.loads(sums_raw)
        (out / "prior-run" / "SHA256SUMS.json").write_bytes(sums_raw)
        result["original_checksums_identity"] = identity(sums_raw)
        result["original_result"] = identity(original)
        restored = {"module": provider["module"], "imports": provider["imports"],
                    "members": {}, "recompiled": False, "replayed": False}
        for kind in ("source", "object", "trace"):
            pin = provider[kind]
            path = artifact_file(pin["artifact_path"])
            actual = file_identity(path)
            require_identity(actual, pin, "Foundation " + kind)
            require_identity(actual, rows[0][kind], "original accepted Foundation " + kind)
            require_identity(actual, original_sums[pin["artifact_path"]], "original checksum " + kind)
            root_name = {"source": "sources", "object": "lib", "trace": "traces"}[kind]
            suffix = {"source": ".lean", "object": ".olean", "trace": ".trace"}[kind]
            dest = out / "context" / root_name / pathlib.Path(*provider["module"].split(".")).with_suffix(suffix)
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, dest)
            require_identity(file_identity(dest), pin, "restored Foundation " + kind)
            dest.chmod(0o444)
            protected.append((dest, pin))
            restored["members"][kind] = {"context_path": str(dest), "identity": actual,
                                         "original_artifact_path": pin["artifact_path"]}
        observed_imports = re.findall(r"^import ([^\n]+)$",
                                      pathlib.Path(restored["members"]["source"]["context_path"]).read_text(encoding="utf-8"),
                                      re.MULTILINE)
        if observed_imports != ["Std"]:
            raise RuntimeError("Foundation recursive import closure differs")
        trace_key = hashlib.sha256(M["toolchain"].encode())
        for kind in ("object", "trace"):
            with pathlib.Path(restored["members"][kind]["context_path"]).open("rb") as stream:
                for chunk in iter(lambda: stream.read(1024 * 1024), b""):
                    trace_key.update(chunk)
        if trace_key.hexdigest() != provider["object_trace_key"]:
            raise RuntimeError("Accepted toolchain/object/trace key differs")
        result["restored_provider"] = restored
        restored_providers = [restored]
        for extra in supplemental:
            accepted_rows = [x for x in prior["accepted_providers"]
                             if x["module"] == extra["module"]]
            if (accepted_rows != [extra["accepted_receipt"]]
                    or accepted_rows[0]["recompiled"] is not False
                    or accepted_rows[0]["replayed"] is not False):
                raise RuntimeError("Original supplemental accepted receipt differs")
            accepted = accepted_rows[0]
            kinds = ["source", "object"] + (["audit"] if "audit" in extra else [])
            if set(k for k in accepted if k in ("source", "object", "audit", "trace")) != set(kinds):
                raise RuntimeError("Available supplemental receipt members differ")
            restored_extra = {"module": extra["module"], "imports": extra["imports"],
                              "members": {}, "recompiled": False, "replayed": False}
            for kind in kinds:
                pin = extra[kind]
                root_name = {"source": "sources", "object": "lib", "audit": "audits"}[kind]
                suffix = {"source": ".lean", "object": ".olean", "audit": ".lean"}[kind]
                dest = out / "context" / root_name / pathlib.Path(*extra["module"].split(".")).with_suffix(suffix)
                dest.parent.mkdir(parents=True, exist_ok=True)
                if dest.exists():
                    raise RuntimeError("Refusing to overwrite a restored provider member")
                if kind == "object":
                    path = artifact_file(pin["artifact_path"])
                    actual = file_identity(path)
                    require_identity(actual, pin, "supplemental object " + extra["module"])
                    require_identity(actual, accepted[kind], "original supplemental object")
                    require_identity(actual, original_sums[pin["artifact_path"]], "original supplemental object checksum")
                    shutil.copyfile(path, dest)
                    locator = {"original_artifact_path": pin["artifact_path"]}
                else:
                    data = get_blob(pin, "accepted-" + kind + ":" + extra["module"])
                    actual = identity(data)
                    require_identity(actual, accepted[kind], "original supplemental " + kind)
                    dest.write_bytes(data)
                    locator = {"original_cached_git_blob": pin["git_blob"]}
                require_identity(file_identity(dest), pin, "restored supplemental " + kind)
                dest.chmod(0o444)
                protected.append((dest, pin))
                restored_extra["members"][kind] = dict(
                    locator, context_path=str(dest), identity=actual)
            extra_imports = re.findall(
                r"^import ([^\n]+)$",
                pathlib.Path(restored_extra["members"]["source"]["context_path"]).read_text(encoding="utf-8"),
                re.MULTILINE)
            if extra_imports != extra["imports"]:
                raise RuntimeError("Restored supplemental source imports differ")
            restored_providers.append(restored_extra)
        result["restored_providers"] = restored_providers
        checker_pin = M["checker"]["executable"]
        require_identity(prior["checker"]["executable"], checker_pin, "original checker receipt")
        if prior["checker"]["source_commit"] != M["checker"]["source_commit"]:
            raise RuntimeError("Official checker source commit differs")
        executable = out / "runtime" / "lean4checker"
        checker_input = artifact_file(M["checker"]["artifact_path"])
        require_identity(file_identity(checker_input), checker_pin, "accepted checker")
        require_identity(file_identity(checker_input), original_sums[M["checker"]["artifact_path"]], "checker original checksum")
        shutil.copyfile(checker_input, executable)
        executable.chmod(0o755)
        require_identity(file_identity(executable), checker_pin, "copied official checker")
        protected.append((executable, checker_pin))
        checker_source = artifact_file(M["checker"]["source_artifact_path"])
        require_identity(file_identity(checker_source), M["checker"]["source_main"], "official checker source")
        require_identity(file_identity(checker_source), original_sums[M["checker"]["source_artifact_path"]], "checker source checksum")
        shutil.copyfile(checker_source, out / "runtime" / "Main.lean")
        protected.append((out / "runtime" / "Main.lean", M["checker"]["source_main"]))
        result["checker"] = dict(M["checker"], copied_executable=file_identity(executable), recompiled=False)
        source_bytes = get_blob(target["source"], "NeutralFlatSpatial-source")
        audit_bytes = get_blob(target["audit"], "NeutralFlatSpatial-audit")
        if re.findall(r"^import ([^\n]+)$", source_bytes.decode(), re.MULTILINE) != target["imports"]:
            raise RuntimeError("Selected target imports differ")
        if re.findall(r"^import ([^\n]+)$", audit_bytes.decode(), re.MULTILINE) != target["audit_imports"]:
            raise RuntimeError("Selected full audit import differs")
        driver_bytes = get_blob(M["driver"]["identity"], "existing-three-gate-driver")
        driver_path = out / "runtime" / "RunNewModule.py"
        driver_path.write_bytes(driver_bytes)
        require_identity(file_identity(driver_path), M["driver"]["identity"], "unchanged existing driver")
        protected.append((driver_path, M["driver"]["identity"]))
        unchanged()
        command("install-pinned-toolchain", ["elan", "toolchain", "install", M["toolchain"]])
        version = command("lean-version", ["lean", "--version"]).decode().strip()
        if version != M["lean_version_exact"]:
            raise RuntimeError("Exact Lean runtime version differs")
        sysroot = command("lean-prefix", ["lean", "--print-prefix"]).decode().strip()
        runtime = {"lean_executable": pathlib.Path(sysroot) / "bin" / "lean",
                   "Std_object": pathlib.Path(sysroot) / "lib" / "lean" / "Std.olean"}
        for name, path in runtime.items():
            require_identity(file_identity(path), M["runtime_pins"][name], "original runtime " + name)
            protected.append((path, M["runtime_pins"][name]))
        result["runtime_observed"] = {name: file_identity(path) for name, path in runtime.items()}
        result["lean_version"] = version
        context = {
            "schema": "p196.neutral-flat-spatial-authenticated-context.v1",
            "status": "AUTHENTICATED_ACCEPTED_PROVIDER_RESTORATION",
            "LEAN_PATH": str(out / "context" / "lib"), "provider_count": 3,
            "providers": restored_providers, "donor": M["donor"],
            "accepted_rebuilds": 0, "accepted_replays": 0
        }
        context_path = out / "context" / "RESTORED_PROVIDERS.json"
        write_json(context_path, context)
        context_pin = file_identity(context_path)
        protected.append((context_path, context_pin))
        plan = {
            "schema": "p196.new-module-plan.v1", "module": target["module"],
            "source": {"path": str(out / "frozen-cache" / (target["source"]["git_blob"] + ".txt")),
                       "identity": target["source"]},
            "audit": {"path": str(out / "frozen-cache" / (target["audit"]["git_blob"] + ".txt")),
                      "identity": target["audit"]},
            "imports": target["imports"], "endpoints": target["axiom_endpoints"],
            "lean_root": sysroot, "checker": str(executable),
            "runtime": {"lean": M["runtime_pins"]["lean_executable"], "checker": checker_pin},
            "context_receipt": str(context_path), "context_pin": context_pin,
            "accepted_new_modules": [], "source_commit": source_commit,
            "attempt": "hosted-neutral-flat-spatial-" + str(os.environ.get("GITHUB_RUN_ID")) + "-" + str(os.environ.get("GITHUB_RUN_ATTEMPT"))
        }
        plan_path = out / "PLAN.json"
        write_json(plan_path, plan)
        protected.append((plan_path, file_identity(plan_path)))
        result["context"] = context_pin
        result["plan"] = file_identity(plan_path)
        result["existing_driver"] = file_identity(driver_path)
        persist()
        native_out = out / "native"
        try:
            command("existing-three-gate-driver",
                    [sys.executable, driver_path, "--plan", plan_path, "--out", native_out])
        finally:
            child_path = native_out / "RESULT.json"
            if child_path.is_file():
                child_raw = child_path.read_bytes()
                child = json.loads(child_raw)
                result["original_native_result"] = {"path": str(child_path), "identity": identity(child_raw)}
                result["native_stages"] = child.get("stages", [])
                result["new_module_status"] = child.get("status")
                persist()
        child_raw = (native_out / "RESULT.json").read_bytes()
        child = json.loads(child_raw)
        if child.get("status") != "PASS" or child.get("module") != target["module"]:
            raise RuntimeError("The original three-gate driver did not accept the selected new module")
        if [x["stage"] for x in child["stages"]] != ["compile", "official-replay", "imported-full-audit"]:
            raise RuntimeError("New module gate sequence differs")
        if any(x["returncode"] != 0 or x.get("timeout") for x in child["stages"]):
            raise RuntimeError("A required native stage failed")
        for name, expected in (("source", target["source"]), ("audit", target["audit"])):
            require_identity(child[name]["identity"], expected, "new accepted " + name)
            require_identity(file_identity(pathlib.Path(child[name]["path"])), expected, "new raw " + name)
        obj_pin = child["object"]["identity"]
        if obj_pin["bytes"] <= 0:
            raise RuntimeError("No nonempty accepted object")
        require_identity(file_identity(pathlib.Path(child["object"]["path"])), obj_pin, "same accepted new object")
        if set(child["observed_axioms"]) != set(target["axiom_endpoints"]):
            raise RuntimeError("Accepted endpoint set differs")
        if any(not set(a).issubset(set(M["allowed_axioms"])) for a in child["observed_axioms"].values()):
            raise RuntimeError("Accepted axiom set differs")
        unchanged()
        result["modules"] = [child]
        result["status"] = "PASS_NEUTRAL_FLAT_SPATIAL"
        result["conjecture_status"] = "P196 remains unresolved."
    except BaseException as error:
        result["status"] = "FAILED_OR_INTERRUPTED"
        result["failure"] = {"type": type(error).__name__, "message": str(error), "observed_at": now(),
                             "automatic_retry": False}
        raise
    finally:
        result["finished_at"] = now()
        persist()
        sums = {}
        for path in sorted(out.rglob("*")):
            if path.is_file() and path != out / "SHA256SUMS.json":
                sums[str(path.relative_to(out))] = file_identity(path)
        write_json(out / "SHA256SUMS.json", sums)
        print("P196_SELECTIVE_RESULT " + json.dumps({"status": result["status"],
              "native_stages": len(result["native_stages"]), "accepted_modules": len(result["modules"])},
              sort_keys=True), flush=True)

if __name__ == "__main__":
    main()

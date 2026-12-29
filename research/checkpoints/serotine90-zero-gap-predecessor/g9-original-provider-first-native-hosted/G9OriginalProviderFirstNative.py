#!/usr/bin/env python3
"""Selective existing-route continuation; preparation has not run."""
import argparse
import base64
import gzip
import io
import zipfile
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
EXPECTED_MANIFEST = "65e0cf7d6dee1cb48ca52d51ce1461169df9045a"
EXPECTED_TARGETS = [["P196.Direct196Nongrowth.Earlier000OutputNineFourthPorts","a3ebff8252312f11816e82f01979ee93423e3056","0834731881ac0b7a6d4da48aa40a20ad534b379e"],["P196.Direct196Nongrowth.Earlier000NeutralFlatExitStates","ca17120a9b04f07c9340a94f415943398ffc1f72","eedc6d9bb613124a3411dfbab1e4e5288a2459ff"],["P196.Direct196Nongrowth.Earlier000NineFollowingFourth","053cc68cae3ce5c2a8983735e1acd447167a59d8","72e6a3165404f18b5224ed1248de1091c35563c5"],["P196.Direct196Nongrowth.TerminalNineGlobalFifth","f88d6977c84da35b83e963b03c1b3c271f51d9ea","2116cdc39ac3f1a5c90bdcf1099be85a80530d73"]]
EXPECTED_DRIVER = "fc6315a812dd8905164073197ae289cf51a753ba"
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
    targets = M["targets"]
    if [[t["module"], t["source"]["git_blob"], t["audit"]["git_blob"]] for t in targets] != EXPECTED_TARGETS:
        raise RuntimeError("Exact four G9 selections differ")
    providers = M["providers"]
    supplemental = M["supplemental_providers"]
    if len(providers) != 9 or len(supplemental) != 2:
        raise RuntimeError("Exact accepted dependency closure differs")
    if len({p["module"] for p in providers + supplemental}) != 11:
        raise RuntimeError("Duplicate accepted provider")
    for target in targets:
        if target["audit_imports"] != [target["module"]]:
            raise RuntimeError("Complete target audit imports differ")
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
        "schema": "p196.g9-original-provider-first-native-hosted-result.v1", "status": "STARTED_NOT_VERIFIED",
        "source_commit": source_commit, "source_ref": actual_ref,
        "run_id": os.environ.get("GITHUB_RUN_ID"), "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "started_at": now(), "manifest": identity(raw_manifest), "donor": M["donor"],
        "previous_native_calls": 0, "modules": [], "native_stages": [],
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
        required_inputs = []
        for target in targets:
            required_inputs.extend([(target["source"], target["module"] + ":source"),
                                    (target["audit"], target["module"] + ":audit")])
        for provider in providers:
            required_inputs.append((provider["source"], "accepted-source:" + provider["module"]))
            if "audit" in provider:
                required_inputs.append((provider["audit"], "accepted-audit:" + provider["module"]))
        for provider in supplemental:
            for kind in ("source", "audit", "receipt"):
                required_inputs.append((provider[kind], "accepted-" + kind + ":" + provider["module"]))
            if "transport" in provider:
                required_inputs.append((provider["transport"], "accepted-transport:" + provider["module"]))
            else:
                required_inputs.extend([(provider["carrier"], "accepted-carrier:" + provider["module"]),
                                        (provider["archive_manifest"], "accepted-archive-manifest:" + provider["module"])])
                for i, part in enumerate(provider["parts"]):
                    required_inputs.append((part, "accepted-part:" + provider["module"] + ":" + str(i)))
        required_inputs.extend([(M["driver"]["identity"], "existing-three-gate-driver"),
                                (M["donor"]["original_result"], "original-donor-result")])
        expected_entries = [dict(pin, labels=[label], path=pin["git_blob"] + ".txt")
                            for pin, label in required_inputs]
        if cache_index != {"schema": "p196.g9-original-provider-first-native-cache.v1",
                           "entries": expected_entries} or len(expected_entries) != 38:
            raise RuntimeError("Exact38-file cache roster differs")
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
        original = get_blob(M["donor"]["original_result"], "original-donor-result")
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
        sums_raw = artifact_file("SHA256SUMS.json").read_bytes()
        original_sums = json.loads(sums_raw)
        (out / "prior-run" / "SHA256SUMS.json").write_bytes(sums_raw)
        result["original_checksums_identity"] = identity(sums_raw)
        result["original_result"] = identity(original)
        restored_providers = []
        provider_names = {p["module"] for p in providers + supplemental}
        def restore_members(provider, members, provenance):
            restored = {"module": provider["module"], "imports": provider["imports"],
                        "members": {}, "recompiled": False, "replayed": False,
                        "provenance": provenance}
            for kind, data in members.items():
                require_identity(identity(data), provider[kind], "accepted member " + provider["module"] + ":" + kind)
                root_name = {"source": "sources", "object": "lib", "audit": "audits", "trace": "traces"}[kind]
                suffix = {"source": ".lean", "object": ".olean", "audit": ".lean", "trace": ".trace"}[kind]
                dest = out / "context" / root_name / pathlib.Path(*provider["module"].split(".")).with_suffix(suffix)
                dest.parent.mkdir(parents=True, exist_ok=True)
                if dest.exists():
                    raise RuntimeError("Duplicate restored provider member")
                dest.write_bytes(data)
                require_identity(file_identity(dest), provider[kind], "restored original provider")
                dest.chmod(0o444)
                protected.append((dest, provider[kind]))
                restored["members"][kind] = {"context_path": str(dest), "identity": identity(data)}
            imports = re.findall(r"^import ([^\n]+)$", members["source"].decode("utf-8"), re.MULTILINE)
            if imports != provider["imports"]:
                raise RuntimeError("Accepted source imports differ")
            if any(name not in provider_names | {"Std", "Lean"} for name in imports):
                raise RuntimeError("Accepted recursive closure is incomplete")
            return restored

        for provider in providers:
            matches = [x for x in prior["accepted_providers"] if x["module"] == provider["module"]]
            if matches != [provider["accepted_receipt"]]:
                raise RuntimeError("Original accepted provider row differs")
            accepted = matches[0]
            if accepted["recompiled"] is not False or accepted["replayed"] is not False:
                raise RuntimeError("Unexpected original provider restoration flags")
            members = {}
            for kind in ("source", "object", "audit", "trace"):
                if kind not in provider:
                    continue
                pin = provider[kind]
                require_identity(pin, accepted[kind], "original receipt " + kind)
                if kind in ("object", "trace"):
                    path = artifact_file(pin["artifact_path"])
                    require_identity(file_identity(path), pin, "original artifact provider " + kind)
                    require_identity(file_identity(path), original_sums[pin["artifact_path"]], "original artifact checksum")
                    members[kind] = path.read_bytes()
                else:
                    members[kind] = get_blob(pin, "accepted-" + kind + ":" + provider["module"])
            if "trace" in members:
                h = hashlib.sha256(M["toolchain"].encode())
                h.update(members["object"])
                h.update(members["trace"])
                if h.hexdigest() != provider["object_trace_key"]:
                    raise RuntimeError("Original Foundation object/trace key differs")
            restored_providers.append(restore_members(provider, members, "original-main64-artifact"))
        for provider in supplemental:
            raw_receipt = get_blob(provider["receipt"], "accepted-receipt:" + provider["module"])
            receipt = json.loads(raw_receipt)
            if receipt != provider["accepted_receipt"] or receipt.get("status") != "PASS":
                raise RuntimeError("Original supplemental acceptance receipt differs")
            if receipt["module"] != provider["module"]:
                raise RuntimeError("Original supplemental module differs")
            if [x["stage"] for x in receipt["stages"]] != ["compile", "official-replay", "imported-full-audit"]:
                raise RuntimeError("Original supplemental gate roster differs")
            if any(x["returncode"] != 0 or x.get("timeout") for x in receipt["stages"]):
                raise RuntimeError("Original supplemental has no complete acceptance")
            if any(not set(v).issubset(set(M["allowed_axioms"])) for v in receipt["observed_axioms"].values()):
                raise RuntimeError("Original supplemental axiom set differs")
            for kind in ("source", "audit", "object"):
                require_identity(provider[kind], receipt[kind]["identity"], "original supplemental " + kind)
            members = {kind: get_blob(provider[kind], "accepted-" + kind + ":" + provider["module"])
                       for kind in ("source", "audit")}
            if provider["restoration"] == "cp523-exact-original-zip-member":
                descriptor = json.loads(get_blob(provider["carrier"], "accepted-carrier:" + provider["module"]))
                if descriptor["archive"] != provider["archive"] or descriptor["parts"] != provider["parts"]:
                    raise RuntimeError("Original carrier descriptor differs")
                if [x["order"] for x in provider["parts"]] != list(range(len(provider["parts"]))):
                    raise RuntimeError("Original carrier part order differs")
                parts = [get_blob(part, "accepted-part:" + provider["module"] + ":" + str(i))
                         for i, part in enumerate(provider["parts"])]
                archive = base64.b64decode(b"".join(parts), validate=True)
                require_identity(identity(archive), provider["archive"], "original complete CP523 ZIP")
                original_manifest = json.loads(get_blob(provider["archive_manifest"], "accepted-archive-manifest:" + provider["module"]))
                listed = {x["path"]: x for x in original_manifest["members"]}
                if len(listed) != original_manifest["member_count"]:
                    raise RuntimeError("Original archive manifest has duplicate members")
                object_name = provider["member_prefix"] + "/lib/" + provider["module"].replace(".", "/") + ".olean"
                receipt_name = provider["member_prefix"] + "/RESULT.json"
                with zipfile.ZipFile(io.BytesIO(archive)) as z:
                    def read_original_member(name, expected):
                        require_identity(listed[name], expected, "original ZIP manifest member")
                        info = z.getinfo(name)
                        if info.is_dir() or info.file_size != expected["bytes"] or ((info.external_attr >> 16) & 0o170000) == 0o120000:
                            raise RuntimeError("Original ZIP member type or size differs")
                        raw = z.read(name)
                        require_identity(identity(raw), expected, "original ZIP member")
                        return raw
                    members["object"] = read_original_member(object_name, provider["object"])
                    if read_original_member(receipt_name, provider["receipt"]) != raw_receipt:
                        raise RuntimeError("Original zipped receipt differs from exact published receipt")
            elif provider["restoration"] == "original-hosted-gzip-base64":
                wire = get_blob(provider["transport"], "accepted-transport:" + provider["module"])
                compressed = base64.b64decode(wire.strip(), validate=True)
                with gzip.GzipFile(fileobj=io.BytesIO(compressed), mode="rb") as stream:
                    members["object"] = stream.read(provider["object"]["bytes"] + 1)
                require_identity(identity(members["object"]), provider["object"], "original hosted object transport")
            else:
                raise RuntimeError("Unlisted original object restoration mode")
            restored_providers.append(restore_members(provider, members, provider["restoration"]))
        if len(restored_providers) != 11:
            raise RuntimeError("Incomplete accepted dependency restoration")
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
            "schema": "p196.g9-original-provider-first-native-authenticated-context.v1",
            "status": "AUTHENTICATED_ACCEPTED_PROVIDER_RESTORATION",
            "LEAN_PATH": str(out / "context" / "lib"), "provider_count": 11,
            "providers": restored_providers, "donor": M["donor"],
            "accepted_rebuilds": 0, "accepted_replays": 0
        }
        context_path = out / "context" / "RESTORED_PROVIDERS.json"
        write_json(context_path, context)
        context_pin = file_identity(context_path)
        protected.append((context_path, context_pin))
        result["context"] = context_pin
        result["existing_driver"] = file_identity(driver_path)
        result["plans"] = []
        accepted_new = []
        result["uninvoked_modules"] = [t["module"] for t in targets]
        for ordinal, target in enumerate(targets):
            source_bytes = get_blob(target["source"], target["module"] + ":source")
            audit_bytes = get_blob(target["audit"], target["module"] + ":audit")
            if re.findall(r"^import ([^\n]+)$", source_bytes.decode(), re.MULTILINE) != target["imports"]:
                raise RuntimeError("Selected G9 imports differ")
            if re.findall(r"^import ([^\n]+)$", audit_bytes.decode(), re.MULTILINE) != [target["module"]]:
                raise RuntimeError("Selected full audit imports differ")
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
                "accepted_new_modules": list(accepted_new), "source_commit": source_commit,
                "attempt": "hosted-g9-first-" + str(ordinal) + "-" +
                           str(os.environ.get("GITHUB_RUN_ID")) + "-" +
                           str(os.environ.get("GITHUB_RUN_ATTEMPT"))
            }
            plan_path = out / ("PLAN-" + str(ordinal) + ".json")
            write_json(plan_path, plan)
            plan_pin = file_identity(plan_path)
            protected.append((plan_path, plan_pin))
            result["plans"].append({"module": target["module"], "identity": plan_pin})
            persist()
            result["uninvoked_modules"] = [t["module"] for t in targets[ordinal + 1:]]
            native_out = out / "native" / str(ordinal)
            driver_failure = None
            try:
                command("existing-three-gate-driver-" + str(ordinal),
                        [sys.executable, driver_path, "--plan", plan_path, "--out", native_out])
            except RuntimeError as error:
                driver_failure = str(error)
            child_path = native_out / "RESULT.json"
            if not child_path.is_file():
                raise RuntimeError("No original native receipt; do not infer or retry")
            child_raw = child_path.read_bytes()
            child = json.loads(child_raw)
            if child.get("module") != target["module"]:
                raise RuntimeError("Wrong original native module")
            for name in ("source", "audit"):
                require_identity(child[name]["identity"], target[name], "original native " + name)
                require_identity(file_identity(pathlib.Path(child[name]["path"])), target[name], "original raw " + name)
            if child.get("source_commit") != source_commit:
                raise RuntimeError("Original native source commit differs")
            result["modules"].append(child)
            result["native_stages"].extend(child.get("stages", []))
            result.setdefault("original_native_results", []).append({
                "ordinal": ordinal, "path": str(child_path), "identity": identity(child_raw),
                "driver_failure": driver_failure})
            persist()
            if child.get("status") != "PASS":
                if child.get("status") != "FAILED_OR_INTERRUPTED" or driver_failure is None:
                    raise RuntimeError("Unrecognized first-native failure state")
                unchanged()
                raise RuntimeError("First required G9 target failed; dependent targets stay uninvoked")
            if driver_failure is not None:
                raise RuntimeError("Accepted child has contradictory wrapper failure")
            if [x["stage"] for x in child["stages"]] != ["compile", "official-replay", "imported-full-audit"]:
                raise RuntimeError("New module gate sequence differs")
            if any(x["returncode"] != 0 or x.get("timeout") for x in child["stages"]):
                raise RuntimeError("A required native stage failed")
            obj_pin = child["object"]["identity"]
            if obj_pin["bytes"] <= 0:
                raise RuntimeError("No nonempty accepted object")
            require_identity(file_identity(pathlib.Path(child["object"]["path"])), obj_pin, "same accepted object")
            if set(child["observed_axioms"]) != set(target["axiom_endpoints"]):
                raise RuntimeError("Accepted endpoint set differs")
            if any(not set(a).issubset(set(M["allowed_axioms"])) for a in child["observed_axioms"].values()):
                raise RuntimeError("Accepted axiom set differs")
            protected.append((pathlib.Path(child["object"]["path"]), obj_pin))
            accepted_new.append({"module": target["module"], "receipt_path": str(child_path),
                                 "lib_path": str(native_out / "lib")})
            unchanged()
        result["accepted_module_count"] = sum(x["status"] == "PASS" for x in result["modules"])
        result["conjecture_status"] = "P196 remains unresolved."
        if result["accepted_module_count"] != len(targets):
            raise RuntimeError("G9 first-native batch includes a failure; originals retained")
        result["status"] = "PASS_G9_FIRST_NATIVE_BATCH"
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
              "native_stages": len(result["native_stages"]), "accepted_modules": sum(x.get("status") == "PASS" for x in result["modules"])},
              sort_keys=True), flush=True)

if __name__ == "__main__":
    main()

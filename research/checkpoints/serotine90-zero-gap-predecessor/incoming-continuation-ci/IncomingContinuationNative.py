#!/usr/bin/env python3
"""NOT_EXECUTED continuation template; activation belongs to Root.

Import four authenticated accepted objects without compilation or replay.
Publish exactly two previously accepted raw objects plus a custody manifest
through Git blobs only. Check three new modules once, in the fixed order.
"""
import argparse
import base64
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
import tempfile
import time
import urllib.error
import urllib.request

EXPECTED_REPOSITORY = "taco-jpg/p196-algorithm"
EXPECTED_TARGETS = [
    ("P196.Direct196Nongrowth.Earlier000OneSixFourActual196",
     "066b201f91baf1bd4a2b16d8208ce4440ab515b5",
     "11dd39fee81e6be155a586e2ac7809296764892f"),
    ("P196.Direct196Nongrowth.Earlier000OneSixFourFourth",
     "2a116bd2160518e8f584bdc4ad69204a6c7c3101",
     "5b9eb22b367493c80bebf29e983ca424135f65db"),
    ("P196.Direct196Nongrowth.Earlier000ModularPhysicalWitness",
     "f14910f9d9a6df758a5445052f4fb5a0a6c031ca",
     "cf1b84e6dc34a8577509cb6400733ef4bbb6a18b"),
]
EXPECTED_DURABLE = [
    ("P196.Direct196Nongrowth.Earlier000OneSixFourIncoming",
     "8ea946ca34822483c6f8f4e5a7c368f2c5bf4bea"),
    ("P196.Direct196Nongrowth.Earlier000TenFourteenNineIncoming",
     "b7b4fd4d7891d80828490eda579906b74e67ce09"),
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
    parser.add_argument("--observations", type=pathlib.Path, required=True)
    parser.add_argument("--prior-log", type=pathlib.Path, required=True)
    parser.add_argument("--donor", type=pathlib.Path, required=True)
    parser.add_argument("--evidence", type=pathlib.Path, required=True)
    parser.add_argument("--execute", action="store_true")
    args = parser.parse_args()
    if not args.execute:
        raise SystemExit("Unexecuted template; explicit --execute requires Root scope adoption.")
    raw_manifest = args.manifest.read_bytes()
    M = json.loads(raw_manifest)
    if M["status"] != "NOT_EXECUTED_NOT_DEPLOYED":
        raise RuntimeError("Unexpected template status")
    if M["repository"] != EXPECTED_REPOSITORY:
        raise RuntimeError("Wrong repository")
    if [(x["module"], x["source"]["git_blob"], x["audit"]["git_blob"])
            for x in M["targets"]] != EXPECTED_TARGETS:
        raise RuntimeError("Target list is not the exact authorized three-module sequence")
    if [(x["module"], x["object"]["git_blob"]) for x in M["providers"]
            if x["durable_object_copy"]] != EXPECTED_DURABLE:
        raise RuntimeError("Unexpected durable object publication scope")
    if len(M["providers"]) != 4:
        raise RuntimeError("Accepted closure must contain exactly four P196 objects")
    if platform.system() != M["platform"]["system"] or platform.machine() != M["platform"]["machine"]:
        raise RuntimeError("Donor-compatible Linux x86_64 is required")
    token = os.environ.get("P196_BLOB_TOKEN", "")
    if not token:
        raise RuntimeError("The scoped GitHub token is absent")
    actual_ref = os.environ.get("GITHUB_REF")
    if actual_ref != "refs/heads/" + M["branch"]:
        raise RuntimeError("Wrong research branch")
    if os.environ.get("GITHUB_REPOSITORY") != EXPECTED_REPOSITORY:
        raise RuntimeError("Wrong workflow repository")

    donor = args.donor.resolve(strict=True)
    out = args.evidence.resolve()
    out.mkdir(parents=True, exist_ok=False)
    work = pathlib.Path(tempfile.mkdtemp(
        prefix="p196-incoming-continuation-", dir=os.environ.get("RUNNER_TEMP")))
    src = work / "src"
    lib = out / "objects" / "lib" / "lean"
    audits = out / "audits"
    for path in (src, lib, audits, out / "logs", out / "api",
                 out / "sources", out / "runtime", out / "prior-run",
                 out / "accepted-sources"):
        path.mkdir(parents=True, exist_ok=True)
    (src / "lean-toolchain").write_text(M["toolchain"] + "\n")
    (out / "template-manifest.json").write_bytes(raw_manifest)
    env = {key: value for key, value in os.environ.items()
           if "TOKEN" not in key and key not in ("LEAN_PATH", "LEAN_SYSROOT")}
    env.update(ELAN_TOOLCHAIN=M["toolchain"], LEAN_NUM_THREADS="1",
               PYTHONDONTWRITEBYTECODE="1")
    result = {
        "schema": "p196.incoming-continuation-native-result.v1",
        "status": "STARTED_NOT_VERIFIED",
        "claim": M["claim"],
        "started_at": now(),
        "source_commit": os.environ.get("GITHUB_SHA"),
        "source_ref": actual_ref,
        "run_id": os.environ.get("GITHUB_RUN_ID"),
        "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "template_manifest": identity(raw_manifest),
        "prior_run": M["prior_run"],
        "new_modules": [x["module"] for x in M["targets"]],
        "accepted_provider_rebuilds": 0,
        "accepted_provider_replays": 0,
        "checker_rebuilds": 0,
        "branch_mutations": 0,
        "commit_creations": 0,
        "ref_mutations": 0,
        "native_retries": 0,
        "native_stages": [],
        "modules": [],
        "durable_objects": [],
    }
    receipts = []
    api_sequence = 0
    protected = []
    write_json(out / "RESULT.json", result)

    def persist():
        write_json(out / "RESULT.json", result)
        write_json(out / "STAGES.json", receipts)

    def api_json(method, suffix, label, payload=None):
        nonlocal api_sequence
        if method == "POST":
            if suffix != "/git/blobs":
                raise RuntimeError("Only Git blob creation is authorized")
        elif method == "GET":
            if not re.fullmatch(r"/(?:git/blobs/[0-9a-f]{40}|actions/artifacts/[0-9]+)", suffix):
                raise RuntimeError("Unexpected read API route")
        else:
            raise RuntimeError("Unexpected API method")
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
            if response_status not in (200, 201):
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

    def decode_blob(response):
        if response.get("encoding") != "base64":
            raise RuntimeError("Git blob response encoding is not base64")
        return base64.b64decode(re.sub(r"\s+", "", response["content"]), validate=True)

    def get_blob(pin, label):
        response = api_json("GET", "/git/blobs/" + pin["git_blob"], label)
        if response.get("sha") != pin["git_blob"]:
            raise RuntimeError("Git blob API identifier mismatch")
        data = decode_blob(response)
        require_identity(identity(data), pin, label)
        return data

    def publish_blob(data, label):
        expected = identity(data)
        response = api_json("POST", "/git/blobs", label + "-create",
                            {"content": base64.b64encode(data).decode("ascii"),
                             "encoding": "base64"})
        if response.get("sha") != expected["git_blob"]:
            raise RuntimeError("Created Git blob has an unexpected identifier")
        restored = get_blob(expected, label + "-readback")
        if restored != data:
            raise RuntimeError("Created Git blob readback is not exact")
        return {**expected, "readback": "EXACT", "published_at": now(),
                "repository": EXPECTED_REPOSITORY, "endpoint": "/git/blobs",
                "ref_mutations": 0}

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

    def axiom_observations(output, expected, stage):
        text = output.decode("utf-8", errors="replace")
        observed = {}
        entries = re.findall(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", text)
        for name, values in entries:
            if name in observed:
                raise RuntimeError("Duplicate axiom observation in " + stage)
            observed[name] = [x.strip() for x in values.split(",") if x.strip()]
        for name in re.findall(r"'([^']+)'\s+does not depend on any axioms", text):
            if name in observed:
                raise RuntimeError("Duplicate axiom observation in " + stage)
            observed[name] = []
        write_json(out / "logs" / (stage + ".axioms.json"),
                   {"expected": expected, "observed": observed})
        if set(observed) != set(expected) or len(expected) != len(set(expected)):
            raise RuntimeError("Missing or unexpected axiom endpoint in " + stage)
        for values in observed.values():
            if not set(values).issubset(set(M["allowed_axioms"])):
                raise RuntimeError("Unapproved axiom dependency in " + stage)
        if "sorryAx" in text or re.search(r"(^|\n).*error:", text):
            raise RuntimeError("Admitted dependency or error in " + stage)
        return observed

    try:
        raw_observations = args.observations.read_bytes()
        raw_prior_log = args.prior_log.read_bytes()
        require_identity(identity(raw_observations), M["prior_run"]["observations"], "frozen observations")
        require_identity(identity(raw_prior_log), M["prior_run"]["whole_job_log"], "whole original job log")
        observations = json.loads(raw_observations)
        (out / "prior-run" / "FrozenObservations.json").write_bytes(raw_observations)
        (out / "prior-run" / "OriginalJob.log").write_bytes(raw_prior_log)
        artifact = api_json("GET", "/actions/artifacts/" + str(M["prior_run"]["artifact"]["id"]),
                            "accepted-artifact-metadata")
        expected_artifact = M["prior_run"]["artifact"]
        for field in ("id", "name", "size_in_bytes", "digest", "created_at"):
            if artifact.get(field) != expected_artifact[field]:
                raise RuntimeError("Accepted artifact metadata mismatch: " + field)
        if artifact.get("expired"):
            raise RuntimeError("Accepted artifact has expired")
        for field in ("id", "head_sha", "head_branch"):
            if artifact["workflow_run"].get(field) != expected_artifact["workflow_run"][field]:
                raise RuntimeError("Accepted artifact workflow provenance mismatch")
        write_json(out / "PRIOR_ARTIFACT_OBSERVED.json",
                   {"observed_at": now(), "metadata": artifact})
        for relative in M["original_evidence_files"]:
            data = artifact_file(relative).read_bytes()
            (out / "prior-run" / relative).write_bytes(data)
        prior_result_bytes = artifact_file("RESULT.json").read_bytes()
        require_identity(identity(prior_result_bytes), M["prior_run"]["exact_result_file"],
                         "exact original RESULT.json")
        prior_result = json.loads(prior_result_bytes)
        if prior_result != observations["original_final_result"]:
            raise RuntimeError("Original RESULT differs from the frozen log observation")
        if prior_result["status"] != "PASS_TWO_NEW_MODULES":
            raise RuntimeError("Accepted pair result is not PASS")
        if json.loads(artifact_file("CHECKER.json").read_bytes()) != prior_result["checker"]:
            raise RuntimeError("Original checker custody differs from its accepted result")
        if json.loads(artifact_file("STAGES.json").read_bytes()) != observations["original_stage_receipts"]:
            raise RuntimeError("Original stage receipts differ from the full job log")
        original_sums = json.loads(artifact_file("SHA256SUMS.json").read_bytes())
        original_providers = json.loads(artifact_file("PROVIDERS.json").read_bytes())
        if {x["module"] for x in original_providers} != {
                x["module"] for x in M["providers"] if not x["durable_object_copy"]}:
            raise RuntimeError("Original Foundation/Prefix provider set differs")
        for path in sorted((donor / "logs").rglob("*")):
            if path.is_file():
                relative = str(path.relative_to(donor))
                checked = artifact_file(relative)
                if relative not in original_sums:
                    raise RuntimeError("Original log lacks a checksum receipt")
                require_identity(file_identity(checked), original_sums[relative], relative)
                dest = out / "prior-run" / relative
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(checked, dest)
        expected_paths = {x["object"]["artifact_path"] for x in M["providers"]}
        observed_paths = {str(p.relative_to(donor)) for p in
                          (donor / "objects" / "lib" / "lean" / "P196").rglob("*.olean")}
        if observed_paths != expected_paths:
            raise RuntimeError("Accepted P196 object closure is not exactly four modules")
        restored_rows = []
        for provider in M["providers"]:
            row = {"module": provider["module"], "restored_at": now(),
                   "recompiled": False, "replayed": False}
            actual_members = {}
            for kind in ("source", "object", "trace", "audit"):
                if kind not in provider:
                    continue
                pin = provider[kind]
                path = artifact_file(pin["artifact_path"])
                actual = file_identity(path)
                require_identity(actual, pin, provider["module"] + " " + kind)
                require_identity(actual, original_sums[pin["artifact_path"]],
                                 "Original checksum: " + pin["artifact_path"])
                actual_members[kind] = actual
                if kind == "object":
                    dest = lib / pathlib.Path(*provider["module"].split(".")).with_suffix(".olean")
                else:
                    suffix = {"source": ".lean", "trace": ".trace", "audit": ".audit.lean"}[kind]
                    dest = out / "accepted-sources" / (provider["module"] + suffix)
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(path, dest)
                require_identity(file_identity(dest), pin, "restored " + kind)
                if kind == "object":
                    dest.chmod(0o444)
                    protected.append((dest, pin))
                    row["object_path"] = str(dest)
                row[kind] = actual
            if "object_trace_key" in provider:
                key = hashlib.sha256(M["toolchain"].encode())
                for kind in ("object", "trace"):
                    with artifact_file(provider[kind]["artifact_path"]).open("rb") as stream:
                        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
                            key.update(chunk)
                if key.hexdigest() != provider["object_trace_key"]:
                    raise RuntimeError("Accepted provider toolchain/object/trace key differs")
                old = next(x for x in original_providers if x["module"] == provider["module"])
                for kind in ("source", "object", "trace"):
                    if old[kind] != actual_members[kind]:
                        raise RuntimeError("Original provider receipt differs")
                if old["object_trace_key"] != provider["object_trace_key"]:
                    raise RuntimeError("Original provider trace key differs")
            restored_rows.append(row)
        write_json(out / "RESTORED_PROVIDERS.json", restored_rows)
        checker_input = artifact_file(M["checker"]["artifact_path"])
        checker_pin = M["checker"]["executable"]
        require_identity(file_identity(checker_input), checker_pin, "accepted checker")
        require_identity(file_identity(checker_input),
                         original_sums[M["checker"]["artifact_path"]], "checker checksum receipt")
        executable = out / "runtime" / "lean4checker"
        shutil.copyfile(checker_input, executable)
        executable.chmod(0o755)
        require_identity(file_identity(executable), checker_pin, "copied executable checker")
        protected.append((executable, checker_pin))
        checker_source = artifact_file(M["checker"]["source_artifact_path"])
        require_identity(file_identity(checker_source), M["checker"]["source_main"],
                         "accepted official checker Main.lean")
        shutil.copyfile(checker_source, out / "runtime" / "Main.lean")
        write_json(out / "CHECKER.json", {
            "prior_custody_unchanged": prior_result["checker"],
            "restored_at": now(), "copied_executable": file_identity(executable),
            "copied_mode": oct(executable.stat().st_mode & 0o777),
            "recompiled": False})
        result["checker"] = prior_result["checker"]
        unchanged()

        # Checkpoint the previously accepted pair before any new native compilation.
        durable = {"schema": "p196.accepted-pair-durable-objects.v1",
                   "source_run": M["prior_run"]["run_id"],
                   "source_job": M["prior_run"]["job_id"],
                   "source_commit": M["prior_run"]["source_commit"],
                   "original_finished_at_unix": M["prior_run"]["original_finished_at_unix"],
                   "checker": prior_result["checker"],
                   "copying_recompiled": False, "copying_replayed": False, "objects": []}
        for provider in M["providers"]:
            if not provider["durable_object_copy"]:
                continue
            object_path = lib / pathlib.Path(*provider["module"].split(".")).with_suffix(".olean")
            data = object_path.read_bytes()
            require_identity(identity(data), provider["object"], "durable accepted object")
            published = publish_blob(data, provider["module"].split(".")[-1])
            row = {"module": provider["module"], "source": provider["source"],
                   "audit": provider["audit"], "object": published,
                   "original_acceptance": provider["accepted_from"]}
            durable["objects"].append(row)
            result["durable_objects"].append(row)
            write_json(out / "DURABLE_OBJECTS.json", durable)
            persist()
            print("P196_DURABLE_OBJECT " + json.dumps(row, sort_keys=True), flush=True)
        durable_manifest = publish_blob((out / "DURABLE_OBJECTS.json").read_bytes(),
                                        "accepted-pair-custody-manifest")
        write_json(out / "DURABLE_MANIFEST_RECEIPT.json", durable_manifest)
        result["durable_manifest"] = durable_manifest
        persist()
        print("P196_DURABLE_MANIFEST " + json.dumps(durable_manifest, sort_keys=True), flush=True)
        unchanged()

        rows = []
        available = {x["module"] for x in M["providers"]}
        for target in M["targets"]:
            source = get_blob(target["source"], target["module"].split(".")[-1] + "-source")
            audit = get_blob(target["audit"], target["module"].split(".")[-1] + "-audit")
            imports = re.findall(r"^import ([^\n]+)$", source.decode("utf-8"), re.MULTILINE)
            audit_imports = re.findall(r"^import ([^\n]+)$", audit.decode("utf-8"), re.MULTILINE)
            if imports != target["imports"] or not set(imports).issubset(available):
                raise RuntimeError("Target imports leave the authorized preceding closure")
            if audit_imports != target["audit_imports"] or audit_imports != [target["module"]]:
                raise RuntimeError("Imported audit has an unexpected dependency")
            module_path = pathlib.Path(*target["module"].split("."))
            source_path = src / module_path.with_suffix(".lean")
            source_path.parent.mkdir(parents=True, exist_ok=True)
            source_path.write_bytes(source)
            (out / "sources" / (target["module"] + ".lean")).write_bytes(source)
            audit_path = audits / (target["module"].split(".")[-1] + "Audit.lean")
            audit_path.write_bytes(audit)
            object_path = lib / module_path.with_suffix(".olean")
            object_path.parent.mkdir(parents=True, exist_ok=True)
            if object_path.exists():
                raise RuntimeError("New target object already exists")
            protected.extend([(source_path, target["source"]), (audit_path, target["audit"])])
            rows.append((target, source_path, audit_path, object_path))
            available.add(target["module"])
        write_json(out / "FROZEN_TARGETS.json", M["targets"])

        command("install-pinned-toolchain", ["elan", "toolchain", "install", M["toolchain"]])
        version = command("lean-version", ["lean", "--version"]).decode().strip()
        if version != M["lean_version_exact"]:
            raise RuntimeError("Lean toolchain version/commit differs from the accepted run")
        sysroot = command("lean-prefix", ["lean", "--print-prefix"]).decode().strip()
        if not pathlib.Path(sysroot, "lib", "lean", "Std.olean").is_file():
            raise RuntimeError("Pinned Lean toolchain lacks precompiled Std")
        result["lean_version"] = version
        result["lean_sysroot"] = sysroot
        result["runtime_observed"] = {
            "lean_executable": file_identity(pathlib.Path(sysroot, "bin", "lean")),
            "Std_object": file_identity(pathlib.Path(sysroot, "lib", "lean", "Std.olean")),
            "observed_at": now()}
        native_env = {"LEAN_PATH": str(lib), "LEAN_SYSROOT": sysroot}
        for target, source_path, audit_path, object_path in rows:
            leaf = target["module"].split(".")[-1]
            unchanged()
            compile_log = command(leaf + "-compile",
                ["lean", "-o", object_path, str(source_path.relative_to(src))],
                target=True, override=native_env)
            if not object_path.is_file():
                raise RuntimeError("Successful compiler returned no object")
            compiled = file_identity(object_path)
            compile_axioms = axiom_observations(
                compile_log, target["axiom_endpoints"], leaf + "-compile")
            unchanged()
            command(leaf + "-official-replay",
                    [executable, "--verbose", target["module"]],
                    target=True, override=native_env)
            require_identity(file_identity(object_path), compiled, "same replayed object")
            unchanged()
            audit_log = command(leaf + "-imported-audit",
                ["lean", audit_path], target=True, override=native_env)
            imported_axioms = axiom_observations(
                audit_log, target["axiom_endpoints"], leaf + "-imported-audit")
            require_identity(file_identity(object_path), compiled, "same imported object")
            unchanged()
            if imported_axioms != compile_axioms:
                raise RuntimeError("Compilation/import axiom observations differ")
            object_path.chmod(0o444)
            protected.append((object_path, compiled))
            row = {"module": target["module"], "source": target["source"],
                   "audit": target["audit"], "object": compiled,
                   "accepted_at": now(), "compile": "PASS", "official_replay": "PASS",
                   "imported_full_audit": "PASS", "observed_axioms": imported_axioms}
            result["modules"].append(row)
            persist()
            print("P196_TARGET_ACCEPTANCE " + json.dumps(row, sort_keys=True), flush=True)
        unchanged()
        result["status"] = "PASS_THREE_NEW_MODULES"
        result["conjecture_status"] = "P196 remains unresolved; these are conditional lemmas plus a physical diagnostic witness."
    except BaseException as error:
        result["status"] = "FAILED_OR_INTERRUPTED"
        result["failure"] = {"type": type(error).__name__, "message": str(error),
                             "observed_at": now(), "automatic_retry": False}
        persist()
        raise
    finally:
        result["finished_at"] = now()
        persist()
        sums = {}
        for path in sorted(out.rglob("*")):
            if path.is_file() and path != out / "SHA256SUMS.json":
                sums[str(path.relative_to(out))] = file_identity(path)
        write_json(out / "SHA256SUMS.json", sums)
        print("P196_FINAL_RESULT " + json.dumps(result, sort_keys=True), flush=True)

if __name__ == "__main__":
    main()

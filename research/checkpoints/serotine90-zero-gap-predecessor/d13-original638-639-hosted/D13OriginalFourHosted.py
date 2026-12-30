#!/usr/bin/env python3
"""Restore exact original D13 dependencies and invoke its unchanged four-target driver once."""
import argparse
import base64
import gzip
import io
import lzma
import tarfile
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
import time
import urllib.error
import urllib.request
EXPECTED_REPOSITORY = "taco-jpg/p196-algorithm"
EXPECTED_BRANCH = "research/serotine90-zero-gap-predecessor-20261224"
EXPECTED_MANIFEST = "742c28c39fe134b81d79b6b43edab23a395624b7"
EXPECTED_DRIVER = "de3d52ca17a2cf2592118afc32078a62a6a51777"
EXPECTED_TARGETS = [["P196.UniformSixRelaxationProbe.StationaryZeroPairFirstDepartureObstruction","6b164c5046327162687172192334137e2fc335ef","fa58259b23e69ad16326a79240f2317ec089db82"],["P196.UniformSixRelaxationProbe.StationaryZeroPairReferenceFrontier","de9fd264194430738a06e1e90be121356f7db174","17965ca803aa19d848205efdd5c9f84dd9d8f459"],["P196.UniformSixRelaxationProbe.StationaryZeroDepartureShiftedReturn","20f11f26eac3c32eb81788c153f4b69507f0a538","22cace7a393df57c5c4c17d9dcc5daf57db980aa"],["P196.UniformSixRelaxationProbe.StationaryActualBoundarySixteen","5cbd6821a0000e9d35760defbcb1e5a8873bd24b","3e5b8be222d42236d0821be47cbb2610efe87af1"]]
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


def exact_imports(data):
    text = data.decode("utf-8")
    return [name for line in re.findall(r"^import ([^\n]+)$", text, re.MULTILINE)
            for name in line.split("--", 1)[0].split()]

def checked_relative(value):
    relative = pathlib.PurePosixPath(value)
    if not value or relative.is_absolute() or ".." in relative.parts or "\\" in value:
        raise RuntimeError("Invalid fixed relative path")
    return pathlib.Path(*relative.parts)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--manifest", type=pathlib.Path, required=True)
    parser.add_argument("--blob-cache", type=pathlib.Path, required=True)
    parser.add_argument("--cache-index", type=pathlib.Path, required=True)
    parser.add_argument("--donor", type=pathlib.Path, required=True)
    parser.add_argument("--evidence", type=pathlib.Path, required=True)
    parser.add_argument("--execute", action="store_true")
    args = parser.parse_args()
    if not args.execute:
        raise SystemExit("Explicit Root activation via --execute is required")
    raw_manifest = args.manifest.read_bytes()
    if identity(raw_manifest)["git_blob"] != EXPECTED_MANIFEST:
        raise RuntimeError("Manifest is not the reviewed exact selection")
    M = json.loads(raw_manifest)
    if M["status"] != "NOT_EXECUTED_NOT_DEPLOYED":
        raise RuntimeError("Unexpected manifest status")
    if M["repository"] != EXPECTED_REPOSITORY or M["branch"] != EXPECTED_BRANCH:
        raise RuntimeError("Wrong authorized repository or branch")
    if os.environ.get("GITHUB_REPOSITORY") != EXPECTED_REPOSITORY or os.environ.get("GITHUB_REF") != "refs/heads/" + EXPECTED_BRANCH:
        raise RuntimeError("Wrong workflow repository or branch")
    source_commit = os.environ.get("GITHUB_SHA", "")
    if not re.fullmatch(r"[0-9a-f]{40}", source_commit):
        raise RuntimeError("Missing exact activation commit")
    if [[r["module"], r["source"]["blob"], r["audit"]["blob"]] for r in M["records"]] != EXPECTED_TARGETS:
        raise RuntimeError("Exact original four-target order differs")
    if M["limits"] != {"threads": 1, "stack_bytes": 67108864, "address_space_bytes": 8589934592,
                        "cpu_seconds": 1200, "wall_seconds": 1210}:
        raise RuntimeError("Original D13 gate limits differ")
    if M["accepted_axioms"] != ["propext", "Classical.choice", "Quot.sound"]:
        raise RuntimeError("Original allowed axioms differ")
    if M["original_driver"]["git_blob"] != EXPECTED_DRIVER:
        raise RuntimeError("Original driver identity differs")
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise RuntimeError("Original Linux x86_64 runtime is required")
    token = os.environ.get("P196_BLOB_TOKEN", "")
    if not token:
        raise RuntimeError("The scoped GitHub metadata token is absent")
    donor = args.donor.resolve(strict=True)
    out = args.evidence.resolve()
    out.mkdir(parents=True, exist_ok=False)
    for name in ("logs", "api", "runtime", "originals", "payload", "archives", "native"):
        (out / name).mkdir()
    (out / "Manifest.json").write_bytes(raw_manifest)
    env = {k: v for k, v in os.environ.items() if "TOKEN" not in k and k not in ("LEAN_PATH", "LEAN_SYSROOT")}
    env.update(ELAN_TOOLCHAIN=M["toolchain"], LEAN_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")
    result = {"schema": "p196.d13-hosted-four-original-control-result.v1",
              "status": "STARTED_NOT_VERIFIED", "source_commit": source_commit,
              "source_ref": os.environ.get("GITHUB_REF"), "run_id": os.environ.get("GITHUB_RUN_ID"),
              "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"), "started_at": now(),
              "manifest": identity(raw_manifest), "accepted_provider_rebuilds": 0,
              "accepted_provider_replays": 0, "driver_modifications": 0,
              "native_driver_invocations": 0, "automatic_retries": 0,
              "accepted_new_modules": [], "observed_native_stage_count": 0,
              "ref_mutations": 0, "api_writes": 0}
    protected = []
    receipts = []
    cache_paths = {}
    cache_entries = {}
    api_sequence = 0
    native_root = out / "native"

    def persist():
        write_json(out / "RESULT.json", result)
        write_json(out / "SETUP_STAGES.json", receipts)

    def unchanged():
        for path, pin in protected:
            require_identity(file_identity(path), pin, str(path))

    def get_blob(pin, label):
        key = pin.get("git_blob") or pin.get("blob")
        if key not in cache_paths or label not in cache_entries[key]["labels"]:
            raise RuntimeError("Unlisted checked-in byte input: " + label)
        raw = cache_paths[key].read_bytes()
        require_identity(identity(raw), dict(pin, git_blob=key), label)
        return raw

    def artifact_file(relative):
        path = donor / checked_relative(relative)
        if path.is_symlink() or not path.is_file() or not path.resolve(strict=True).is_relative_to(donor):
            raise RuntimeError("Invalid original donor member: " + relative)
        return path

    def command(stage, argv):
        log = out / "logs" / (stage + ".log")
        record = {"stage": stage, "command": list(map(str, argv)), "cwd": str(out),
                  "started_at": now(), "setup_only": True, "automatic_retries": 0}
        write_json(out / "logs" / (stage + ".started.json"), record)
        started = time.monotonic()
        try:
            with log.open("xb") as fp:
                process = subprocess.run(list(map(str, argv)), cwd=out, env=env, stdout=fp,
                                         stderr=subprocess.STDOUT, timeout=M["operational_limits"]["setup_wall_seconds"])
            record["returncode"] = process.returncode
            if process.returncode != 0:
                raise RuntimeError("Setup command failed: " + stage)
            return log.read_bytes()
        except BaseException as error:
            record["failure"] = type(error).__name__ + ": " + str(error)
            raise
        finally:
            record.update(finished_at=now(), elapsed_seconds=time.monotonic()-started,
                          log=file_identity(log) if log.exists() else None)
            receipts.append(record)
            write_json(out / "logs" / (stage + ".json"), record)
            persist()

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
                    request, timeout=M["operational_limits"]["api_timeout_seconds"]) as response:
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

    def write_fixed(relative, raw, pin):
        require_identity(identity(raw), pin, relative)
        path = out / checked_relative(relative)
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as fp:
            fp.write(raw)
        path.chmod(0o444)
        protected.append((path, dict(pin)))
        return path

    persist()
    try:
        raw_index = args.cache_index.read_bytes()
        require_identity(identity(raw_index), M["input_cache"]["index"], "cache index")
        cache = json.loads(raw_index)
        if cache["schema"] != "p196.d13-hosted-four-byte-cache.v1":
            raise RuntimeError("Wrong byte-cache schema")
        root = args.blob_cache.resolve(strict=True)
        for entry in cache["entries"]:
            key = entry["git_blob"]
            if key in cache_entries or entry["path"] != key + ".blob":
                raise RuntimeError("Duplicate or noncanonical byte-cache entry")
            path = root / entry["path"]
            if path.is_symlink() or not path.is_file() or not path.resolve(strict=True).is_relative_to(root):
                raise RuntimeError("Invalid byte-cache file")
            require_identity(file_identity(path), entry, "checked-in byte cache")
            cache_entries[key] = entry
            cache_paths[key] = path
        if len(cache_entries) != M["input_cache"]["expected_entries"]:
            raise RuntimeError("Exact byte-cache count differs")
        raw_plan = get_blob(M["original_plan"], "metadata:original_plan")
        raw_plan638 = get_blob(M["original_plan638"], "metadata:original_plan638")
        raw_closure = get_blob(M["original_closure"], "metadata:original_closure")
        raw_closure461 = get_blob(M["original_closure461"], "metadata:original_closure461")
        P = json.loads(raw_plan)
        P638 = json.loads(raw_plan638)
        C = json.loads(raw_closure)
        C461 = json.loads(raw_closure461)
        S = json.loads(get_blob(M["restoration"], "metadata:restoration"))
        R = json.loads(get_blob(M["routes"], "metadata:routes"))
        A = json.loads(get_blob(M["object_size_authority"], "metadata:object_size_authority"))
        get_blob(M["original_routing_packet"], "metadata:original_routing_packet")
        if P["records"] != M["records"] or P638["records"] != P["records"][:2]:
            raise RuntimeError("Original638/639 records changed")
        if P["limits"] != M["limits"] or P["runtime"] != M["runtime"] or P["accepted_axioms"] != M["accepted_axioms"]:
            raise RuntimeError("Original D13 runtime or limits changed")
        if len(P["records"]) != 4 or sum(len(r["endpoints"]) for r in P["records"]) != 7:
            raise RuntimeError("Exact original four-target endpoint count differs")
        if C["missing_modules"] or len(C["accepted"]) != 465 or len(C461["accepted"]) != 461:
            raise RuntimeError("Original accepted closure is incomplete")
        if any(C["accepted"].get(m) != row for m, row in C461["accepted"].items()):
            raise RuntimeError("Original461 rows changed")
        by_module = {p["module"]: p for p in S["providers"]}
        original_rows = {p["module"]: p for p in R["rows"]}
        if len(by_module) != 465 or set(by_module) != set(C["accepted"]) or set(original_rows) != set(by_module):
            raise RuntimeError("Exact465 restoration selection differs")
        missing_sizes = {module for module, row in C["accepted"].items()
                         if row["object_bytes"] is None}
        if missing_sizes != set(M["recovered_object_sizes"]) or len(missing_sizes) != 6:
            raise RuntimeError("Exact original six missing object sizes differ")
        for module, row in C["accepted"].items():
            p = by_module[module]
            old = original_rows[module]
            source_blob = row.get("source_blob") or row.get("provenance", {}).get("source_blob")
            if p["source"]["git_blob"] != source_blob or p["source_path"] != row["source"] or p["object_path"] != row["object"]:
                raise RuntimeError("Original accepted path/source locator changed")
            for kind in ("source", "object"):
                expected_bytes = row[kind+"_bytes"]
                if kind == "object" and expected_bytes is None:
                    authority = A["accepted_modules"][module]
                    transport = authority["object_transport_binding"]
                    route = p["object_route"]
                    if route["kind"] != "cache" or route["encoding"] != "gzip-base64":
                        raise RuntimeError("Recovered size is outside its exact original route")
                    if (authority["source_git_blob"] != p["source"]["git_blob"] or
                            authority["source_sha256"] != p["source"]["sha256"] or
                            authority["source_bytes"] != p["source"]["bytes"] or
                            authority["source"] != p["source_path"] or
                            authority["object"] != p["object_path"] or
                            authority["object_sha256"] != p["object"]["sha256"]):
                        raise RuntimeError("Original size authority source/object identity differs")
                    if (transport["kind"] != "gzip-base64-git-blob" or
                            transport["git_blob"] != route["identity"]["git_blob"] or
                            transport["transport_sha256"] != route["identity"]["sha256"] or
                            transport["transport_bytes"] != route["identity"]["bytes"] or
                            transport["sha256"] != p["object"]["sha256"] or
                            transport["bytes"] != authority["object_bytes"]):
                        raise RuntimeError("Original size authority transport identity differs")
                    expected_bytes = authority["object_bytes"]
                    if (expected_bytes != M["recovered_object_sizes"][module] or
                            old["object"]["bytes"] is not None or
                            p["historical_object_identity"] != {"bytes": None, "sha256": row["object_sha256"]} or
                            p["effective_object_size_authority"] != {
                                "git_blob": M["object_size_authority"]["git_blob"],
                                "selector": ["accepted_modules", module, "object_bytes"]}):
                        raise RuntimeError("Recovered size or historical null qualification differs")
                if type(expected_bytes) is not int or expected_bytes <= 0:
                    raise RuntimeError("Missing or invalid original restoration byte size")
                if p[kind]["sha256"] != row[kind+"_sha256"] or p[kind]["bytes"] != expected_bytes:
                    raise RuntimeError("Original accepted byte identity changed")
            if p["imports"] != row["imports"] or old["imports"] != row["imports"]:
                raise RuntimeError("Original accepted imports changed")
            if old["source"]["blob"] != source_blob or old["source"]["sha256"] != p["source"]["sha256"] or old["object"]["sha256"] != p["object"]["sha256"]:
                raise RuntimeError("Original route identity changed")
        if set(C["candidates"]) != {r["module"] for r in P["records"]}:
            raise RuntimeError("Original candidate set differs")
        graph = {m: r["imports"] for m, r in C["accepted"].items()}
        external = set(C["external_imports"])
        reachable = set()
        def visit(module):
            if module in reachable:
                return
            if module not in graph:
                raise RuntimeError("Missing accepted project import: " + module)
            reachable.add(module)
            for dependency in graph[module]:
                if dependency in graph:
                    visit(dependency)
                elif dependency not in external:
                    raise RuntimeError("Unlisted external import")
        for record in P["records"]:
            if record["module"] in graph:
                raise RuntimeError("An accepted module was selected as a new target")
            for dependency in record["imports"]:
                visit(dependency)
        if reachable != set(graph):
            raise RuntimeError("465-module recursive closure differs")
        required = []
        def add(pin, label):
            required.append(({"bytes": pin["bytes"], "git_blob": pin.get("git_blob") or pin.get("blob"),
                              "sha256": pin["sha256"]}, label))
        for record in P["records"]:
            add(record["source"], "new-source:" + record["module"])
            add(record["audit"], "new-audit:" + record["module"])
        for p in S["providers"]:
            if p["source_route"]["kind"] == "cache":
                add(p["source_route"]["identity"], "accepted-source:" + p["module"])
            if p["object_route"]["kind"] == "cache":
                add(p["object_route"]["identity"], "accepted-object-transport:" + p["module"])
        for archive in S["archives"]:
            add(archive["original_parts_manifest"], "archive-manifest:" + archive["key"])
            for part in archive["parts"]:
                add(part["identity"], "archive-part:" + archive["key"] + ":" + str(part["index"]))
        for key in ("original_plan638", "original_plan", "original_closure461", "original_closure",
                    "original_driver", "restoration", "routes", "original_routing_packet"):
            add(M[key], "metadata:" + key)
        add(M["donor"]["original_result"], "metadata:original-main64-result")
        add(M["object_size_authority"], "metadata:object_size_authority")
        expected = []
        entries = {}
        for pin, label in required:
            key = pin["git_blob"]
            if key in entries:
                require_identity(entries[key], pin, "shared byte-cache input")
                if label in entries[key]["labels"]:
                    raise RuntimeError("Duplicate input role")
                entries[key]["labels"].append(label)
            else:
                entry = dict(pin, labels=[label], path=key+".blob")
                expected.append(entry)
                entries[key] = entry
        if cache != {"schema": "p196.d13-hosted-four-byte-cache.v1", "entries": expected} or len(required) != 767 or len(expected) != 767:
            raise RuntimeError("Exact767 input selection differs")
        if M["input_cache"]["expected_labels"] != 767:
            raise RuntimeError("Exact cache role count differs")

        for relative, raw, pin in (
                ("originals/PLAN638.json", raw_plan638, M["original_plan638"]),
                ("originals/PLAN639.json", raw_plan, M["original_plan"]),
                ("originals/CLOSURE461.json", raw_closure461, M["original_closure461"]),
                ("originals/CLOSURE465.json", raw_closure, M["original_closure"])):
            write_fixed(relative, raw, pin)
        write_fixed("originals/ObjectSizeAuthority.json",
                    get_blob(M["object_size_authority"], "metadata:object_size_authority"),
                    M["object_size_authority"])
        write_json(out / "RESTORATION_SELECTION.json", S)
        result["selection_observed"] = {"accepted_providers": 465, "targets": 4,
                                        "endpoints": 7, "cache_entries": 767,
                                        "original_records_unchanged": True,
                                        "original461_rows_unchanged": True}
        result["object_size_recovery"] = {
            "original_null_modules": sorted(missing_sizes),
            "authority": M["object_size_authority"],
            "supplemental_bytes": M["recovered_object_sizes"],
            "original_null_rows_preserved": True}
        spec = M["donor"]
        artifact = api_json("GET", "/actions/artifacts/" + str(spec["artifact"]["id"]), "main64-runtime")
        for field in ("id", "name", "size_in_bytes", "digest"):
            if artifact[field] != spec["artifact"][field]:
                raise RuntimeError("Original checker donor metadata differs: " + field)
        if artifact["expired"] is not False or artifact["workflow_run"]["id"] != spec["run_id"] or artifact["workflow_run"]["head_sha"] != spec["source_commit"]:
            raise RuntimeError("Original checker donor identity differs")
        original = get_blob(spec["original_result"], "metadata:original-main64-result")
        if artifact_file("RESULT.json").read_bytes() != original:
            raise RuntimeError("Original Main64 RESULT differs")
        prior = json.loads(original)
        if int(prior["run_id"]) != spec["run_id"] or prior["source_commit"] != spec["source_commit"] or prior["status"] != spec["original_result_status"]:
            raise RuntimeError("Original Main64 result provenance differs")
        original_sums_raw = artifact_file("SHA256SUMS.json").read_bytes()
        original_sums = json.loads(original_sums_raw)
        write_fixed("originals/Main64RESULT.json", original, spec["original_result"])
        write_fixed("originals/Main64SHA256SUMS.json", original_sums_raw, identity(original_sums_raw))
        checker_pin = M["checker"]["executable"]
        require_identity(prior["checker"]["executable"], checker_pin, "original checker receipt")
        if prior["checker"]["source_commit"] != M["checker"]["source_commit"]:
            raise RuntimeError("Original official checker source commit differs")
        checker_input = artifact_file(M["checker"]["artifact_path"])
        require_identity(file_identity(checker_input), checker_pin, "original checker binary")
        require_identity(file_identity(checker_input), original_sums[M["checker"]["artifact_path"]], "original checker checksum")
        executable = out / "runtime" / "lean4checker"
        shutil.copyfile(checker_input, executable)
        executable.chmod(0o755)
        require_identity(file_identity(executable), checker_pin, "copied original checker")
        protected.append((executable, checker_pin))
        checker_source = artifact_file(M["checker"]["source_artifact_path"])
        require_identity(file_identity(checker_source), M["checker"]["source_main"], "original checker source")
        require_identity(file_identity(checker_source), original_sums[M["checker"]["source_artifact_path"]], "checker source checksum")
        write_fixed("runtime/Main.lean", checker_source.read_bytes(), M["checker"]["source_main"])
        command("install-original-toolchain", ["elan", "toolchain", "install", M["toolchain"]])
        version = command("lean-version", ["lean", "--version"]).decode().strip()
        if version != M["lean_version_exact"]:
            raise RuntimeError("Original Lean runtime version differs")
        sysroot = pathlib.Path(command("lean-prefix", ["lean", "--print-prefix"]).decode().strip()).resolve(strict=True)
        compiler = sysroot / "bin" / "lean"
        runtime = {"lean_executable": compiler, "Std_object": sysroot / "lib" / "lean" / "Std.olean"}
        for key, path in runtime.items():
            require_identity(file_identity(path), M["runtime_pins"][key], "original runtime " + key)
            protected.append((path, M["runtime_pins"][key]))
        for key, path in (("compiler", compiler), ("checker", executable)):
            observed = file_identity(path)
            expected = P["runtime"][key]
            if observed["bytes"] != expected["bytes"] or observed["sha256"] != expected["sha256"]:
                raise RuntimeError("D13 original runtime identity differs")
        result["runtime_observed"] = {"version": version, "compiler": file_identity(compiler),
                                      "checker": file_identity(executable), "official_checker_rebuilt": False}
        for archive in S["archives"]:
            key = archive["key"]
            original_parts = json.loads(get_blob(archive["original_parts_manifest"], "archive-manifest:" + key))
            if original_parts["archive_bytes"] != archive["archive"]["bytes"] or original_parts["archive_sha256"] != archive["archive"]["sha256"]:
                raise RuntimeError("Original archive descriptor differs")
            if len(original_parts["parts"]) != len(archive["parts"]):
                raise RuntimeError("Original archive part count differs")
            archive_path = out / "archives" / (key + ".tar.gz")
            offset = 0
            with archive_path.open("xb") as fp:
                for index, part in enumerate(archive["parts"]):
                    old_part = original_parts["parts"][index]
                    old_git = old_part.get("git_blob_sha1") or old_part.get("git_blob_sha")
                    if part["index"] != index or part["offset"] != offset or part["identity"]["git_blob"] != old_git:
                        raise RuntimeError("Original archive part order differs")
                    if part["identity"]["bytes"] != old_part["bytes"] or part["identity"]["sha256"] != old_part["sha256"] or old_part.get("offset", offset) != offset:
                        raise RuntimeError("Original archive part identity differs")
                    raw = get_blob(part["identity"], "archive-part:" + key + ":" + str(index))
                    fp.write(raw)
                    offset += len(raw)
            require_identity(file_identity(archive_path), archive["archive"], "original full archive")
            archive_path.chmod(0o444)
            protected.append((archive_path, archive["archive"]))
            wanted = {}
            for p in S["providers"]:
                for kind in ("source", "object"):
                    route = p[kind+"_route"]
                    if route["kind"] == "archive" and route["archive"] == key:
                        member = route["member"]
                        checked_relative(member)
                        if member in wanted:
                            raise RuntimeError("Duplicate selected archive member")
                        wanted[member] = (p, kind)
            found = set()
            with tarfile.open(archive_path, "r:gz") as tar:
                for member in tar:
                    if member.name not in wanted:
                        continue
                    if member.name in found or not member.isfile():
                        raise RuntimeError("Selected archive member is duplicated or not regular")
                    p, kind = wanted[member.name]
                    if member.size != p[kind]["bytes"]:
                        raise RuntimeError("Selected original member size differs")
                    stream = tar.extractfile(member)
                    if stream is None:
                        raise RuntimeError("Selected original member is unreadable")
                    raw = stream.read(p[kind]["bytes"] + 1)
                    write_fixed("payload/" + p[kind+"_path"], raw, p[kind])
                    found.add(member.name)
            if found != set(wanted):
                raise RuntimeError("Selected original archive members are missing")
            result.setdefault("archive_restorations", []).append(
                {"key": key, "identity": file_identity(archive_path), "selected_members": sorted(found)})
            persist()
        restored = []
        for p in S["providers"]:
            for kind in ("source", "object"):
                route = p[kind+"_route"]
                if route["kind"] == "cache":
                    label = ("accepted-source:" if kind == "source" else "accepted-object-transport:") + p["module"]
                    raw = get_blob(route["identity"], label)
                    if kind == "object" and route["encoding"] != "raw":
                        compressed = base64.b64decode(b"".join(raw.split()), validate=True)
                        if route["encoding"] == "gzip-base64":
                            opener = gzip.GzipFile(fileobj=io.BytesIO(compressed), mode="rb")
                        elif route["encoding"] == "xz-base64":
                            opener = lzma.LZMAFile(io.BytesIO(compressed), mode="rb")
                        else:
                            raise RuntimeError("Unlisted original object encoding")
                        with opener as stream:
                            raw = stream.read(p["object"]["bytes"] + 1)
                    write_fixed("payload/" + p[kind+"_path"], raw, p[kind])
                elif route["kind"] != "archive":
                    raise RuntimeError("Unlisted original restoration route")
            source_path = out / "payload" / checked_relative(p["source_path"])
            object_path = out / "payload" / checked_relative(p["object_path"])
            require_identity(file_identity(source_path), p["source"], "restored original source")
            require_identity(file_identity(object_path), p["object"], "restored original object")
            if exact_imports(source_path.read_bytes()) != p["imports"]:
                raise RuntimeError("Original accepted source import header differs: " + p["module"])
            restored.append({"module": p["module"], "source": file_identity(source_path),
                             "object": file_identity(object_path), "imports": p["imports"],
                             "original_qualification_selector": p["historical_inventory_selector"],
                             "source_path": str(source_path), "object_path": str(object_path),
                             "accepted_rebuild": False, "accepted_replay": False})
        if len(restored) != 465:
            raise RuntimeError("Incomplete accepted provider restoration")
        write_json(out / "RESTORED_PROVIDERS.json", {
            "schema": "p196.d13-exact465-original-restoration.v1",
            "providers": restored, "original_closure": M["original_closure"],
            "original_routes": M["routes"], "historical_qualifications_preserved": True,
            "accepted_rebuilds": 0, "accepted_replays": 0})
        result["restored_providers"] = {"count": 465, "receipt": file_identity(out / "RESTORED_PROVIDERS.json")}
        original_driver = get_blob(M["original_driver"], "metadata:original_driver")
        if identity(original_driver)["git_blob"] != EXPECTED_DRIVER:
            raise RuntimeError("Original D13 driver differs")
        driver_path = write_fixed("native/run_native.py", original_driver, M["original_driver"])
        write_fixed("native/CLOSURE.json", raw_closure, M["original_closure"])
        execution_plan = json.loads(raw_plan)
        if "compiler" in execution_plan or "checker" in execution_plan:
            raise RuntimeError("Unexpected prebound original request")
        execution_plan["compiler"] = dict(P["runtime"]["compiler"], path=str(compiler))
        execution_plan["checker"] = dict(P["runtime"]["checker"], path=str(executable))
        stripped = {k: v for k, v in execution_plan.items() if k not in ("compiler", "checker")}
        if stripped != P:
            raise RuntimeError("Execution PLAN changed an original request field")
        execution_bytes = (json.dumps(execution_plan, indent=2) + "\n").encode()
        write_fixed("native/PLAN.json", execution_bytes, identity(execution_bytes))
        write_json(out / "EXECUTION_PLAN_BINDING.json", {
            "schema": "p196.d13-additive-runtime-path-binding.v1",
            "original_plan": M["original_plan"], "execution_plan": identity(execution_bytes),
            "added_fields": {"compiler": execution_plan["compiler"], "checker": execution_plan["checker"]},
            "original_fields_unchanged": True, "original_driver": M["original_driver"],
            "native_limits_unchanged": True, "source_commit": source_commit})
        for row in P["records"]:
            source = get_blob(row["source"], "new-source:" + row["module"])
            audit = get_blob(row["audit"], "new-audit:" + row["module"])
            if exact_imports(source) != row["imports"] or exact_imports(audit) != [row["module"]]:
                raise RuntimeError("Original new source or complete audit import header differs")
            source_relative = row["module"].replace(".", "/") + ".lean"
            write_fixed("native/sources/" + source_relative, source, dict(row["source"], git_blob=row["source"]["blob"]))
            write_fixed("native/audits/Audit" + str(row["index"]) + ".lean", audit, dict(row["audit"], git_blob=row["audit"]["blob"]))
        unchanged()
        result["status"] = "READY_ORIGINAL_DRIVER_NOT_YET_ENTERED"
        result["execution_plan"] = identity(execution_bytes)
        result["original_driver"] = file_identity(driver_path)
        persist()
        driver_log = out / "logs" / "original-d13-driver.log"
        invocation = {"command": [sys.executable, str(driver_path)], "cwd": str(native_root),
                      "started_at": now(), "original_driver": file_identity(driver_path),
                      "original_native_limits": P["limits"], "automatic_retries": 0}
        result["native_driver_invocations"] = 1
        result["status"] = "ORIGINAL_DRIVER_ENTERED"
        result["driver_invocation"] = invocation
        persist()
        started = time.monotonic()
        before_usage = resource.getrusage(resource.RUSAGE_CHILDREN)
        try:
            with driver_log.open("xb") as fp:
                process = subprocess.Popen([sys.executable, str(driver_path)], cwd=native_root,
                                           env=env, stdout=fp, stderr=subprocess.STDOUT)
                invocation["pid"] = process.pid
                persist()
                invocation["returncode"] = process.wait()
        finally:
            usage = resource.getrusage(resource.RUSAGE_CHILDREN)
            invocation.update(finished_at=now(), elapsed_seconds=time.monotonic()-started,
                              resource_usage={"user_seconds": usage.ru_utime-before_usage.ru_utime,
                                              "system_seconds": usage.ru_stime-before_usage.ru_stime,
                                              "children_maxrss_kib_cumulative": usage.ru_maxrss},
                              log=file_identity(driver_log) if driver_log.exists() else None)
            persist()
        state_path = native_root / "STATE.json"
        if not state_path.is_file():
            result["native_outcome"] = "NO_ORIGINAL_STATE_RECEIPT_OUTCOME_UNCONFIRMED"
            raise RuntimeError("Original driver returned without its original STATE receipt")
        state = json.loads(state_path.read_bytes())
        result["original_state"] = file_identity(state_path)
        result["original_state_status"] = state.get("status")
        for key, path in (("plan", native_root / "PLAN.json"),
                          ("closure", native_root / "CLOSURE.json"),
                          ("compiler", compiler), ("checker", executable)):
            observed = file_identity(path)
            if state[key] != {"bytes": observed["bytes"], "sha256": observed["sha256"]}:
                raise RuntimeError("Original STATE binding differs: " + key)
        if (state["schema"] != "p196.d13.independent-native-result.v2"
                or state["accepted_dependencies"] != 465 or state["new_targets"] != 4
                or state["new_endpoints"] != 7 or state["accepted_modules_recompiled"] != 0):
            raise RuntimeError("Original STATE scope differs")
        records = state["records"]
        if len(records) > 4:
            raise RuntimeError("Unexpected extra original native target")
        stage_names = ["strict_compile", "official_same_object_replay", "imported_types_and_axioms"]
        accepted = []
        for index, record in enumerate(records):
            row = P["records"][index]
            if record["index"] != row["index"] or record["module"] != row["module"] or record["source_blob"] != row["source"]["blob"]:
                raise RuntimeError("Original native target order or source differs")
            if record["source"] != {"bytes": row["source"]["bytes"], "sha256": row["source"]["sha256"]}:
                raise RuntimeError("Original native source receipt differs")
            stages = record["stages"]
            if [stage["stage"] for stage in stages] != stage_names[:len(stages)] or len(stages) > 3:
                raise RuntimeError("Original native stage order differs")
            obj = native_root / "lib" / (row["module"].replace(".", "/") + ".olean")
            src = native_root / "sources" / (row["module"].replace(".", "/") + ".lean")
            audit = native_root / "audits" / ("Audit" + str(row["index"]) + ".lean")
            expected_commands = [[str(compiler), "-j1", "-s65536", "-DwarningAsError=true", "-o", str(obj), str(src)],
                                 [str(executable), row["module"]],
                                 [str(compiler), "-j1", "-s65536", "-DwarningAsError=true", str(audit)]]
            for position, stage in enumerate(stages):
                if stage["command"] != expected_commands[position] or stage["limits"] != P["limits"]:
                    raise RuntimeError("Original command or per-stage limits differ")
                if stage["cwd"] != str(native_root / "sources") or stage["LEAN_PATH"] != str(native_root / "lib"):
                    raise RuntimeError("Original native context differs")
                if "log" in stage:
                    log_path = native_root / checked_relative(stage["log_path"])
                    observed = file_identity(log_path)
                    if stage["log"] != {"bytes": observed["bytes"], "sha256": observed["sha256"]}:
                        raise RuntimeError("Original stage log bytes differ")
            if record["status"] == "STRICT_REPLAY_IMPORTED_AUDIT_PASSED":
                if len(stages) != 3 or any(s["status"] != "PASSED" or s["exit_code"] != 0 or s["wall_timeout"] is not False for s in stages):
                    raise RuntimeError("A passed record lacks all three successful original stages")
                observed = file_identity(obj)
                exact_object = {"bytes": observed["bytes"], "sha256": observed["sha256"]}
                if record["object"] != exact_object or record["same_object"] is not True:
                    raise RuntimeError("Original accepted object differs")
                if stages[0]["object_before"] is not None or any(s["object_after"] != exact_object for s in stages) or any(s["object_before"] != exact_object for s in stages[1:]):
                    raise RuntimeError("Original same-object stage bindings differ")
                if record["endpoints"] != row["endpoints"] or set(record["axioms"]) != set(row["endpoints"]):
                    raise RuntimeError("Original complete endpoint audit differs")
                if any(set(used) - set(P["accepted_axioms"]) for used in record["axioms"].values()):
                    raise RuntimeError("Unpermitted axiom in original audit receipt")
                accepted.append({"index": row["index"], "module": row["module"],
                                 "source": row["source"], "audit": row["audit"],
                                 "object": observed, "endpoints": row["endpoints"],
                                 "axioms": record["axioms"], "original_record_index": index,
                                 "original_state": result["original_state"],
                                 "status": "STRICT_REPLAY_IMPORTED_AUDIT_PASSED"})
            elif index != len(records)-1:
                raise RuntimeError("Original driver continued after an incomplete target")
        result["observed_native_stage_count"] = sum(len(r["stages"]) for r in records)
        result["accepted_new_modules"] = accepted
        result["unentered_original_target_indexes"] = [r["index"] for r in P["records"][len(records):]]
        unchanged()
        result["protected_inputs_unchanged"] = True
        persist()
        if invocation.get("returncode") != 0 or state["status"] != "ALL_TARGETS_PASSED" or len(accepted) != 4:
            raise RuntimeError("Original D13 driver did not pass all four targets; original receipts are preserved")
        result["status"] = "ALL_FOUR_ORIGINAL_D13_TARGETS_PASSED"
        result["completed_at"] = now()
    except BaseException as error:
        result["status"] = "FAILED_OR_INTERRUPTED"
        result["failure"] = type(error).__name__ + ": " + str(error)
        result["failure_at"] = now()
        raise
    finally:
        try:
            unchanged()
            result["protected_inputs_unchanged"] = True
        except BaseException as error:
            result["protected_inputs_unchanged"] = False
            result["integrity_failure"] = type(error).__name__ + ": " + str(error)
            result["status"] = "FAILED_OR_INTERRUPTED"
        result["last_observed_at"] = now()
        persist()
        sums = {}
        for path in sorted(out.rglob("*")):
            if path.is_file() and path.name != "SHA256SUMS.json":
                sums[str(path.relative_to(out))] = file_identity(path)
        write_json(out / "SHA256SUMS.json", sums)
        print(json.dumps({"status": result["status"],
                          "original_native_invocations": result["native_driver_invocations"],
                          "accepted_new": len(result["accepted_new_modules"]),
                          "observed_native_stages": result["observed_native_stage_count"],
                          "accepted_provider_rebuilds": 0, "accepted_provider_replays": 0}), flush=True)
        if result.get("protected_inputs_unchanged") is False:
            raise RuntimeError("Protected original input identity changed")

if __name__ == "__main__":
    main()

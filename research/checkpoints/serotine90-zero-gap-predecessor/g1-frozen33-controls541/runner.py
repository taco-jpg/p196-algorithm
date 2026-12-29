#!/usr/bin/env python3
"""Restore the exact132 accepted providers and check only the frozen33 new modules."""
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
EXPECTED_MANIFEST = "2a9f62dd4ad11085525442e276d24dfe2615f42c"
EXPECTED_TARGETS = [["P196.Direct196Nongrowth.Earlier000TenElevenAncestorFifth","83a38dff6a69502be35cb90817e7cbe14c486be9","c4038ad7f538b5b3369966351a6ca5270cfa2119"],["P196.Direct196Nongrowth.Earlier000TenElevenFifth","76bbbf9e4d4137b60ef3bbcfc022cfcb432c6445","ee9f74be3d627a73cd1de683b20e9824555f17a3"],["P196.Direct196Nongrowth.Earlier000TenElevenGrowingAncestorFifth","481ca6c2c682c0c64f29f80be6ecccfa5aba87fe","8eae677243c13aee1fba7e6afd39e825d90d6af3"],["P196.Direct196Nongrowth.TerminalTenBadFifth","033ec29ac21074e8674864b64f3887424c376ec9","a4710b35c64f2dead15ec39ebdabd679ca31a4a2"],["P196.Direct196Nongrowth.TerminalTenFourNineObstruction","08219724fd2ae25af6c30d6d605c53e20f479cfd","0d760e1c76358f4196b25222ae4b0747c88d35bb"],["P196.Direct196Nongrowth.TerminalTenSixHighObstruction","b909fbff2d7e3fc9865b0ac392019565c2ea9bfe","0d6f702bca792f85dd9193e08a3dc5d761a352d5"],["P196.Direct196Nongrowth.TerminalTenTwelveSixthPorts","a23e3186e7e395ce7f21ed54db5c95bc94dce1e4","2e7c6a37707f4d5460fa94069fd5b4d2fb5ca6f8"],["P196.Direct196Nongrowth.Earlier000TenFourthFiveObstruction","480e72c2b1c668d02faf4343eda759f432bb848f","9f576dbdc2e226c252a5ab62e59349ca4966a23c"],["P196.Direct196Nongrowth.Earlier000TenFourthFourSeed","f75bb8931571ddf7791c447ac753018df255147e","27194b84b7a62245e6c9ab6100de09084c429ccc"],["P196.Direct196Nongrowth.Earlier000TenFourthOnePhysical","dc85faa4db622f457428e524d051f6f8fcdcd144","97dbc67e67413107d4cc10f84c1b964f08bb917b"],["P196.Direct196Nongrowth.Earlier000TenOneTwelveOlderPhysical","e09da57ff1af2089ab2a856f156fcf6cb4c9be80","59d2ea1b67c987e546f816a9d2435c7fb5fb9de7"],["P196.Direct196Nongrowth.Earlier000Terminal100TenElevenFifth","dcc73dc79b6438f8295c8157accaf9440de7934c","d56cd4dbe27dec4cc8b6c7ea08d170a79ff6331c"],["P196.Direct196Nongrowth.TerminalTenFifteenEighteenObstruction","90799de26fa4bc304eb9063d73e68b44b103c3fe","b549bdff145d410cabc81808d7c7b2164281fb2f"],["P196.Direct196Nongrowth.TerminalTenThreeSixthObstruction","92bcc6b9abedd2978fa37b9e790e8395723cd8b0","ea4558c5245a57c2882e1d6a13878d5c81ebd6e1"],["P196.Direct196Nongrowth.Earlier000TenAncestorSeventeenCarry","759c2dc8da0a83053fcaf1947f586a0614e40c61","ad99f6a974dae9c48a34f47791bc2fb1f6297508"],["P196.Direct196Nongrowth.Earlier000TenFourthSixObstruction","15b99d13b94880179d17e7704c7d9d517fc897c3","4eece3a3d2f7c30f12d06fd16832c380d5d4cf4b"],["P196.Direct196Nongrowth.Earlier000TenFourthThirteenObstruction","819b6dcff71e47005dda9b10be92a59132b262a2","dca2682aad511a21b3664b156e6f9ae9221690ce"],["P196.Direct196Nongrowth.Earlier000TenFourthThreeObstruction","4e17d50d953ad01d893d0a8445d4f8ea956ea8aa","67c28c139e05abeedef67d9045b7ae79006ca415"],["P196.Direct196Nongrowth.Earlier000TenThreeAncestorSeventh","d528c2b2cbe3d30d89386d8281033ba9db4cd7a4","40dee797287b075236c77796e5310ad81e499b97"],["P196.Direct196Nongrowth.Earlier000Terminal100TenElevenAncestorFifth","b95d797ef6adcc5b999d16d18f2fe50d1bb5c754","043714605530933e3046f56549e98edd2f5f7cf6"],["P196.Direct196Nongrowth.TerminalTenOneFifthPhysical","406bae986e37aa9e9f5859ae69ad2a598efdb2da","f0f02ab92566498d9fb38d2b1b586b20fdc7c1f0"],["P196.Direct196Nongrowth.Earlier000TenFourthFifteenObstruction","d2bfe52d823fc5c23405594459c81af2f9de6af3","56945249f7326b80682e37d8f0c257045750c8b6"],["P196.Direct196Nongrowth.Earlier000TenFourthTwelveObstruction","f7ab8e1f0b17871a0faa37b88029f3e047fad2cc","8074529a09258afa88b73535bef84dda03b87a32"],["P196.Direct196Nongrowth.Earlier000Terminal100TenElevenGrowingAncestor","011eb7ed39f2807634164f9511104307a3af4cb2","9657e98430450fd0e5a391b6ca040058fd688389"],["P196.Direct196Nongrowth.Earlier000Terminal100TenFourExcluded","5b57d53ae5b369d41d7d5a4d321a0c5a0f80efca","5c9867980291e74dd42e21a0c82ababfd6d4285d"],["P196.Direct196Nongrowth.Earlier000Terminal100TenOneAncestorSixth","172187d9741de1e2194b366fb8e91392f3cb0eeb","f6111fba1851226c461751bcd6d821d41fb3a4a4"],["P196.Direct196Nongrowth.Earlier000Terminal100TenSixExcluded","a03df9c4044f5fb2272cad26196e2066bc3ede1f","685d7048f1c9b61df84d190af5d4510b0f3f7e06"],["P196.Direct196Nongrowth.Earlier000Terminal100TenTwelveExcluded","a772da7d951203380204a09d9ca5c40be32b182c","364c6e31048b8bcd774f07c5641493028b056094"],["P196.Direct196Nongrowth.Earlier000Terminal100TenFifteenExcluded","a81f262b520dce3894b62b72848e1352d8efa2ab","31844e66a7877fd337d2b431e8cee223158fd5f9"],["P196.Direct196Nongrowth.Earlier000Terminal100TenThreeExcluded","c3c7985ec08ba4a8b867337c16d31efd6ff58070","6145539efb90a9a0a516d6332d15388ec9db56ff"],["P196.Direct196Nongrowth.Earlier000Terminal100TenBadFifthExcluded","5f82aa8a22ef2112b583df489d3d26657827fe4e","6ff33cb5b752aad4affeb57efbd76c6400701107"],["P196.Direct196Nongrowth.Earlier000Terminal100TenOneFifth","0068000082a9c85d43310bf9274da970d0e3d617","0c5e0d4bed2e2f6890a2fb06170a9cd97ef4a9c0"],["P196.Direct196Nongrowth.Earlier000Terminal100TenOneTwelveExcluded","804e0ada86aa30b59996e2482398591ea8a823a8","75c9c7c6c5f1ed2ecf17710651c86a622cdc7a6a"]]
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
    parser.add_argument("--legacy-donor", type=pathlib.Path, required=True)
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
        raise RuntimeError("Exact frozen33 selections differ")
    providers = M["providers"]
    supplemental = M["supplemental_providers"]
    if len(providers) != 127 or len(supplemental) != 5 or len(targets) != 33:
        raise RuntimeError("Exact accepted dependency closure differs")
    if len({p["module"] for p in providers + supplemental}) != 132:
        raise RuntimeError("Duplicate accepted provider")
    if sum(len(t["axiom_endpoints"]) for t in targets) != 74:
        raise RuntimeError("Frozen complete endpoint roster differs")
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
    if M["donor"] != M["donors"]["MAIN64"]:
        raise RuntimeError("Checker donor differs from original Main64")
    if {k: (d["run_id"], d["artifact"]["id"]) for k, d in M["donors"].items()} != {
            "MAIN64": (52501904599, 18135378743),
            "LEGACY158": (52498868445, 18135317730)}:
        raise RuntimeError("Wrong original hosted donors")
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
    donors = {"MAIN64": donor, "LEGACY158": args.legacy_donor.resolve(strict=True)}
    if len(set(donors.values())) != 2:
        raise RuntimeError("Original donor directories must be distinct")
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
        "schema": "p196.g1-thirty-three-original-provider-hosted-result.v1", "status": "STARTED_NOT_VERIFIED",
        "source_commit": source_commit, "source_ref": actual_ref,
        "run_id": os.environ.get("GITHUB_RUN_ID"), "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "started_at": now(), "manifest": identity(raw_manifest), "donor": M["donor"],
        "donors": M["donors"], "frozen_selection": M["frozen_selection"],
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


    def artifact_file(relative, donor_key="MAIN64"):
        root = donors[donor_key]
        path = root / relative
        resolved = path.resolve(strict=True)
        if not resolved.is_relative_to(root) or path.is_symlink() or not path.is_file():
            raise RuntimeError("Invalid artifact file: " + donor_key + ":" + relative)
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
                                        (provider["archive_manifest"], "accepted-archive-manifest:" + provider["module"]),
                                        (provider["carrier_receipt"], "accepted-carrier-receipt:" + provider["module"])])
                for i, part in enumerate(provider["parts"]):
                    required_inputs.append((part, "accepted-part:" + provider["module"] + ":" + str(i)))
        required_inputs.append((M["driver"]["identity"], "existing-three-gate-driver"))
        for key, spec in M["donors"].items():
            required_inputs.append((spec["original_result"], "original-donor-result:" + key))
        for key, pin in M["frozen_selection"].items():
            required_inputs.append((pin, "frozen-selection:" + key))
        expected_entries = []
        entries_by_blob = {}
        for pin, label in required_inputs:
            key = pin["git_blob"]
            if key in entries_by_blob:
                entry = entries_by_blob[key]
                require_identity(entry, pin, "shared exact cache identity")
                if label in entry["labels"]:
                    raise RuntimeError("Duplicate cache label")
                entry["labels"].append(label)
            else:
                entry = {name: pin[name] for name in ("bytes", "git_blob", "sha256")}
                entry.update(labels=[label], path=key + ".txt")
                expected_entries.append(entry)
                entries_by_blob[key] = entry
        if cache_index != {"schema": "p196.g1-thirty-three-original-provider-cache.v1",
                           "entries": expected_entries} or len(expected_entries) != 258:
            raise RuntimeError("Exact258-file cache roster differs")
        if len(required_inputs) != 259 or M["input_cache"]["expected_entries"] != 258 or M["input_cache"]["expected_labels"] != 259:
            raise RuntimeError("Frozen cache role counts differ")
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
        frozen_providers = json.loads(get_blob(M["frozen_selection"]["providers"], "frozen-selection:providers"))["providers"]
        frozen_targets = json.loads(get_blob(M["frozen_selection"]["targets"], "frozen-selection:targets"))["targets"]
        frozen_journal = json.loads(get_blob(M["frozen_selection"]["journal"], "frozen-selection:journal"))
        frozen_packet = json.loads(get_blob(M["frozen_selection"]["packet"], "frozen-selection:packet"))
        frozen_by_module = {p["module"]: p for p in frozen_providers}
        selected_by_module = {p["module"]: p for p in providers + supplemental}
        if len(frozen_by_module) != 132 or set(frozen_by_module) != set(selected_by_module):
            raise RuntimeError("Frozen132 accepted module set differs")
        for module, provider in selected_by_module.items():
            old = frozen_by_module[module]
            for kind in ("source", "object", "audit", "trace"):
                if old.get(kind) is None:
                    if kind in provider:
                        raise RuntimeError("Unexpected accepted provider member")
                else:
                    require_identity(provider[kind], old[kind], "frozen accepted " + module + ":" + kind)
            if provider["imports"] != old["imports"]:
                if old["object_route"]["kind"] != "PUBLISHED_GZIP_BASE64_OBJECT" or old["imports"] != [] or provider["imports"] != ["Std"]:
                    raise RuntimeError("Accepted project import projection differs")
        if len(frozen_targets) != 33:
            raise RuntimeError("Frozen33 target count differs")
        available = set(selected_by_module)
        graph = {p["module"]: list(p["imports"]) for p in providers + supplemental}
        for ordinal, (target, old) in enumerate(zip(targets, frozen_targets)):
            if target["module"] != old["module"] or old["ordinal"] != ordinal + 1:
                raise RuntimeError("Frozen target order differs")
            for kind in ("source", "audit"):
                if target[kind]["git_blob"] != old[kind]:
                    raise RuntimeError("Frozen target source/audit changed")
                require_identity(target[kind], old[kind + "_identity"], "frozen target " + kind)
            if target["axiom_endpoints"] != old["endpoints"] or target["source_peer"] != old["peer"]:
                raise RuntimeError("Frozen endpoint or existing peer differs")
            source_bytes = get_blob(target["source"], target["module"] + ":source")
            audit_bytes = get_blob(target["audit"], target["module"] + ":audit")
            source_imports = re.findall(r"^import ([^\n]+)$", source_bytes.decode("utf-8"), re.MULTILINE)
            audit_imports = re.findall(r"^import ([^\n]+)$", audit_bytes.decode("utf-8"), re.MULTILINE)
            if source_imports != target["imports"] or audit_imports != [target["module"]]:
                raise RuntimeError("Full frozen target import header differs")
            if sorted(source_imports) != sorted(old["requires_pending"] + old["requires_accepted"] + old["standard_imports"]):
                raise RuntimeError("Frozen target dependency selection differs")
            if target["module"] in available or any(name not in available | {"Std", "Lean"} for name in source_imports):
                raise RuntimeError("Frozen first-native dependency order is incomplete")
            graph[target["module"]] = list(source_imports)
            available.add(target["module"])
        reachable = set()
        def visit(module):
            if module in reachable:
                return
            reachable.add(module)
            for name in graph[module]:
                if name in graph:
                    visit(name)
                elif name not in {"Std", "Lean"}:
                    raise RuntimeError("Missing recursive accepted import")
        visit(targets[-1]["module"])
        if reachable != set(graph) or len(reachable) != 165:
            raise RuntimeError("Exact complete165-node closure differs")
        result["frozen_selection_observed"] = {
            "providers": 132, "new_modules": 33, "endpoints": 74,
            "reachable_project_modules": 165, "journal_preserved": True,
            "root_pre_activation_journal_check_required": True}
        priors = {}
        donor_sums = {}
        result["artifact_metadata_by_donor"] = {}
        result["original_results"] = {}
        for key, spec in M["donors"].items():
            artifact = api_json("GET", "/actions/artifacts/" + str(spec["artifact"]["id"]), "original-" + key)
            for field in ("id", "name", "size_in_bytes", "digest"):
                if artifact[field] != spec["artifact"][field]:
                    raise RuntimeError("Original artifact metadata differs: " + key + ":" + field)
            if artifact["expired"] is not False:
                raise RuntimeError("Original artifact is expired: " + key)
            if artifact["workflow_run"]["id"] != spec["run_id"] or artifact["workflow_run"]["head_sha"] != spec["source_commit"]:
                raise RuntimeError("Artifact source-run identity differs: " + key)
            original = get_blob(spec["original_result"], "original-donor-result:" + key)
            donor_result = artifact_file("RESULT.json", key).read_bytes()
            require_identity(identity(donor_result), spec["original_result"], "original artifact RESULT:" + key)
            if donor_result != original:
                raise RuntimeError("Artifact RESULT differs from published exact original")
            prior_dir = out / "prior-run" / key
            prior_dir.mkdir(parents=True, exist_ok=False)
            (prior_dir / "RESULT.json").write_bytes(original)
            protected.append((prior_dir / "RESULT.json", spec["original_result"]))
            old = json.loads(original)
            if int(old["run_id"]) != spec["run_id"] or old["source_commit"] != spec["source_commit"]:
                raise RuntimeError("Original RESULT source identity differs")
            if old["status"] != spec["original_result_status"]:
                raise RuntimeError("Original donor status differs")
            sums_raw = artifact_file("SHA256SUMS.json", key).read_bytes()
            donor_sums[key] = json.loads(sums_raw)
            (prior_dir / "SHA256SUMS.json").write_bytes(sums_raw)
            protected.append((prior_dir / "SHA256SUMS.json", identity(sums_raw)))
            priors[key] = old
            result["artifact_metadata_by_donor"][key] = artifact
            result["original_results"][key] = {
                "result": identity(original), "checksums": identity(sums_raw)}
        prior = priors["MAIN64"]
        original_sums = donor_sums["MAIN64"]
        result["original_result"] = M["donors"]["MAIN64"]["original_result"]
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
            donor_key = provider["donor_key"]
            original_prior = priors[donor_key]
            matches = [x for x in original_prior[provider["receipt_array"]] if x["module"] == provider["module"]]
            if matches != [provider["accepted_receipt"]]:
                raise RuntimeError("Original accepted provider row differs")
            accepted = matches[0]
            if provider["receipt_array"] == "accepted_providers":
                if accepted["recompiled"] is not False or accepted["replayed"] is not False:
                    raise RuntimeError("Unexpected original provider restoration flags")
                if not accepted["object_path"].endswith("/" + provider["object"]["artifact_path"]):
                    raise RuntimeError("Original inherited object member path differs")
            elif provider["receipt_array"] == "modules":
                if donor_key != "MAIN64" or provider["module"] != "P196.Direct196Nongrowth.Earlier000HighThirteenFifthObstruction":
                    raise RuntimeError("Unlisted original newly accepted module")
                if any(accepted[name] != "PASS" for name in ("compile", "official_replay", "imported_full_audit")):
                    raise RuntimeError("Original newly accepted module lacks all gates")
                leaf = provider["module"].split(".")[-1]
                stages = [x for x in original_prior["native_stages"] if x["stage"].startswith(leaf + "-")]
                if stages != provider["original_stages"] or [x["stage"] for x in stages] != [
                        leaf + "-compile", leaf + "-official-replay", leaf + "-imported-audit"]:
                    raise RuntimeError("Original newly accepted gate records differ")
                if any(x["returncode"] != 0 or x.get("timeout") for x in stages):
                    raise RuntimeError("Original newly accepted stage failed")
                argv = stages[0]["command"]
                if argv.count("-o") != 1 or not argv[argv.index("-o") + 1].endswith("/" + provider["object"]["artifact_path"]):
                    raise RuntimeError("Original compiled object member path differs")
                if any(not set(v).issubset(set(M["allowed_axioms"])) for v in accepted["observed_axioms"].values()):
                    raise RuntimeError("Original newly accepted axiom set differs")
            else:
                raise RuntimeError("Unlisted original receipt selector")
            members = {}
            for kind in ("source", "object", "audit", "trace"):
                if kind not in provider:
                    continue
                pin = provider[kind]
                require_identity(pin, accepted[kind], "original receipt " + kind)
                if kind in ("object", "trace"):
                    path = artifact_file(pin["artifact_path"], donor_key)
                    require_identity(file_identity(path), pin, "original artifact provider " + kind)
                    require_identity(file_identity(path), donor_sums[donor_key][pin["artifact_path"]], "original artifact checksum")
                    members[kind] = path.read_bytes()
                else:
                    members[kind] = get_blob(pin, "accepted-" + kind + ":" + provider["module"])
            if "trace" in members:
                h = hashlib.sha256(M["toolchain"].encode())
                h.update(members["object"])
                h.update(members["trace"])
                if h.hexdigest() != provider["object_trace_key"]:
                    raise RuntimeError("Original provider object/trace key differs")
            restored_providers.append(restore_members(provider, members, {
                "kind": "original-actions-artifact", "donor": donor_key,
                "original_result": M["donors"][donor_key]["original_result"],
                "receipt_array": provider["receipt_array"],
                "historical_full_audit_not_invented": True}))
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
            if provider["restoration"] == "published-exact-original-zip-member":
                descriptor = json.loads(get_blob(provider["carrier"], "accepted-carrier:" + provider["module"]))
                if descriptor["archive"] != provider["archive"] or descriptor["parts"] != provider["parts"]:
                    raise RuntimeError("Original carrier descriptor differs")
                if [x["index"] for x in provider["parts"]] != list(range(len(provider["parts"]))):
                    raise RuntimeError("Original carrier part order differs")
                parts = [get_blob(part, "accepted-part:" + provider["module"] + ":" + str(i))
                         for i, part in enumerate(provider["parts"])]
                archive = base64.b64decode(b"".join(parts), validate=True)
                require_identity(identity(archive), provider["archive"], "original complete published ZIP")
                original_manifest = json.loads(get_blob(provider["archive_manifest"], "accepted-archive-manifest:" + provider["module"]))
                listed = {x["path"]: x for x in original_manifest["members"]}
                if len(listed) != original_manifest["member_count"]:
                    raise RuntimeError("Original archive manifest has duplicate members")
                object_name = provider["object_member"]
                receipt_name = provider["receipt_member"]
                with zipfile.ZipFile(io.BytesIO(archive)) as z:
                    if len(z.namelist()) != len(set(z.namelist())) or set(z.namelist()) != set(listed):
                        raise RuntimeError("Original ZIP member roster differs")
                    def read_original_member(name, expected):
                        require_identity(listed[name], expected, "original ZIP manifest member")
                        info = z.getinfo(name)
                        if info.is_dir() or info.file_size != expected["bytes"] or ((info.external_attr >> 16) & 0o170000) == 0o120000:
                            raise RuntimeError("Original ZIP member type or size differs")
                        raw = z.read(name)
                        require_identity(identity(raw), expected, "original ZIP member")
                        return raw
                    members["object"] = read_original_member(object_name, provider["object"])
                    carrier_raw = get_blob(provider["carrier_receipt"], "accepted-carrier-receipt:" + provider["module"])
                    if read_original_member(receipt_name, provider["carrier_receipt"]) != carrier_raw:
                        raise RuntimeError("Original zipped receipt differs from exact published receipt")
                if provider["acceptance_kind"] == "ORIGINAL_THREE_GATES":
                    if carrier_raw != raw_receipt:
                        raise RuntimeError("Original complete carrier receipt differs")
                elif provider["acceptance_kind"] == "SAME_OBJECT_ORIGINAL_TWO_GATES_PLUS_FINAL_AUDIT":
                    original_partial = json.loads(carrier_raw)
                    if original_partial != provider["carrier_receipt_value"] or original_partial["status"] != "FAILED_OR_INTERRUPTED":
                        raise RuntimeError("Original partial acceptance history differs")
                    require_identity(provider["carrier_receipt"], receipt["original_result"]["identity"], "final audit links original receipt")
                    if original_partial["module"] != provider["module"] or original_partial["source"] != receipt["source"] or original_partial["object"] != receipt["object"]:
                        raise RuntimeError("Final audit does not retain the same original source/object")
                    if original_partial["stages"][:2] != receipt["stages"][:2]:
                        raise RuntimeError("Completed original compile/replay receipts changed")
                    if len(original_partial["stages"]) != 3 or original_partial["stages"][2] != receipt["original_failed_audit"]:
                        raise RuntimeError("Original failed audit qualification changed")
                    if original_partial["stages"][2]["returncode"] == 0:
                        raise RuntimeError("Original audit failure was not preserved")
                    if receipt["new_native_stages"] != [receipt["stages"][2]] or receipt["reused_successful_stages"] != 2:
                        raise RuntimeError("Final audit-only receipt composition differs")
                    if receipt["source_compile_invocations"] != 0 or receipt["official_replay_invocations"] != 0 or receipt["completed_stage_repeats"] != 0:
                        raise RuntimeError("Historical completed stages were repeated")
                else:
                    raise RuntimeError("Unlisted original acceptance composition")
            elif provider["restoration"] == "original-hosted-gzip-base64":
                wire = get_blob(provider["transport"], "accepted-transport:" + provider["module"])
                compressed = base64.b64decode(wire.strip(), validate=True)
                with gzip.GzipFile(fileobj=io.BytesIO(compressed), mode="rb") as stream:
                    members["object"] = stream.read(provider["object"]["bytes"] + 1)
                require_identity(identity(members["object"]), provider["object"], "original hosted object transport")
            else:
                raise RuntimeError("Unlisted original object restoration mode")
            restored_providers.append(restore_members(provider, members, provider["restoration"]))
        if len(restored_providers) != 132:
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
            "schema": "p196.g1-thirty-three-authenticated-context.v1",
            "status": "AUTHENTICATED_ACCEPTED_PROVIDER_RESTORATION",
            "LEAN_PATH": str(out / "context" / "lib"), "provider_count": 132,
            "providers": restored_providers, "donors": M["donors"],
            "frozen_selection": M["frozen_selection"],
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
                raise RuntimeError("Selected frozen33 imports differ")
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
                "attempt": "hosted-g1-frozen33-first-" + str(ordinal) + "-" +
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
                raise RuntimeError("First required frozen33 target failed; remaining targets stay uninvoked")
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
            raise RuntimeError("Frozen33 first-native batch includes a failure; originals retained")
        result["status"] = "PASS_G1_FROZEN33_FIRST_NATIVE_BATCH"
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

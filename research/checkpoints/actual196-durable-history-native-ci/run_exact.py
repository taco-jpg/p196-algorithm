#!/usr/bin/env python3
"""Exact original Lean inputs; restore accepted objects; preserve every new result."""
import base64, hashlib, json, os, pathlib, re, resource, shutil, subprocess, sys, time, urllib.request
REPO = "taco-jpg/p196-algorithm"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = ["-j1", "-DautoImplicit=false", "-DElab.async=false", "-DwarningAsError=true"]
BASE = pathlib.Path(os.environ["RUNNER_TEMP"]) / "p196-root95-durable"
OUT = pathlib.Path(os.environ["RUNNER_TEMP"]) / "p196-root95-evidence"
BASE.mkdir(parents=True, exist_ok=False)
OUT.mkdir(parents=True, exist_ok=False)
MANIFEST_FILE = pathlib.Path(sys.argv[1])
MANIFEST = json.loads(MANIFEST_FILE.read_text())
TOKEN = os.environ.get("P196_CI_TOKEN", "")
QUOTA_WAIT_SECONDS = 0.0
CPU = min(os.sched_getaffinity(0))
CONTEXT = BASE / "context"
CONTEXT.mkdir()
STATE = {"schema": "p196-root95-durable-state-v1", "head": os.environ.get("GITHUB_SHA"),
         "run_id": os.environ.get("GITHUB_RUN_ID"), "attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
         "status": "STARTED", "targets": [], "accepted_provider_builds": 0, "accepted_provider_replays": 0}
def pin_bytes(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(("blob " + str(len(data)) + "\0").encode() + data).hexdigest()}
def pin(path):
    return pin_bytes(pathlib.Path(path).read_bytes())
def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2) + "\n")
def save_state():
    write_json(OUT / "STATE.json", STATE)
def checked(data, expected):
    actual = pin_bytes(data)
    assert all(actual[k] == expected[k] for k in ["bytes", "sha256", "git_blob"]), (actual, expected)
    return actual
def fetch_blob(spec, repo=REPO):
    sha = spec["git_blob"]
    assert re.fullmatch("[0-9a-f]{40}", sha)
    headers = {"Accept": "application/vnd.github+json", "User-Agent": "P196-exact-input-recovery"}
    if repo == REPO and TOKEN:
        headers["Authorization"] = "Bearer " + TOKEN
    req = urllib.request.Request("https://api.github.com/repos/" + repo + "/git/blobs/" + sha, headers=headers)
    request_record = {"repository": repo, "git_blob": sha, "bytes": spec["bytes"], "url": req.full_url}
    write_json(OUT / "LAST_FETCH.json", request_record)
    global QUOTA_WAIT_SECONDS
    for network_attempt in range(2):
        try:
            with urllib.request.urlopen(req, timeout=120) as response:
                value = json.load(response)
            break
        except urllib.error.HTTPError as error:
            details = {**request_record, "http_status": error.code, "network_attempt": network_attempt,
                       "response_body": error.read(32768).decode("utf-8", errors="replace"),
                       "rate_limit": {k: error.headers.get(k) for k in ["X-RateLimit-Limit", "X-RateLimit-Remaining", "X-RateLimit-Reset", "Retry-After"]}}
            write_json(OUT / "HTTP_FAILURE.json", details)
            reset = error.headers.get("X-RateLimit-Reset", "")
            quota = error.code in [403, 429] and error.headers.get("X-RateLimit-Remaining") == "0"
            if not (network_attempt == 0 and quota and reset.isdigit()):
                raise
            reset_deadline = int(reset) + 2
            delay = max(0, reset_deadline - time.time())
            if QUOTA_WAIT_SECONDS + delay > 3602:
                raise
            QUOTA_WAIT_SECONDS += delay
            write_json(OUT / "RATE_LIMIT_WAIT.json", {**request_record, "status": "WAIT_FOR_SERVER_RESET",
                       "observed_at": time.time(), "reset_epoch": int(reset), "retry_after_epoch": reset_deadline,
                       "total_planned_wait_seconds": QUOTA_WAIT_SECONDS, "maximum_total_wait_seconds": 3602,
                       "network_retries_per_blob": 1, "permissions_changed": False})
            print(json.dumps({"status": "WAIT_FOR_GITHUB_RATE_RESET", "seconds": delay, "git_blob": sha}), flush=True)
            wait_deadline = time.monotonic() + delay
            while time.monotonic() < wait_deadline:
                time.sleep(max(0, min(30, wait_deadline - time.monotonic())))
    assert value["sha"] == sha and value["encoding"] == "base64"
    data = base64.b64decode(value["content"], validate=False)
    checked(data, spec)
    return data
def put(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    assert not path.exists(), str(path)
    path.write_bytes(data)
def clean_env(sysroot, lean_path=None, tmp=None):
    env = {k: os.environ[k] for k in ["HOME", "USER", "LOGNAME"] if k in os.environ}
    env.update({"PATH": str(sysroot / "bin") + ":/usr/bin:/bin", "LEAN_SYSROOT": str(sysroot),
                "LC_ALL": "C", "LEAN_NUM_THREADS": "1", "KERNEL_REPLAY_JOBS": "1", "KERNEL_REPLAY_BATCH_SIZE": "1"})
    if lean_path is not None:
        env["LEAN_PATH"] = str(lean_path)
    if tmp is not None:
        env["TMPDIR"] = str(tmp)
    return env
def command(kind, argv, cwd, env, dest, memory=3 * 1024**3, wall=300):
    dest.mkdir(parents=True, exist_ok=True)
    def limits():
        os.sched_setaffinity(0, {CPU})
        resource.setrlimit(resource.RLIMIT_AS, (memory, memory))
        resource.setrlimit(resource.RLIMIT_STACK, (64 * 1024**2, 64 * 1024**2))
        resource.setrlimit(resource.RLIMIT_CPU, (300, 300))
    stdout = dest / (kind + ".stdout.log")
    stderr = dest / (kind + ".stderr.log")
    started = time.monotonic()
    timed_out = False
    with stdout.open("wb") as out, stderr.open("wb") as err:
        process = subprocess.Popen(argv, cwd=cwd, env=env, stdout=out, stderr=err, preexec_fn=limits)
        write_json(dest / (kind + ".started.json"), {"command": argv, "cwd": str(cwd), "pid": process.pid,
                   "wall_start": time.time(), "cpu": CPU, "address_space_bytes": memory,
                   "cpu_seconds": 300, "wall_seconds": wall, "environment": {k: v for k, v in env.items() if k not in ["HOME", "USER", "LOGNAME"]}})
        try:
            code = process.wait(timeout=wall)
        except subprocess.TimeoutExpired:
            timed_out = True
            process.kill()
            code = process.wait()
    text = stdout.read_text(errors="replace") + "\n" + stderr.read_text(errors="replace")
    axioms = {}
    for name, values in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
        assert name not in axioms
        axioms[name] = [v.strip() for v in values.split(",") if v.strip()]
    for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
        assert name not in axioms
        axioms[name] = []
    receipt = {"kind": kind, "command": argv, "cwd": str(cwd), "returncode": code, "timed_out": timed_out,
               "elapsed_seconds": time.monotonic() - started, "stdout": pin(stdout), "stderr": pin(stderr),
               "observed_axioms": axioms, "only_permitted_axioms": all(set(v) <= ALLOWED for v in axioms.values()),
               "cpu": CPU, "address_space_limit_bytes": memory, "wall_seconds_limit": wall}
    write_json(dest / (kind + ".process.json"), receipt)
    return receipt, text
def imports(text):
    return [name for line in text.splitlines() if line.startswith("import ") for name in line[7:].split()]

def runtime():
    spec = MANIFEST["runtime"]
    manifest_data = fetch_blob(spec["manifest"])
    put(OUT / "runtime" / "runtime_manifest.json", manifest_data)
    original = json.loads(manifest_data)
    assert original["official_asset_id"] == 250981932
    assert original["archive"] == spec["archive"]
    archive = BASE / original["archive"]["name"]
    request = urllib.request.Request(original["official_url"], headers={"User-Agent": "P196-exact-runtime-recovery"})
    with urllib.request.urlopen(request, timeout=180) as response, archive.open("wb") as output:
        shutil.copyfileobj(response, output, 1024 * 1024)
    archive_pin = pin(archive)
    assert archive_pin["bytes"] == spec["archive"]["bytes"]
    assert archive_pin["sha256"] == spec["archive"]["sha256"]
    sdk = BASE / "sdk"
    sdk.mkdir()
    subprocess.run(["tar", "--zstd", "-xf", str(archive), "-C", str(sdk)], check=True, timeout=180)
    sysroot = sdk / "lean-4.19.0-linux"
    checked_files = []
    for row in original["files"]:
        if row["type"] != "file":
            continue
        rel = row["path"]
        if not (rel.endswith(".olean") or ".so" in rel or rel == "bin/lean"):
            continue
        current = pin(sysroot / rel)
        assert current["bytes"] == row["bytes"] and current["sha256"] == row["sha256"], rel
        checked_files.append({"path": rel, **current})
    assert len(checked_files) == 1491
    for rel, sha in original["pinned_executables"].items():
        assert pin(sysroot / rel)["sha256"] == sha
    version = subprocess.run([str(sysroot / "bin/lean"), "--version"], cwd=BASE,
                             env=clean_env(sysroot), capture_output=True, check=True, timeout=30)
    assert version.stdout.decode().strip() == original["version"]
    checker_root = BASE / "lean4checker"
    checker_root.mkdir()
    for source in spec["checker_sources"]:
        put(checker_root / source["path"], fetch_blob(source, "leanprover/lean4checker"))
    build_tmp = BASE / "checker-tmp"
    build_tmp.mkdir()
    build, text = command("checker-build", [str(sysroot / "bin/lake"), "build", "lean4checker"],
                          checker_root, clean_env(sysroot, tmp=build_tmp), OUT / "runtime",
                          memory=4 * 1024**3, wall=300)
    assert build["returncode"] == 0 and not build["timed_out"], text[-4000:]
    checker = checker_root / ".lake/build/bin/lean4checker"
    checker_pin = pin(checker)
    assert checker_pin["bytes"] == spec["checker"]["bytes"]
    assert checker_pin["sha256"] == spec["checker"]["sha256"]
    write_json(OUT / "runtime" / "RUNTIME_VERIFICATION.json",
               {"status": "PASS", "official_manifest": pin_bytes(manifest_data), "archive": archive_pin,
                "required_file_count": len(checked_files), "files": checked_files,
                "compiler": pin(sysroot / "bin/lean"), "checker": checker_pin,
                "checker_source_commit": spec["checker_source_commit"],
                "version": version.stdout.decode().strip(), "checker_build": build,
                "accepted_provider_builds": 0, "accepted_provider_replays": 0})
    archive.unlink()
    return sysroot, checker
def restore_providers():
    known = {}
    records = []
    modules = {row["module"] for row in MANIFEST["providers"]}
    assert len(modules) == len(MANIFEST["providers"])
    for row in MANIFEST["providers"]:
        module = row["module"]
        assert re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", module)
        for role, extension in [("source", ".lean"), ("object", ".olean")]:
            path = CONTEXT / (module.replace(".", "/") + extension)
            data = fetch_blob(row[role])
            put(path, data)
            current = pin_bytes(data)
            known[str(path)] = current
            records.append({"module": module, "role": role, "path": str(path), **current})
        for name in imports((CONTEXT / (module.replace(".", "/") + ".lean")).read_text()):
            assert name in modules or name in ["Std", "Lean", "Init"], (module, name)
    write_json(OUT / "PROVIDER_RESTORATION.json", {"providers": MANIFEST["providers"], "received": records,
               "accepted_provider_builds": 0, "accepted_provider_replays": 0})
    return known
def check_known(known):
    assert all(pin(path) == record for path, record in known.items()), "An imported source or object changed"

def run_target(target, sysroot, checker, known):
    module = target["module"]
    assert re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", module)
    short = module.split(".")[-1]
    dest = OUT / "targets" / short
    dest.mkdir(parents=True)
    source_data = fetch_blob(target["source"])
    audit_data = fetch_blob(target["audit"])
    source = CONTEXT / (module.replace(".", "/") + ".lean")
    obj = source.with_suffix(".olean")
    audit = CONTEXT / ("Audit" + short + ".lean")
    put(source, source_data)
    put(audit, audit_data)
    put(dest / "source.lean.txt", source_data)
    put(dest / "audit.lean.txt", audit_data)
    assert not obj.exists()
    available = {pathlib.Path(p).relative_to(CONTEXT).with_suffix("").as_posix().replace("/", ".")
                 for p in known if p.endswith(".olean")}
    for imported in imports(source_data.decode()):
        assert imported in available or imported in ["Std", "Lean", "Init"], (module, imported)
    types = {match.group(1): match.group(2)
             for match in re.finditer(r"^theorem\s+(\w+)(.*?) := by", source_data.decode(), re.M | re.S)}
    expected_names = {entry["name"] for entry in target["endpoints"]}
    assert set(types) == {name.split(".")[-1] for name in expected_names}
    for endpoint in target["endpoints"]:
        typ = types[endpoint["name"].split(".")[-1]]
        assert typ == endpoint["raw_type"], endpoint["name"]
        assert "example" + typ + " := by" in audit_data.decode(), endpoint["name"]
    tmp = BASE / ("tmp-" + short)
    tmp.mkdir()
    env = clean_env(sysroot, CONTEXT, tmp)
    commands = [
        ("compile", [str(sysroot / "bin/lean"), *FLAGS, "-o", str(obj.relative_to(CONTEXT)), str(source.relative_to(CONTEXT))]),
        ("replay", [str(checker), "-v", module]),
        ("audit", [str(sysroot / "bin/lean"), *FLAGS, audit.name])]
    source_pin, audit_pin = pin(source), pin(audit)
    write_json(dest / "INPUT.json", {"target": target, "source": source_pin, "audit": audit_pin,
               "original_provider_count": len(MANIFEST["providers"]), "current_imported_files": known,
               "compiler": pin(sysroot / "bin/lean"), "checker": pin(checker),
               "flags": FLAGS, "allowed_axioms": sorted(ALLOWED), "cpu": CPU,
               "address_space_bytes": 3 * 1024**3, "cpu_seconds": 300, "wall_seconds_per_stage": 300,
               "accepted_provider_builds": 0, "accepted_provider_replays": 0})
    result = {"module": module, "kind": target["kind"], "accepted": False, "status": "STARTED",
              "source": source_pin, "audit": audit_pin, "endpoints": target["endpoints"],
              "stages": [], "accepted_provider_builds": 0, "accepted_provider_replays": 0}
    STATE["targets"].append(result)
    save_state()
    object_pin = None
    for kind, argv in commands:
        check_known(known)
        assert pin(source) == source_pin and pin(audit) == audit_pin
        before = pin(obj) if obj.exists() else None
        assert before is None if kind == "compile" else before == object_pin
        receipt, text = command(kind, argv, CONTEXT, env, dest)
        after = pin(obj) if obj.exists() else None
        provider_ok = all(pin(p) == v for p, v in known.items())
        input_ok = pin(source) == source_pin and pin(audit) == audit_pin
        axioms_ok = receipt["only_permitted_axioms"] and (kind == "replay" or set(receipt["observed_axioms"]) == expected_names)
        object_ok = after is not None and (kind == "compile" or after == object_pin)
        passed = receipt["returncode"] == 0 and not receipt["timed_out"] and provider_ok and input_ok and axioms_ok and object_ok
        passed = passed and not re.search(r"\b(?:warning|error):", text, re.I)
        if kind == "replay":
            passed = passed and ("replaying " + module in text)
        receipt.update({"status": "PASS" if passed else "FAILED", "providers_unchanged": provider_ok,
                        "inputs_unchanged": input_ok, "source": source_pin, "audit": audit_pin,
                        "object_before": before, "object_after": after})
        write_json(dest / (kind + ".json"), receipt)
        result["stages"].append(receipt)
        if after is not None:
            copy = dest / "objects" / obj.relative_to(CONTEXT)
            copy.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(obj, copy)
            assert pin(copy) == after
            result["object"] = after
        print(json.dumps({"module": module, "stage": kind, "status": receipt["status"],
                          "returncode": receipt["returncode"], "seconds": receipt["elapsed_seconds"],
                          "object": after}), flush=True)
        if not passed:
            result["status"] = "FAILED"
            write_json(dest / "RESULT.json", result)
            save_state()
            return False
        object_pin = after
        write_json(dest / "RESULT.json", result)
        save_state()
    result.update({"accepted": True, "status": "COMPILE_REPLAY_FULL_AUDIT_PASS", "object": object_pin})
    if "previous_lost_object" in target:
        result["previous_lost_object"] = target["previous_lost_object"]
        result["same_raw_identity_as_observed_lost_object"] = object_pin == target["previous_lost_object"]
    known[str(source)] = source_pin
    known[str(obj)] = object_pin
    write_json(dest / "RESULT.json", result)
    save_state()
    return True
def main():
    assert MANIFEST["schema"] == "p196-root95-durable-native-input-v1"
    assert os.environ.get("GITHUB_REF") == "refs/heads/" + MANIFEST["branch"]
    assert len(MANIFEST["targets"]) >= 1
    put(OUT / "MANIFEST.json", MANIFEST_FILE.read_bytes())
    put(OUT / "run_exact.py", pathlib.Path(__file__).read_bytes())
    save_state()
    try:
        sysroot, checker = runtime()
        known = restore_providers()
        for target in MANIFEST["targets"]:
            if not run_target(target, sysroot, checker, known):
                STATE["status"] = "FAILED"
                break
        else:
            STATE["status"] = "ALL_SELECTED_TARGETS_PASS"
    except Exception as error:
        STATE["status"] = "SETUP_OR_CONTROL_FAILED"
        STATE["error_type"] = type(error).__name__
        STATE["error"] = str(error)
        print(json.dumps({"status": STATE["status"], "error_type": type(error).__name__, "error": str(error)}), flush=True)
    completed = {item["module"] for item in STATE["targets"]}
    for target in MANIFEST["targets"]:
        if target["module"] not in completed:
            STATE["targets"].append({"module": target["module"], "accepted": False, "status": "NOT_RUN"})
    save_state()
    index = {path.relative_to(OUT).as_posix(): pin(path) for path in OUT.rglob("*") if path.is_file()}
    write_json(OUT / "FILE_INDEX.json", index)
    print(json.dumps({"status": STATE["status"], "targets": [{"module": t["module"], "status": t["status"],
                       "accepted": t["accepted"]} for t in STATE["targets"]]}), flush=True)
    return 0 if STATE["status"] == "ALL_SELECTED_TARGETS_PASS" else 1
if __name__ == "__main__":
    sys.exit(main())

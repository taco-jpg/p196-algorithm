#!/usr/bin/env python3
"""First local native run of one reviewed target; literal previously exercised proof gates."""
import hashlib,json,os,pathlib,re,resource,shutil,subprocess,sys,time
ROOT=pathlib.Path(__file__).resolve().parent
MANIFEST_FILE=ROOT/"NATIVE_MANIFEST.json"
MANIFEST=json.loads(MANIFEST_FILE.read_text())
BASE=ROOT/"execution"/"durable"
OUT=ROOT/"execution"/"evidence"
CONTEXT=BASE/"context"
ALLOWED={"propext","Classical.choice","Quot.sound"}
FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]
CPU=min(os.sched_getaffinity(0))
STATE={"schema":"p196-root95-local-durable-state-v1","execution_kind":"LOCAL_EXISTING_PINNED_CACHE","input_manifest":str(MANIFEST_FILE),"status":"STARTED","targets":[],"accepted_provider_builds":0,"accepted_provider_replays":0}
RAW_TABLE={}

def pin_bytes(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(("blob " + str(len(data)) + "\0").encode() + data).hexdigest()}

def pin(path):
    with pathlib.Path(path).open("rb") as stream:
        size = os.fstat(stream.fileno()).st_size
        sha256 = hashlib.sha256()
        git_blob = hashlib.sha1(("blob " + str(size) + "\0").encode())
        total = 0
        while True:
            chunk = stream.read(1024 * 1024)
            if not chunk:
                break
            total += len(chunk)
            sha256.update(chunk)
            git_blob.update(chunk)
        assert total == size and os.fstat(stream.fileno()).st_size == size
    return {"bytes": total, "sha256": sha256.hexdigest(), "git_blob": git_blob.hexdigest()}

def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2) + "\n")

def save_state():
    write_json(OUT / "STATE.json", STATE)

def checked(data, expected):
    actual = pin_bytes(data)
    assert all(actual[k] == expected[k] for k in ["bytes", "sha256", "git_blob"]), (actual, expected)
    return actual

def put(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    assert not os.path.lexists(path), str(path)
    with path.open("xb") as output:
        output.write(data)

def clean_env(sysroot, lean_path=None, tmp=None):
    env = {k: os.environ[k] for k in ["HOME", "USER", "LOGNAME"] if k in os.environ}
    env.update({"PATH": str(sysroot / "bin") + ":/usr/bin:/bin", "LEAN_SYSROOT": str(sysroot),
                "LC_ALL": "C", "LEAN_NUM_THREADS": "1", "KERNEL_REPLAY_JOBS": "1", "KERNEL_REPLAY_BATCH_SIZE": "1"})
    if lean_path is not None:
        env["LEAN_PATH"] = str(lean_path)
    if tmp is not None:
        env["TMPDIR"] = str(tmp)
    return env

def _child_accounting_snapshot(pid, expected_start_ticks=None):
    # Read process counters only in this controller's execution namespace.
    raw = pathlib.Path("/proc") / str(pid) / "stat"
    text = raw.read_text()
    left, right = text.find("("), text.rfind(")")
    if left < 1 or right <= left or int(text[:left].strip()) != pid:
        raise ValueError("invalid child stat identity")
    fields = text[right + 1:].split()
    if len(fields) < 22:
        raise ValueError("incomplete child stat")
    start_ticks = int(fields[19])
    if expected_start_ticks is not None and start_ticks != expected_start_ticks:
        raise ValueError("child PID start-time identity changed")
    ticks = os.sysconf("SC_CLK_TCK")
    pages = os.sysconf("SC_PAGE_SIZE")
    user_ticks, system_ticks, rss_pages = int(fields[11]), int(fields[12]), int(fields[21])
    if ticks <= 0 or pages <= 0 or min(user_ticks, system_ticks, rss_pages) < 0:
        raise ValueError("invalid child accounting counters")
    return {"pid": pid, "start_ticks": start_ticks, "state": fields[0],
            "user_cpu_ticks": user_ticks, "system_cpu_ticks": system_ticks,
            "cpu_seconds": (user_ticks + system_ticks) / ticks,
            "rss_bytes": rss_pages * pages,
            "clock_ticks_per_second": ticks, "page_size_bytes": pages}

def _child_accounting_sampler(pid, dest, kind):
    # Observational sidecar; no decision here changes native acceptance.
    maximum_bytes, maximum_samples = 16384, 32
    stream, identity, setup_error = None, None, None
    written_bytes, samples = 0, 0
    observed_start = time.monotonic()
    try:
        identity = _child_accounting_snapshot(pid)["start_ticks"]
    except (OSError, ValueError) as error:
        setup_error = type(error).__name__
    try:
        stream = (dest / (kind + ".resources.jsonl")).open("xb")
    except OSError:
        pass
    def emit(value):
        nonlocal written_bytes
        if stream is None:
            return
        body = (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode()
        if written_bytes + len(body) > maximum_bytes:
            return
        written_bytes += len(body)
        stream.write(body)
        stream.flush()
    try:
        emit({"schema": "p196-scoped-child-accounting-v1", "event": "start",
              "stage": kind, "pid": pid, "start_ticks": identity,
              "pid_namespace": os.readlink("/proc/self/ns/pid"),
              "interval_seconds": 30, "maximum_samples": maximum_samples,
              "maximum_bytes": maximum_bytes, "setup_error": setup_error})
    except (OSError, ValueError):
        pass
    def sample():
        nonlocal samples
        if identity is None or samples >= maximum_samples or stream is None:
            return
        try:
            snapshot = _child_accounting_snapshot(pid, identity)
            samples += 1
            emit({"event": "sample", "sample_index": samples,
                  "elapsed_seconds": time.monotonic() - observed_start, **snapshot})
        except (OSError, ValueError) as error:
            samples += 1
            try:
                emit({"event": "sample_unavailable", "sample_index": samples,
                      "pid": pid, "start_ticks": identity,
                      "elapsed_seconds": time.monotonic() - observed_start,
                      "error_type": type(error).__name__})
            except (OSError, ValueError):
                pass
    def close():
        if stream is None:
            return
        try:
            emit({"event": "sampling_closed", "pid": pid, "start_ticks": identity,
                  "samples": samples, "elapsed_seconds": time.monotonic() - observed_start})
        except (OSError, ValueError):
            pass
        finally:
            try:
                stream.close()
            except OSError:
                pass
    return sample, close

def _wait_with_child_accounting(process, argv, dest, kind, wall):
    # One original wall budget includes observation overhead; no thread/process is added.
    deadline = time.monotonic() + wall
    sample, close = _child_accounting_sampler(process.pid, dest, kind)
    try:
        while True:
            sample()
            remaining = max(0.0, deadline - time.monotonic())
            try:
                return process.wait(timeout=min(30.0, remaining))
            except subprocess.TimeoutExpired:
                if time.monotonic() >= deadline:
                    raise subprocess.TimeoutExpired(argv, wall)
    finally:
        close()

def command(kind, argv, cwd, env, dest, memory=3 * 1024**3, wall=900):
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
            code = _wait_with_child_accounting(process, argv, dest, kind, wall)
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
    assert not os.path.lexists(obj)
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
        assert "example" + typ + " :=" in audit_data.decode(), endpoint["name"]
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
               "address_space_bytes": 3 * 1024**3, "cpu_seconds": 300, "wall_seconds_per_stage": 900,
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

def fetch_blob(spec):
    path=pathlib.Path(RAW_TABLE[spec["git_blob"]])
    data=path.read_bytes()
    checked(data,spec)
    return data

def main():
    assert MANIFEST["schema"]=="p196-root95-local-pinned-native-v1"
    assert MANIFEST["execution_kind"]=="LOCAL_EXISTING_PINNED_CACHE"
    assert len(MANIFEST["providers"])==124 and len(MANIFEST["targets"])==1
    assert MANIFEST["targets"][0]["module"]=="P196.Actual196NongrowthAdjacency.ElevenNineEightIncoming"
    assert MANIFEST["accepted_provider_builds"]==0 and MANIFEST["accepted_provider_replays"]==0
    assert set(MANIFEST["allowed_axioms"])==ALLOWED
    BASE.mkdir(parents=True,exist_ok=False)
    OUT.mkdir(parents=True,exist_ok=False)
    CONTEXT.mkdir()
    put(OUT/"MANIFEST.json",MANIFEST_FILE.read_bytes())
    put(OUT/"run_native_local.py",pathlib.Path(__file__).read_bytes())
    restore=json.loads((ROOT/"RESTORE_RESULT.json").read_text())
    assert restore["status"]=="ALL_EXPECTED_BYTES_RESTORED"
    assert restore["provider_count"]==124 and restore["roles"]==248 and restore["native_calls"]==0
    records={(r["module"],r["role"]):r for r in restore["records"]}
    assert len(records)==248
    known={}
    for provider in MANIFEST["providers"]:
        for role in ["source","object"]:
            expected=provider[role]
            row=records[(provider["module"],role)]
            raw=pathlib.Path(row["path"]).resolve(strict=True)
            assert raw.parent==ROOT/"accepted-by-git"
            assert pin(raw)==expected
            RAW_TABLE[expected["git_blob"]]=str(raw)
            path=CONTEXT/(provider["module"].replace(".","/")+(".lean" if role=="source" else ".olean"))
            path.parent.mkdir(parents=True,exist_ok=True)
            assert not os.path.lexists(path)
            path.symlink_to(raw)
            assert pin(path)==expected
            known[str(path)]=expected
        data=fetch_blob(provider["source"]).decode()
        assert imports(data)==provider["imports"]
    all_modules={r["module"] for r in MANIFEST["providers"]}
    assert all(d in all_modules or d in ["Lean","Std","Init"] for r in MANIFEST["providers"] for d in r["imports"])
    target=MANIFEST["targets"][0]
    assert target["module"] not in all_modules
    RAW_TABLE[target["source"]["git_blob"]]=str(ROOT/"source.lean.txt")
    RAW_TABLE[target["audit"]["git_blob"]]=str(ROOT/"audit.lean.txt")
    review_data=(ROOT/"SOURCE_API_REVIEW.json").read_bytes()
    checked(review_data,target["source_api_review"])
    review=json.loads(review_data)
    assert review["checks_failed"]==0 and review["full_source_read"] is True
    checked(fetch_blob(target["source"]),review["source"])
    checked(fetch_blob(target["audit"]),review["audit"])
    sysroot=pathlib.Path("/workspace/shared/p196-d13-recovery641/runtime/lean4")
    checker=pathlib.Path("/workspace/shared/p196-d13-recovery641/runtime/checker/.lake/build/bin/lean4checker")
    runtime_manifest_data=(ROOT/"runtime_manifest.json").read_bytes()
    checked(runtime_manifest_data,MANIFEST["runtime"]["manifest"])
    runtime_manifest=json.loads(runtime_manifest_data)
    verified=[]
    for row in runtime_manifest["files"]:
        if row["type"]!="file":continue
        rel=row["path"]
        if not (rel.endswith(".olean") or ".so" in rel or rel=="bin/lean"):continue
        current=pin(sysroot/rel)
        assert current["bytes"]==row["bytes"] and current["sha256"]==row["sha256"],rel
        verified.append({"path":rel,**current})
    assert len(verified)==1491
    for rel,sha in runtime_manifest["pinned_executables"].items():
        assert pin(sysroot/rel)["sha256"]==sha
    checker_pin=pin(checker)
    assert checker_pin["bytes"]==MANIFEST["runtime"]["checker"]["bytes"] and checker_pin["sha256"]==MANIFEST["runtime"]["checker"]["sha256"]
    version=subprocess.run([str(sysroot/"bin/lean"),"--version"],cwd=BASE,env=clean_env(sysroot),capture_output=True,check=True,timeout=30)
    assert version.stdout.decode().strip()==runtime_manifest["version"]
    write_json(OUT/"RUNTIME_VERIFICATION.json",{"status":"PASS_EXISTING_PINNED_RUNTIME_REUSE","execution_kind":"LOCAL_EXISTING_PINNED_CACHE","official_manifest":pin_bytes(runtime_manifest_data),"required_file_count":len(verified),"files":verified,"compiler":pin(sysroot/"bin/lean"),"checker":checker_pin,"version":version.stdout.decode().strip(),"archive_downloaded":False,"checker_build_performed":False,"accepted_provider_builds":0,"accepted_provider_replays":0})
    put(OUT/"RESTORE_RESULT.json",(ROOT/"RESTORE_RESULT.json").read_bytes())
    put(OUT/"EXTRA_TRANSPORT_RESTORATION.json",(ROOT/"EXTRA_TRANSPORT_RESTORATION.json").read_bytes())
    put(OUT/"EXTRA_PROVIDER_RESULT.json",(ROOT/"EXTRA_PROVIDER_RESULT.json").read_bytes())
    put(OUT/"SOURCE_API_REVIEW.json",review_data)
    save_state()
    try:
        success=run_target(target,sysroot,checker,known)
        STATE["status"]="ALL_SELECTED_TARGETS_PASS" if success else "FAILED"
    except Exception as error:
        STATE["status"]="SETUP_OR_CONTROL_FAILED"
        STATE["error_type"]=type(error).__name__
        STATE["error"]=str(error)
        success=False
    if not STATE["targets"]:
        STATE["targets"].append({"module":target["module"],"accepted":False,"status":"NOT_RUN"})
    save_state()
    index={path.relative_to(OUT).as_posix():pin(path) for path in OUT.rglob("*") if path.is_file()}
    write_json(OUT/"FILE_INDEX.json",index)
    print(json.dumps({"status":STATE["status"],"targets":[{"module":t["module"],"status":t["status"],"accepted":t["accepted"]} for t in STATE["targets"]]}),flush=True)
    return 0 if success else 1
if __name__=="__main__":
    sys.exit(main())

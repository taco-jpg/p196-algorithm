#!/usr/bin/env python3
"""DATA-only prepared entrance. No claim, launch, retry, repair, or adoption is automatic.
A real authorized owner must supply a fresh task record and the original setup clock.
"""
import time
PROGRAM_START = time.monotonic()
import argparse
import base64
import datetime
import fcntl
import gzip
import hashlib
import io
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import resource
import selectors
import signal
import subprocess
import sys
import urllib.error
import urllib.parse
import urllib.request
import zipfile

TASK = "p196-manager365-growing-return-controls-native"
REPO = "taco-jpg/p196-algorithm"
TOTAL = 600.0
MEMORY = 8589934592
STACK = 67108864
LOG_CAP = 8388608
FLAGS = ["-j1", "-s65536", "-DElab.async=false",
         "-DwarningAsError=true", "-DautoImplicit=false"]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
START = PROGRAM_START
DEADLINE = START + TOTAL
ROOT = None
CURRENT = None
LOCK = None
TRACKED = {}
CACHE = {}
R = {"schema": "P196_GROWING_RETURN_EXECUTION_V1", "task": TASK,
     "status": "INITIALIZING", "events": [], "stages": [], "targets": [],
     "provider_compile": 0, "provider_replay": 0, "automatic_retry": 0,
     "automatic_claim": 0, "adopted": False, "actual_original7": False}

class StopRun(Exception):
    pass

def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def left():
    return DEADLINE - time.monotonic()

def budget(reserve=0.0):
    if left() <= reserve:
        raise StopRun("CUMULATIVE_BUDGET_EXHAUSTED")

def on_alarm(signum, frame):
    raise StopRun("CUMULATIVE_BUDGET_STOP_WITH_CLEANUP_RESERVE")

def ident(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode()
                                    + b"\0" + data).hexdigest()}

def exact(data, pin, label):
    got = ident(data)
    for k in ("bytes", "sha256", "git_blob"):
        if k in pin and got[k] != pin[k]:
            raise StopRun("IDENTITY_MISMATCH " + label + " " + k)
    return got

def file_id(path, pin=None):
    budget()
    path = Path(path)
    if not path.is_file():
        raise StopRun("MISSING_FILE " + str(path))
    size = path.stat().st_size
    s = hashlib.sha256()
    g = hashlib.sha1(b"blob " + str(size).encode() + b"\0")
    n = 0
    with path.open("rb") as src:
        while True:
            budget()
            block = src.read(1048576)
            if not block:
                break
            n += len(block)
            s.update(block)
            g.update(block)
    got = {"bytes": n, "sha256": s.hexdigest(), "git_blob": g.hexdigest()}
    if n != size:
        raise StopRun("FILE_CHANGED_DURING_READ " + str(path))
    if pin:
        for k in ("bytes", "sha256", "git_blob"):
            if k in pin and got[k] != pin[k]:
                raise StopRun("FILE_IDENTITY_MISMATCH " + str(path) + " " + k)
    return got

def rel(text):
    p = PurePosixPath(text)
    if p.is_absolute() or not p.parts or any(x in (".", "..") for x in p.parts):
        raise StopRun("UNSAFE_RELATIVE_PATH")
    return Path(*p.parts)

def write_json(path, obj):
    path = Path(path)
    data = (json.dumps(obj, indent=2, ensure_ascii=False) + "\n").encode()
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_name(path.name + ".partial")
    with temp.open("wb") as out:
        out.write(data)
        out.flush()
        os.fsync(out.fileno())
    os.replace(temp, path)
    return ident(data)

def save():
    if ROOT is not None:
        R["elapsed_seconds"] = time.monotonic() - START
        R["remaining_seconds"] = max(0.0, left())
        write_json(ROOT / "EXECUTION.json", R)

def event(kind, **items):
    R["events"].append({"kind": kind, "utc": utc(),
                        "elapsed_seconds": time.monotonic() - START, **items})
    save()

def install(path, data, pin):
    budget()
    exact(data, pin, str(path))
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as out:
        out.write(data)
    TRACKED[str(path)] = file_id(path, pin)

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        raise StopRun("UNEXPECTED_HTTP_REDIRECT")

HTTP = urllib.request.build_opener(NoRedirect())

def fetch(request, pin):
    budget(6.0)
    sha = pin["git_blob"]
    if sha in CACHE:
        return CACHE[sha]
    if request["repository"] != REPO:
        raise StopRun("UNSELECTED_REPOSITORY")
    url = "https://api.github.com/repos/" + REPO
    if request["kind"] == "git_blob":
        if request["blob"] != sha:
            raise StopRun("BLOB_ROUTE_MISMATCH")
        url += "/git/blobs/" + sha
    elif request["kind"] == "repository_file":
        if not re.fullmatch(r"[0-9a-f]{40}", request["commit"]):
            raise StopRun("UNPINNED_REPOSITORY_FILE")
        rel(request["path"])
        url += "/contents/" + urllib.parse.quote(request["path"], safe="/")
        url += "?ref=" + request["commit"]
    else:
        raise StopRun("UNSUPPORTED_TRANSPORT")
    headers = {"Accept": "application/vnd.github+json",
               "User-Agent": "P196-growing-return-data-bound-entrance",
               "X-GitHub-Api-Version": "2022-11-28"}
    token = os.environ.get("GITHUB_TOKEN") or os.environ.get("GH_TOKEN")
    if token:
        headers["Authorization"] = "Bearer " + token
    started = time.monotonic()
    cap = max(65536, pin["bytes"] * 2 + 65536)
    raw = bytearray()
    try:
        req = urllib.request.Request(url, headers=headers)
        with HTTP.open(req, timeout=min(30.0, max(0.1, left() - 6.0))) as response:
            while True:
                budget(6.0)
                data = response.read(min(65536, cap - len(raw) + 1))
                if not data:
                    break
                raw.extend(data)
                if len(raw) > cap:
                    raise StopRun("HTTP_RESPONSE_SIZE_LIMIT")
        obj = json.loads(bytes(raw))
        if obj.get("encoding") != "base64" or obj.get("sha") != sha:
            raise StopRun("GITHUB_ENCODING_OR_SHA_MISMATCH")
        data = base64.b64decode("".join(obj["content"].split()), validate=True)
        got = exact(data, pin, sha)
        dest = ROOT / "transport" / (sha + ".bin")
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open("xb") as out:
            out.write(data)
        file_id(dest, pin)
        CACHE[sha] = data
        event("REMOTE_READBACK", request=request, identity=got, path=str(dest),
              elapsed_fetch_seconds=time.monotonic() - started)
        return data
    except urllib.error.HTTPError as exc:
        body = exc.read(65536)
        dest = ROOT / "transport" / (sha + ".http_error.bin")
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(body)
        event("REMOTE_ACCESS_FAILURE", request=request, status=exc.code,
              body_identity=ident(body), path=str(dest),
              error_body_capture_limit=65536)
        raise StopRun("REMOTE_ACCESS_FAILURE") from None

def restore(provider):
    t = provider["transport"]
    pin = provider["object"]
    if t["kind"] == "PINNED_ZIP_MEMBER":
        raw = fetch(t["request"], t["archive"])
        with zipfile.ZipFile(io.BytesIO(raw)) as z:
            members = [x for x in z.infolist() if x.filename == t["member"]]
            if len(members) != 1 or members[0].file_size != pin["bytes"]:
                raise StopRun("ZIP_MEMBER_MULTIPLICITY_OR_SIZE")
            with z.open(members[0]) as inp:
                data = inp.read(pin["bytes"] + 1)
    elif t["kind"] == "BASE64_GZIP_PARTS":
        if [x["order"] for x in t["parts"]] != list(range(1, len(t["parts"]) + 1)):
            raise StopRun("PART_ORDER_MISMATCH")
        fragments = []
        for part in t["parts"]:
            raw = fetch(part["request"], part["identity"])
            if t["format"] == "text":
                fragment = raw.decode("ascii")
            elif t["format"] == "json_base64_fragment":
                obj = json.loads(raw)
                if obj.get("index") != part["order"] or obj.get("encoding") != "base64-fragment-of-gzip":
                    raise StopRun("PART_INDEX_OR_ENCODING")
                fragment = obj["base64_fragment"]
            else:
                raise StopRun("UNKNOWN_PART_FORMAT")
            fragments.append(fragment)
        compressed = base64.b64decode("".join(fragments), validate=True)
        exact(compressed, t["compressed"], provider["module"] + " gzip")
        with gzip.GzipFile(fileobj=io.BytesIO(compressed), mode="rb") as inp:
            data = inp.read(pin["bytes"] + 1)
        if len(data) != pin["bytes"]:
            raise StopRun("GZIP_OUTPUT_SIZE_MISMATCH")
    else:
        raise StopRun("UNKNOWN_OBJECT_TRANSPORT")
    exact(data, pin, provider["module"])
    dest = ROOT / "lib" / rel(provider["module"].replace(".", "/") + ".olean")
    install(dest, data, pin)
    event("PROVIDER_RESTORED", module=provider["module"], object=pin,
          admission=provider["admission"], transport_kind=t["kind"])

def imports(body):
    return [x for line in re.findall(r"^import\s+([^\n]+)$", body, re.M)
            for x in line.strip().split()]

def query_names(body):
    return re.findall(r"^#print\s+axioms\s+(\S+)\s*$", body, re.M)

def static_check(bundle):
    p = bundle["policy"]
    if p["task"] != TASK or p["status"] != "DATA_ONLY_UNCLAIMED":
        raise StopRun("WRONG_FRESH_TASK")
    if p["cumulative_seconds"] != TOTAL or p["strict_flags"] != FLAGS:
        raise StopRun("POLICY_LIMIT_OR_FLAGS_CHANGED")
    if any(p[k] != 0 for k in ("provider_compile", "provider_replay", "automatic_retry")):
        raise StopRun("PROVIDER_OR_RETRY_POLICY_CHANGED")
    files = {x["path"]: x for x in bundle["files"]}
    if len(files) != len(bundle["files"]) or len(files) != 20:
        raise StopRun("FILE_INVENTORY")
    nodes = {n["module"]: n for n in bundle["graph"]["nodes"]}
    targets = bundle["targets"]
    providers = bundle["providers"]
    if len(targets) != 5 or len(providers) != 10 or len(nodes) != 15:
        raise StopRun("MODULE_INVENTORY")
    for name, n in nodes.items():
        f = files["sources/" + name.replace(".", "/") + ".lean"]
        exact(f["body"].encode(), n["source"], name)
        if imports(f["body"]) != n["imports"]:
            raise StopRun("IMPORT_DRIFT")
    seen, active, edges, outside = set(), set(), [], []
    def walk(name):
        if name in active:
            raise StopRun("IMPORT_CYCLE")
        if name in seen:
            return
        active.add(name)
        for dep in nodes[name]["imports"]:
            if dep.startswith("P196."):
                if dep not in nodes:
                    raise StopRun("UNBOUND_IMPORT")
                edges.append({"from": name, "to": dep})
                walk(dep)
            else:
                outside.append({"from": name, "to": dep})
        active.remove(name)
        seen.add(name)
    for t in targets:
        walk(t["module"])
    sort_edges = lambda es: sorted(es, key=lambda e: (e["from"], e["to"]))
    if len(seen) != 15 or len(edges) != 16 or len(outside) != 2:
        raise StopRun("MINIMAL_CLOSURE_COUNT")
    if sort_edges(edges) != sort_edges(bundle["graph"]["edges"]):
        raise StopRun("MINIMAL_CLOSURE_EDGE_DRIFT")
    if any(e["to"] != "Std" for e in outside):
        raise StopRun("UNBOUND_NONPROJECT_IMPORT")
    available = {p["module"] for p in providers}
    if available & {t["module"] for t in targets}:
        raise StopRun("TARGET_PROVIDER_OVERLAP")
    for t in targets:
        if t["source"] != nodes[t["module"]]["source"] or t["source_imports"] != nodes[t["module"]]["imports"]:
            raise StopRun("TARGET_SOURCE_BINDING")
        if any(dep != "Std" and dep not in available for dep in t["source_imports"]):
            raise StopRun("NONTOPOLOGICAL_TARGET_ORDER")
        f = files[t["audit_path"]]
        exact(f["body"].encode(), t["audit"], t["audit_path"])
        if query_names(f["body"]) != [q["name"] for q in t["queries"]]:
            raise StopRun("FULL_QUERY_SEQUENCE_DRIFT")
        if len(re.findall(r"^example\b", f["body"], re.M)) != t["full_examples"]:
            raise StopRun("FULL_TYPE_EXAMPLE_COUNT")
        if imports(f["body"]) != t["audit_imports"]:
            raise StopRun("AUDIT_IMPORT_DRIFT")
        available.add(t["module"])
    if len(bundle["stdlib"]["files"]) != 1471 or len(bundle["runtime"]["files"]) != 5:
        raise StopRun("RUNTIME_STDLIB_INVENTORY")
    return files

def tracked(label):
    result = [{"path": path, "identity": file_id(path, pin)}
              for path, pin in TRACKED.items()]
    event("TRACKED_INPUT_READBACK", label=label, files=result)
    return result

def stdlib(bundle, lean_root, label):
    for e in bundle["stdlib"]["files"]:
        file_id(lean_root / rel(e["path"]), e)
    event("STDLIB_READBACK", label=label, files=1471, all_match=True,
          manifest=bundle["stdlib_manifest_identity"])

def child_limits():
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))
    resource.setrlimit(resource.RLIMIT_STACK, (STACK, STACK))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    cpu = max(1, math.ceil(min(1200.0, left())))
    resource.setrlimit(resource.RLIMIT_CPU, (cpu, cpu))
    signal.setitimer(signal.ITIMER_REAL, 0)

def kill_current():
    if CURRENT is not None and CURRENT.poll() is None:
        try:
            os.killpg(CURRENT.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        try:
            CURRENT.wait(timeout=1.0)
        except subprocess.TimeoutExpired:
            R["cleanup_wait_timed_out"] = True

def run_stage(kind, module, argv, env):
    global CURRENT
    budget(10.0)
    before = tracked(module + ":" + kind + ":before")
    budget(10.0)
    log = ROOT / "targets" / module / (kind + ".log")
    log.parent.mkdir(parents=True, exist_ok=True)
    cap = min(1200.0, left() - 6.0)
    rec = {"module": module, "kind": kind, "command": argv,
           "cwd": str(ROOT / "sources"), "environment": env,
           "started_utc": utc(), "status": "STARTING", "wall_limit_seconds": cap,
           "memory_bytes": MEMORY, "stack_bytes": STACK, "log_limit_bytes": LOG_CAP,
           "log_path": str(log), "inputs_before": before}
    R["stages"].append(rec)
    save()
    start = time.monotonic()
    outcome = None
    written = 0
    try:
        with log.open("xb") as out:
            CURRENT = subprocess.Popen(argv, cwd=ROOT / "sources", env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          start_new_session=True, preexec_fn=child_limits)
            rec["pid"] = CURRENT.pid
            rec["status"] = "RUNNING"
            save()
            sel = selectors.DefaultSelector()
            sel.register(CURRENT.stdout, selectors.EVENT_READ)
            pipe_open = True
            try:
                while CURRENT.poll() is None or pipe_open:
                    if time.monotonic() - start >= cap or left() <= 6.0:
                        outcome = "TIME_LIMIT"
                        kill_current()
                        break
                    for key, _ in sel.select(0.05):
                        block = os.read(key.fileobj.fileno(), 65536)
                        if not block:
                            sel.unregister(key.fileobj)
                            pipe_open = False
                            continue
                        room = LOG_CAP - written
                        out.write(block[:room])
                        written += min(room, len(block))
                        if len(block) > room:
                            outcome = "OUTPUT_LIMIT"
                            rec["omitted_output_at_least_bytes"] = len(block) - room
                            kill_current()
                            break
                    if outcome is not None:
                        break
                rec["returncode"] = CURRENT.wait(timeout=1.0)
            finally:
                sel.close()
                CURRENT.stdout.close()
        if outcome is None:
            outcome = "EXIT_ZERO" if rec["returncode"] == 0 else "PROCESS_FAILURE"
    except BaseException as exc:
        kill_current()
        rec["exception"] = {"type": type(exc).__name__, "message": str(exc)}
        raise
    finally:
        rec["elapsed_seconds"] = time.monotonic() - start
        rec["finished_utc"] = utc()
        rec["status"] = outcome or "INTERRUPTED_OR_STARTUP_FAILURE"
        if log.is_file():
            rec["log_identity"] = ident(log.read_bytes())
        CURRENT = None
        save()
    rec["inputs_after"] = tracked(module + ":" + kind + ":after")
    rec["all_inputs_unchanged"] = rec["inputs_before"] == rec["inputs_after"]
    save()
    if outcome != "EXIT_ZERO":
        raise StopRun(kind + "_" + outcome)
    text = log.read_text("utf-8", errors="replace")
    if "sorryAx" in text or re.search(r"(^|\n).*\berror:", text):
        raise StopRun(kind + "_REJECTED_DIAGNOSTIC")
    return rec, text

def check_axioms(text, target):
    pattern = re.compile(r"'([^'\n]+)'\s+(?:does not depend on any axioms|"
                         r"depends on axioms:\s*\[([^\]]*)\])", re.S)
    found, residue, pos = [], [], 0
    for match in pattern.finditer(text):
        residue.append(text[pos:match.start()])
        pos = match.end()
        ax = [] if match.group(2) is None else [
            x.strip() for x in match.group(2).split(",") if x.strip()]
        found.append({"name": match.group(1), "axioms": ax})
    residue.append(text[pos:])
    if "".join(residue).strip():
        raise StopRun("UNPARSED_FULL_AUDIT_OUTPUT")
    if [x["name"] for x in found] != [x["name"] for x in target["queries"]]:
        raise StopRun("FULL_AUDIT_QUERY_ORDER_OR_COUNT")
    for got, want in zip(found, target["queries"]):
        if not set(got["axioms"]).issubset(AXIOMS):
            raise StopRun("NONSTANDARD_AXIOM")
        if want["expected_axioms"] == "EMPTY" and got["axioms"]:
            raise StopRun("DEFINITION_DEPENDS_ON_AXIOMS")
    return found

def capture(path, module):
    budget(5.0)
    raw = path.read_bytes()
    pin = ident(raw)
    zipped = gzip.compress(raw, mtime=0)
    encoded = base64.b64encode(zipped).decode("ascii")
    parts = []
    directory = ROOT / "capture" / module
    for number, offset in enumerate(range(0, len(encoded), 260000), 1):
        budget(3.0)
        part = {"encoding": "base64-fragment-of-gzip", "index": number,
                "base64_fragment": encoded[offset:offset + 260000]}
        dest = directory / ("part%03d.json" % number)
        parts.append({"index": number, "path": str(dest),
                      "identity": write_json(dest, part)})
    exact(gzip.decompress(base64.b64decode(encoded, validate=True)), pin, "capture roundtrip")
    result = {"module": module, "object": pin, "object_path": str(path),
              "compressed": ident(zipped), "parts": parts, "roundtrip_exact": True,
              "publication": "LOCAL_CAPTURE_ONLY",
              "encoding": "Concatenate base64_fragment by index; base64-decode; gzip-decompress."}
    write_json(directory / "MANIFEST.json", result)
    return result

def main():
    global ROOT, START, DEADLINE, LOCK
    ap = argparse.ArgumentParser()
    for arg in ("bundle", "bundle-sha256", "owner-record", "workdir", "lean-root", "checker"):
        ap.add_argument("--" + arg, required=True)
    ap.add_argument("--task-start-monotonic", required=True, type=float)
    args = ap.parse_args()
    if not math.isfinite(args.task_start_monotonic):
        raise StopRun("INVALID_TASK_START")
    if not 0 <= PROGRAM_START - args.task_start_monotonic < TOTAL:
        raise StopRun("INVALID_OR_EXHAUSTED_SETUP_CLOCK")
    START = args.task_start_monotonic
    DEADLINE = START + TOTAL
    signal.signal(signal.SIGALRM, on_alarm)
    signal.setitimer(signal.ITIMER_REAL, max(0.001, left() - 2.0))
    owner_raw = Path(args.owner_record).read_bytes()
    owner = json.loads(owner_raw)
    if owner.get("task") != TASK or owner.get("status") != "ACCEPTED_FRESH_OWNER":
        raise StopRun("NO_FRESH_OWNER_ACCEPTANCE")
    required = ("owner", "authorization_reference", "claim_reference")
    if any(not isinstance(owner.get(k), str) or not owner[k].strip()
           or owner[k] in ("PENDING", "UNCLAIMED", "PLACEHOLDER") for k in required):
        raise StopRun("INCOMPLETE_REAL_OWNER_RECORD")
    if owner.get("task_start_monotonic") != START or owner.get("cumulative_budget_seconds") != TOTAL:
        raise StopRun("OWNER_SETUP_CLOCK_MISMATCH")
    if owner.get("native_attempts_before") != 0:
        raise StopRun("FRESH_ONE_ATTEMPT_ONLY")
    for key in ("frozen61_authority", "frozen_exact173_authority", "consumed949_f13_authority"):
        if owner.get(key) is not False:
            raise StopRun("FROZEN_OR_CONSUMED_AUTHORITY")
    raw = Path(args.bundle).read_bytes()
    if hashlib.sha256(raw).hexdigest() != args.bundle_sha256:
        raise StopRun("INPUT_BUNDLE_SHA256_MISMATCH")
    bundle = json.loads(raw)
    driver = Path(__file__).read_bytes()
    exact(driver, bundle["driver_identity"], "driver")
    work = Path(args.workdir).resolve()
    work.mkdir(parents=True, exist_ok=False)
    ROOT = work
    LOCK = (ROOT / "TASK_ENTERED_ONCE.lock").open("x")
    fcntl.flock(LOCK, fcntl.LOCK_EX | fcntl.LOCK_NB)
    R.update({"started_utc": utc(), "task_start_monotonic": START,
              "program_start_monotonic": PROGRAM_START,
              "setup_before_driver_seconds": PROGRAM_START - START,
              "cumulative_budget_seconds": TOTAL,
              "owner": owner, "owner_record_identity": ident(owner_raw),
              "bundle_identity": ident(raw), "driver_identity": ident(driver)})
    save()
    for name, body in (("INPUT_BUNDLE.json", raw), ("OWNER_RECORD.json", owner_raw),
                       ("execute_serial.py", driver)):
        install(ROOT / name, body, ident(body))
    files = static_check(bundle)
    for name, f in files.items():
        install(ROOT / rel(name), f["body"].encode(), f["identity"])
    lean_root = Path(args.lean_root).resolve()
    checker = Path(args.checker).resolve()
    for f in bundle["runtime"]["files"]:
        path = checker if f["role"] == "checker" else lean_root / rel(f["path"])
        TRACKED[str(path)] = file_id(path, f["identity"])
        if (f["role"] == "checker" or f["path"] == "bin/lean") and not os.access(path, os.X_OK):
            raise StopRun("RUNTIME_NOT_EXECUTABLE")
    R["runtime_transport"] = "EXACT_PREEXISTING_OWNER_RUNTIME; no runtime build or installation"
    R["official_checker_source_commit"] = bundle["runtime"]["checker_source_commit"]
    stdlib(bundle, lean_root, "preflight")
    for provider in bundle["providers"]:
        restore(provider)
    preflight = {"status": "ALL_EXACT", "task": TASK, "providers": 10,
                 "provider_source_object_files": 20, "source_nodes": 15,
                 "project_edges": 16, "runtime_files": 5, "standard_files": 1471,
                 "tracked": tracked("preflight"), "proof_commands": 0,
                 "elapsed_seconds": time.monotonic() - START}
    write_json(ROOT / "PREFLIGHT.json", preflight)
    R["status"] = "EXECUTING"
    save()
    env = {"PATH": str(lean_root / "bin") + ":/usr/bin:/bin",
           "LEAN_PATH": str(ROOT / "lib") + ":" + str(lean_root / "lib/lean"),
           "LEAN_SYSROOT": str(lean_root), "OMP_NUM_THREADS": "1",
           "OPENBLAS_NUM_THREADS": "1", "LC_ALL": "C.UTF-8"}
    lean = str(lean_root / "bin/lean")
    for t in bundle["targets"]:
        module = t["module"]
        obj = ROOT / "lib" / rel(module.replace(".", "/") + ".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        if obj.exists():
            raise StopRun("TARGET_OBJECT_ALREADY_PRESENT")
        tr = {"module": module, "source": t["source"], "audit": t["audit"],
              "status": "STRICT_PENDING", "entered": True}
        R["targets"].append(tr)
        save()
        run_stage("01-strict", module,
                  [lean] + FLAGS + ["-o", str(obj), module.replace(".", "/") + ".lean"], env)
        tr["object_after_strict"] = file_id(obj)
        TRACKED[str(obj)] = tr["object_after_strict"]
        tr["status"] = "OFFICIAL_REPLAY_PENDING"
        save()
        replay, text = run_stage("02-official-replay", module,
                                [str(checker), "--verbose", module], env)
        if "replaying " + module not in [s.strip() for s in text.splitlines()]:
            raise StopRun("OFFICIAL_REPLAY_TARGET_MARKER_MISSING")
        replay["target_replayed"] = True
        tr["status"] = "FULL_AUDIT_PENDING"
        save()
        audit, text = run_stage("03-full-audit", module,
                               [lean] + FLAGS + [str(ROOT / t["audit_path"])], env)
        audit["axiom_results"] = check_axioms(text, t)
        tr["object_after_all_gates"] = file_id(obj, tr["object_after_strict"])
        tr["status"] = "ALL_THREE_GATES_PASS_NOT_ADOPTED"
        tr["object_capture"] = capture(obj, module)
        save()
    stdlib(bundle, lean_root, "final")
    R["final_tracked"] = tracked("final")
    budget(1.0)
    R["status"] = "ALL_FIVE_THREE_GATES_PASS_NOT_ADOPTED"
    R["finished_utc"] = utc()
    save()

try:
    main()
except BaseException as exc:
    signal.setitimer(signal.ITIMER_REAL, 0)
    kill_current()
    R["status"] = "FAILED_OR_BLOCKED"
    R["failure"] = {"type": type(exc).__name__, "message": str(exc), "utc": utc(),
                    "elapsed_seconds": time.monotonic() - START}
    if ROOT is not None:
        products = []
        for p in sorted(ROOT.rglob("*")):
            if p.is_file() and p.suffix in (".olean", ".ilean"):
                item = {"path": str(p), "bytes": p.stat().st_size}
                try:
                    if left() > 1.0:
                        item["identity"] = file_id(p)
                    else:
                        item["identity_status"] = "BUDGET_EXPIRED_NOT_HASHED"
                except StopRun:
                    item["identity_status"] = "HASH_INTERRUPTED_BY_BUDGET"
                products.append(item)
        R["preserved_products_including_partial"] = products
        R["unentered_targets"] = "All selected targets absent from the explicit targets list"
        save()
    print(json.dumps({"task": TASK, "status": R["status"], "failure": R["failure"],
                      "adopted": False}), flush=True)
    sys.exit(1)
else:
    signal.setitimer(signal.ITIMER_REAL, 0)
    print(json.dumps({"task": TASK, "status": R["status"],
                      "elapsed_seconds": time.monotonic() - START,
                      "targets": len(R["targets"]), "adopted": False}), flush=True)

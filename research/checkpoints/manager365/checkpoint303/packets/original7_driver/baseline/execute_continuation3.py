#!/usr/bin/env python3
"""Disabled continuation of the original five-target task; no automatic entry.
The outer controller binds the real continuation run and the consumed original ledger.
First three source objects are immutable and restored from their admitted gate histories; only targets four and five are executed.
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
ORIGINAL_SECONDS = 71.851875443
PRIOR_SECONDS = 178.08720870599993
REMAINING = 421.91279129400004
CONSUMED_RUN = 52893349926
CONSUMED2_RUN = 52897286606
ORIGINAL_RUN = 52888368899
ORIGINAL_ATTEMPT = 1
CONTINUATION_ATTEMPT = 3
MEMORY = 8589934592
STACK = 67108864
LOG_CAP = 8388608
FLAGS = ["-j1", "-s65536", "-DElab.async=false",
         "-DwarningAsError=true", "-DautoImplicit=false"]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
START = PROGRAM_START
DEADLINE = START + REMAINING
ROOT = None
CURRENT = None
LOCK = None
TRACKED = {}
CACHE = {}
R = {"schema": "P196_GROWING_RETURN_CONTINUATION_EXECUTION_V1", "task": TASK,
     "original_run_id": ORIGINAL_RUN, "original_attempt": ORIGINAL_ATTEMPT,
     "continuation_attempt": CONTINUATION_ATTEMPT, "prior_seconds": PRIOR_SECONDS,
     "continuation_allowance_seconds": REMAINING,
     "first_three_source_compiles": 0, "first_three_replays": 0, "first_three_audits": 0,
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
        R["cumulative_elapsed_seconds"] = PRIOR_SECONDS + R["elapsed_seconds"]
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
    if p["task"] != TASK or p["status"] != "DATA_ONLY_DISABLED_CONTINUATION":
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

def restore_original_prefix(bundle, original_root):
    c = bundle["continuation"]
    if (c["task"] != TASK or c["original_run_id"] != ORIGINAL_RUN
        or c["original_run_attempt"] != 1 or c["original_attempt"] != 1
        or c["continuation_attempt"] != CONTINUATION_ATTEMPT or c["cap_seconds"] != TOTAL
        or c["prior_seconds"] != PRIOR_SECONDS or c["remaining_seconds"] != REMAINING
        or c["new_proof_stages"] != 6 or c["reused_proof_stages"] != 9):
        raise StopRun("CONTINUATION_ACCOUNTING_OR_SCOPE")
    expected_plan = [
        {"module": t["module"], "mode": "CORRECTED_PROOF_ALL_THREE" if i == 0 else "UNENTERED_ALL_THREE",
         "stages": ["01-strict", "02-official-replay", "03-full-audit"]}
        for i, t in enumerate(bundle["targets"][3:])]
    if c["continuation_plan"] != expected_plan or len(c["original_objects"]) != 3:
        raise StopRun("CONTINUATION_PLAN_DRIFT")
    original_root = Path(original_root).resolve()
    if original_root == ROOT or ROOT in original_root.parents:
        raise StopRun("HISTORY_MUST_BE_OUTSIDE_DRIVER_WORKDIR")
    for member in c["selected_members"]:
        path = original_root / rel(member["relative"])
        if path.is_symlink():
            raise StopRun("ORIGINAL_MEMBER_SYMLINK")
        TRACKED[str(path)] = file_id(path, member["identity"])
    prior_raw = (original_root / "evidence/driver-EXECUTION.json").read_bytes()
    exact(prior_raw, c["original_execution"], "original execution")
    prior = json.loads(prior_raw)
    terminal_raw = (original_root / "history/OUTER_RESULT.json").read_bytes()
    exact(terminal_raw, c["original_outer_result"], "original outer")
    terminal = json.loads(terminal_raw)
    journal_raw = (original_root / "history/SETUP_ATTEMPT.jsonl").read_bytes()
    exact(journal_raw, c["original_journal"], "original journal")
    journal = [json.loads(line) for line in journal_raw.decode().splitlines()]
    ends = [x for x in journal if x.get("kind") == "OUTER_TERMINAL"]
    if (len(ends) != 1 or abs(ends[0]["elapsed_seconds"] - ORIGINAL_SECONDS) > 1e-9
        or terminal.get("status") != "FAILED_OR_BUDGET_STOP"
        or terminal.get("worker_returncode") != 1
        or terminal.get("cleanup_status") != "NO_REMAINING_TASK_DESCENDANTS"
        or terminal.get("run_id") != str(ORIGINAL_RUN)
        or terminal.get("run_attempt") != 1 or terminal.get("elapsed_seconds", TOTAL) > ORIGINAL_SECONDS):
        raise StopRun("ORIGINAL_TERMINAL_OR_CHARGE_MISMATCH")
    if (prior.get("task") != TASK or prior.get("status") != "FAILED_OR_BLOCKED"
        or prior.get("driver_identity") != c["original_driver"]
        or prior.get("bundle_identity") != c["original_input"]
        or prior.get("failure", {}).get("message") != "03-full-audit_PROCESS_FAILURE"
        or prior.get("provider_compile") != 0 or prior.get("provider_replay") != 0
        or len(prior.get("stages", [])) != 9 or len(prior.get("targets", [])) != 3):
        raise StopRun("ORIGINAL_FAILURE_SCOPE_MISMATCH")
    admission_record = c["prefix_admission_record"]
    exact(admission_record["body"].encode(), c["prefix_local_admission"], "original prefix admission")
    admission = json.loads(admission_record["body"])
    if (admission.get("status") != "ADMIT_TWO_LOCAL_MODULES_ORIGINAL_THREE_GATES"
        or admission.get("run", {}).get("id") != ORIGINAL_RUN
        or admission.get("original_execution") != c["original_execution"]["git_blob"]
        or len(admission.get("targets", [])) != 2):
        raise StopRun("LOCAL_ADMISSION_MISMATCH")
    reused = []
    for i, selected in enumerate(c["original_objects"]):
        t = bundle["targets"][i]
        old = prior["targets"][i]
        if (selected["order"] != i + 1 or selected["module"] != t["module"]
            or selected["source"] != t["source"] or old.get("source") != t["source"]
            or old.get("audit") != selected["audit"] or old.get("module") != t["module"]
            or old.get("object_after_strict") != selected["object"]):
            raise StopRun("ORIGINAL_SOURCE_OBJECT_CORRESPONDENCE")
        original_audit = c["audit_repair"]["before"] if i == 2 else t["audit"]
        if selected["audit"] != original_audit:
            raise StopRun("ORIGINAL_AUDIT_BINDING")
        expected_kinds = ["01-strict", "02-official-replay", "03-full-audit"]
        stages = prior["stages"][i * 3:i * 3 + 3]
        if [s.get("kind") for s in stages] != expected_kinds:
            raise StopRun("ORIGINAL_STAGE_ORDER")
        for j, stage in enumerate(stages):
            fail = i == 2 and j == 2
            if (stage.get("module") != t["module"]
                or stage.get("returncode") != (1 if fail else 0)
                or stage.get("status") != ("PROCESS_FAILURE" if fail else "EXIT_ZERO")
                or stage.get("all_inputs_unchanged") is not True
                or stage.get("inputs_before") != stage.get("inputs_after")):
                raise StopRun("ORIGINAL_STAGE_EVIDENCE_MISMATCH")
            log = original_root / "capture/logs" / t["module"] / (stage["kind"] + ".log")
            file_id(log, stage["log_identity"])
            if not fail:
                reused.append({"module": t["module"], "kind": stage["kind"],
                               "original_run_id": ORIGINAL_RUN, "log": stage["log_identity"]})
            if j == 1 and stage.get("target_replayed") is not True:
                raise StopRun("ORIGINAL_REPLAY_TARGET_MISSING")
            if j == 2 and not fail:
                if check_axioms(log.read_text("utf-8"), t) != stage.get("axiom_results"):
                    raise StopRun("ORIGINAL_FULL_AUDIT_RESULTS")
        src = original_root / rel(selected["relative"])
        if i < 2:
            admitted = admission["targets"][i]
            if (old.get("status") != "ALL_THREE_GATES_PASS_NOT_ADOPTED"
                or old.get("object_after_all_gates") != selected["object"]
                or admitted.get("module") != t["module"] or admitted.get("source") != t["source"]
                or admitted.get("audit") != t["audit"] or admitted.get("object") != selected["object"]):
                raise StopRun("ORIGINAL_COMPLETED_TARGET_MISMATCH")
            dest = ROOT / "lib" / rel(t["module"].replace(".", "/") + ".olean")
            install(dest, src.read_bytes(), selected["object"])
            R["targets"].append({"module": t["module"], "source": t["source"], "audit": t["audit"],
                                 "status": "REUSED_LOCAL_ADMITTED_ALL_THREE_GATES", "entered": False,
                                 "object": selected["object"], "admission": c["prefix_local_admission"],
                                 "canonical_adoption": "PENDING", "new_proof_stages": 0})
        else:
            if (old.get("status") != "FULL_AUDIT_PENDING"
                or t["audit"] != c["audit_repair"]["after"]
                or t["source"] != c["audit_repair"]["source"]):
                raise StopRun("AUDIT_ONLY_TARGET_MISMATCH")
            dest = ROOT / "quarantine/lib" / rel(t["module"].replace(".", "/") + ".olean")
            install(dest, src.read_bytes(), selected["object"])
    if len(reused) != 8:
        raise StopRun("INHERITED_GATE_COUNT")
    R["inherited_gate_evidence"] = reused
    R["original_failure"] = prior["failure"]
    R["original_execution_identity"] = c["original_execution"]
    R["prior_terminal_identity"] = c["original_outer_result"]
    event("ORIGINAL_PREFIX_RESTORED", local_admitted=2, historical_audit_validation_pending=1,
          inherited_gates=8, new_source_compiles=0, new_replays=0)

def verify_consumed_continuation(bundle, consumed_root):
    c = bundle["continuation"]
    p = c["consumed_continuation"]
    if (p["run_id"] != CONSUMED_RUN or p["run_attempt"] != 1
        or p["continuation_attempt"] != 1
        or p["head_sha"] != "17efc349b6f416b1d8046e3f0e86f3168b903baa"
        or p["conservative_cumulative_seconds"] != 124.77603842599999
        or p["remaining_seconds"] != 475.223961574 or p["original_cap_seconds"] != TOTAL):
        raise StopRun("CONSUMED_CONTINUATION_SCOPE")
    directory = Path(consumed_root).resolve()
    if directory == ROOT or ROOT in directory.parents:
        raise StopRun("CONSUMED_HISTORY_MUST_BE_OUTSIDE_DRIVER")
    recovery_record = p["recovery_index_record"]
    exact(recovery_record["body"].encode(), p["recovery_index"], "consumed recovery index")
    recovery = json.loads(recovery_record["body"])
    if (recovery["original_run"] != CONSUMED_RUN
        or recovery["original_head"] != p["head_sha"]
        or recovery["artifact_id"] != p["archive"]["artifact_id"]
        or recovery["archive"] != p["archive"]["identity"]):
        raise StopRun("CONSUMED_RECOVERY_INDEX_BINDING")
    recovered = {m["path"]: m for m in recovery["members"]}
    for member in p["records"]:
        match = recovered.get(member["original_archive_path"])
        if (match is None or match["identity"] != member["identity"]
            or match["zip_crc32"] != member["zip_crc32"]
            or match["status"] != "CREATED_AND_WHOLE_READ"):
            raise StopRun("CONSUMED_MEMBER_RECOVERY_JOIN")
        path = directory / rel(member["path"])
        if path.is_symlink():
            raise StopRun("CONSUMED_MEMBER_SYMLINK")
        TRACKED[str(path)] = file_id(path, member["identity"])
    prior = json.loads((directory / "evidence/driver-EXECUTION.json").read_bytes())
    terminal = json.loads((directory / "history/OUTER_RESULT.json").read_bytes())
    bound = json.loads((directory / "history/BOUND_OWNER.json").read_bytes())
    journal = [json.loads(line) for line in
               (directory / "history/SETUP_ATTEMPT.jsonl").read_text("utf-8").splitlines()]
    ends = [x for x in journal if x.get("kind") == "OUTER_TERMINAL"]
    if (len(ends) != 1
        or abs(ends[0]["cumulative_elapsed_seconds"] - p["conservative_cumulative_seconds"]) > 1e-9
        or ORIGINAL_SECONDS + ends[0]["elapsed_seconds"] > p["conservative_cumulative_seconds"]
        or terminal.get("cumulative_elapsed_seconds", TOTAL) > p["conservative_cumulative_seconds"]
        or terminal.get("status") != "FAILED_OR_BUDGET_STOP"
        or terminal.get("worker_returncode") != 1
        or terminal.get("cleanup_status") != "NO_REMAINING_TASK_DESCENDANTS"
        or terminal.get("run_id") != str(CONSUMED_RUN)
        or terminal.get("continuation_attempt") != 1):
        raise StopRun("CONSUMED_TERMINAL_OR_CHARGE")
    if (bound.get("run_id") != CONSUMED_RUN or bound.get("run_attempt") != 1
        or bound.get("expected_head_sha") != p["head_sha"]
        or bound.get("frozen", {}).get("driver") != p["driver"]
        or bound.get("frozen", {}).get("input") != p["input"]):
        raise StopRun("CONSUMED_OWNER_BINDING")
    if (prior.get("task") != TASK or prior.get("status") != "FAILED_OR_BLOCKED"
        or prior.get("driver_identity") != p["driver"] or prior.get("bundle_identity") != p["input"]
        or prior.get("original_execution_identity") != c["original_execution"]
        or prior.get("failure", {}).get("message") != "03-full-audit_PROCESS_FAILURE"
        or any(prior.get(k) != 0 for k in
               ("first_three_source_compiles", "first_three_replays", "provider_compile", "provider_replay"))
        or len(prior.get("stages", [])) != 1 or len(prior.get("targets", [])) != 3
        or len(prior.get("inherited_gate_evidence", [])) != 8):
        raise StopRun("CONSUMED_FAILURE_SCOPE")
    stage = prior["stages"][0]
    target = bundle["targets"][2]
    if (stage.get("module") != target["module"] or stage.get("kind") != "03-full-audit"
        or stage.get("returncode") != 1 or stage.get("status") != "PROCESS_FAILURE"
        or stage.get("all_inputs_unchanged") is not True
        or stage.get("inputs_before") != stage.get("inputs_after")
        or stage.get("log_identity") != p["audit_log"]
        or prior["targets"][2].get("original_object") != c["original_objects"][2]["object"]
        or prior["targets"][2].get("audit") != target["audit"]):
        raise StopRun("CONSUMED_SINGLE_IMPORT_FAILURE")
    log = directory / "capture/logs" / target["module"] / "03-full-audit.log"
    text = log.read_text("utf-8")
    if ("TwoEntryGrowingCoupledNineCore.olean" not in text
        or "does not exist" not in text or "depends on axioms" in text):
        raise StopRun("CONSUMED_IMPORT_DIAGNOSTIC_CHANGED")
    R["consumed_continuation_failure"] = {"run_id": CONSUMED_RUN,
        "execution": p["execution"], "log": p["audit_log"], "terminal": p["outer_result"],
        "journal": p["journal"], "conservative_cumulative_seconds": p["conservative_cumulative_seconds"],
        "new_successful_gates": 0, "new_proof_processes": 1}
    event("CONSUMED_CONTINUATION_PRESERVED", run_id=CONSUMED_RUN,
          prior_seconds=p["conservative_cumulative_seconds"], historical_remaining_gates=7)

def verify_second_continuation(bundle, consumed_root):
    c = bundle["continuation"]
    p = c["consumed_continuation2"]
    if (p["run_id"] != CONSUMED2_RUN or p["run_attempt"] != 1
        or p["continuation_attempt"] != 2
        or p["head_sha"] != "691e9303fc47ea4e52f58b1a8aee8a9ca950a3e5"
        or p["prior_cumulative_seconds"] != 124.77603842599999
        or p["conservative_cumulative_seconds"] != PRIOR_SECONDS
        or p["remaining_seconds"] != REMAINING or p["original_cap_seconds"] != TOTAL):
        raise StopRun("CONSUMED_CONTINUATION2_SCOPE")
    directory = Path(consumed_root).resolve()
    if directory == ROOT or ROOT in directory.parents:
        raise StopRun("CONSUMED2_HISTORY_MUST_BE_OUTSIDE_DRIVER")
    recovery_record = p["recovery_index_record"]
    exact(recovery_record["body"].encode(), p["recovery_index"], "consumed2 recovery")
    recovery = json.loads(recovery_record["body"])
    if (recovery["original_run"] != CONSUMED2_RUN
        or recovery["original_head"] != p["head_sha"]
        or recovery["artifact_id"] != p["archive"]["artifact_id"]
        or recovery["archive"] != p["archive"]["identity"]
        or recovery.get("archive_whole_verified") is not True):
        raise StopRun("CONSUMED2_RECOVERY_BINDING")
    recovered = {m["path"]: m for m in recovery["members"]}
    if len(p["records"]) != 9:
        raise StopRun("CONSUMED2_RECORD_COUNT")
    for member in p["records"]:
        match = recovered.get(member["original_archive_path"])
        if (match is None or match["identity"] != member["identity"]
            or match["zip_crc32"] != member["zip_crc32"]
            or match["status"] != "CREATED_AND_WHOLE_READ"):
            raise StopRun("CONSUMED2_MEMBER_JOIN")
        path = directory / rel(member["path"])
        if path.is_symlink():
            raise StopRun("CONSUMED2_MEMBER_SYMLINK")
        TRACKED[str(path)] = file_id(path, member["identity"])
    prior = json.loads((directory / "evidence/driver-EXECUTION.json").read_bytes())
    terminal = json.loads((directory / "history/OUTER_RESULT.json").read_bytes())
    bound = json.loads((directory / "history/BOUND_OWNER.json").read_bytes())
    journal = [json.loads(line) for line in
               (directory / "history/SETUP_ATTEMPT.jsonl").read_text("utf-8").splitlines()]
    ends = [x for x in journal if x.get("kind") == "OUTER_TERMINAL"]
    if (len(ends) != 1
        or abs(ends[0]["cumulative_elapsed_seconds"] - PRIOR_SECONDS) > 1e-9
        or terminal.get("cumulative_elapsed_seconds", TOTAL) > PRIOR_SECONDS
        or terminal.get("status") != "FAILED_OR_BUDGET_STOP"
        or terminal.get("worker_returncode") != 1
        or terminal.get("cleanup_status") != "NO_REMAINING_TASK_DESCENDANTS"
        or terminal.get("run_id") != str(CONSUMED2_RUN)
        or terminal.get("continuation_attempt") != 2):
        raise StopRun("CONSUMED2_TERMINAL_OR_CHARGE")
    if (bound.get("run_id") != CONSUMED2_RUN or bound.get("run_attempt") != 1
        or bound.get("expected_head_sha") != p["head_sha"]
        or bound.get("frozen", {}).get("driver") != p["driver"]
        or bound.get("frozen", {}).get("input") != p["input"]):
        raise StopRun("CONSUMED2_OWNER_BINDING")
    if (prior.get("task") != TASK or prior.get("status") != "FAILED_OR_BLOCKED"
        or prior.get("driver_identity") != p["driver"] or prior.get("bundle_identity") != p["input"]
        or prior.get("original_execution_identity") != c["original_execution"]
        or prior.get("failure", {}).get("message") != "01-strict_PROCESS_FAILURE"
        or any(prior.get(k) != 0 for k in
               ("first_three_source_compiles", "first_three_replays", "provider_compile", "provider_replay"))
        or len(prior.get("stages", [])) != 2 or len(prior.get("targets", [])) != 4
        or len(prior.get("inherited_gate_evidence", [])) != 8):
        raise StopRun("CONSUMED2_FAILURE_SCOPE")
    target, failed_target = bundle["targets"][2:4]
    audit, failed = prior["stages"]
    selected = c["original_objects"][2]
    if (audit.get("module") != target["module"] or audit.get("kind") != "03-full-audit"
        or audit.get("returncode") != 0 or audit.get("status") != "EXIT_ZERO"
        or audit.get("all_inputs_unchanged") is not True
        or audit.get("inputs_before") != audit.get("inputs_after")
        or audit.get("log_identity") != p["audit_log"]
        or audit.get("same_original_object") != selected["object"]
        or prior["targets"][2].get("source") != target["source"]
        or prior["targets"][2].get("audit") != target["audit"]
        or prior["targets"][2].get("object_after_all_gates") != selected["object"]):
        raise StopRun("CONSUMED2_FIRST_RETURN_AUDIT")
    log = directory / "capture/logs" / target["module"] / "03-full-audit.log"
    axioms = check_axioms(log.read_text("utf-8"), target)
    if axioms != audit.get("axiom_results"):
        raise StopRun("CONSUMED2_FULL14_AXIOMS")
    repair = c["post_return_source_repair"]
    if (failed.get("module") != failed_target["module"] or failed.get("kind") != "01-strict"
        or failed.get("returncode") != 1 or failed.get("status") != "PROCESS_FAILURE"
        or failed.get("all_inputs_unchanged") is not True
        or failed.get("inputs_before") != failed.get("inputs_after")
        or failed.get("log_identity") != p["failure_log"]
        or prior["targets"][3].get("source") != repair["before"]
        or failed_target["source"] != repair["after"]
        or prior["targets"][3].get("audit") != failed_target["audit"]):
        raise StopRun("CONSUMED2_MEASURED_POSTRETURN_FAILURE")
    admission_record = c["first_return_admission_record"]
    exact(admission_record["body"].encode(), c["first_return_admission"], "FirstReturn local admission")
    admission = json.loads(admission_record["body"])
    if (admission.get("status") != "ADMITTED_LOCAL_STRICT_OFFICIAL_SAME_OBJECT_FULL_IMPORTED_AUDIT"
        or admission.get("module") != target["module"] or admission.get("source") != target["source"]
        or admission.get("audit") != target["audit"] or admission.get("object") != selected["object"]
        or admission.get("original_run", {}).get("id") != ORIGINAL_RUN
        or admission.get("corrected_audit_run", {}).get("id") != CONSUMED2_RUN
        or admission.get("full_examples") != 14 or admission.get("explicit_arguments") != 87):
        raise StopRun("FIRST_RETURN_LOCAL_ADMISSION_BINDING")
    relative = rel(target["module"].replace(".", "/") + ".olean")
    source, dest = ROOT / "quarantine/lib" / relative, ROOT / "lib" / relative
    pin = file_id(source, selected["object"])
    if dest.exists() or source.is_symlink():
        raise StopRun("REUSED_FIRST_RETURN_DESTINATION")
    dest.parent.mkdir(parents=True, exist_ok=True)
    os.link(source, dest)
    if not os.path.samestat(source.stat(), dest.stat()):
        raise StopRun("REUSED_FIRST_RETURN_HARDLINK")
    TRACKED[str(dest)] = file_id(dest, pin)
    R["targets"].append({"module": target["module"], "source": target["source"], "audit": target["audit"],
                         "status": "REUSED_LOCAL_ADMITTED_ALL_THREE_GATES", "entered": False,
                         "object": pin, "admission": c["first_return_admission"], "new_proof_stages": 0})
    R["inherited_gate_evidence"].append({"module": target["module"], "kind": "03-full-audit",
        "original_run_id": CONSUMED2_RUN, "log": p["audit_log"], "same_original_object": pin})
    if len(R["inherited_gate_evidence"]) != 9:
        raise StopRun("INHERITED_NINE_GATE_COUNT")
    R["consumed_continuation2_failure"] = {"run_id": CONSUMED2_RUN,
        "execution": p["execution"], "log": p["failure_log"], "terminal": p["outer_result"],
        "journal": p["journal"], "conservative_cumulative_seconds": PRIOR_SECONDS,
        "new_successful_gates": 1, "new_proof_processes": 2}
    event("FIRST_THREE_REUSED_AFTER_HISTORICAL_AUDIT_VALIDATION", inherited_gates=9,
          first_three_new_compile=0, first_three_new_replay=0, first_three_new_audit=0)


def verify_reused_import_root(bundle):
    selected = [{"module": p["module"], "object": p["object"]} for p in bundle["providers"]]
    selected += [{"module": p["module"], "object": p["object"]}
                 for p in bundle["continuation"]["original_objects"]]
    if len(selected) != 13:
        raise StopRun("REUSED_IMPORT_ROOT_COUNT")
    result = []
    for p in selected:
        path = ROOT / "lib" / rel(p["module"].replace(".", "/") + ".olean")
        if path.is_symlink():
            raise StopRun("REUSED_IMPORT_SYMLINK")
        result.append({"module": p["module"], "path": str(path),
                       "object": file_id(path, p["object"])})
    return result

def main():
    global ROOT, START, DEADLINE, LOCK
    ap = argparse.ArgumentParser()
    for arg in ("bundle", "bundle-sha256", "owner-record", "workdir", "lean-root", "checker", "original-root", "consumed-root", "consumed2-root"):
        ap.add_argument("--" + arg, required=True)
    ap.add_argument("--task-start-monotonic", required=True, type=float)
    args = ap.parse_args()
    if not math.isfinite(args.task_start_monotonic):
        raise StopRun("INVALID_TASK_START")
    if not 0 <= PROGRAM_START - args.task_start_monotonic < REMAINING:
        raise StopRun("INVALID_OR_EXHAUSTED_SETUP_CLOCK")
    START = args.task_start_monotonic
    DEADLINE = START + REMAINING
    signal.signal(signal.SIGALRM, on_alarm)
    signal.setitimer(signal.ITIMER_REAL, max(0.001, left() - 2.0))
    owner_raw = Path(args.owner_record).read_bytes()
    owner = json.loads(owner_raw)
    if owner.get("task") != TASK or owner.get("status") != "ACCEPTED_CONTINUATION_OWNER":
        raise StopRun("NO_FRESH_OWNER_ACCEPTANCE")
    required = ("owner", "authorization_reference", "claim_reference")
    if any(not isinstance(owner.get(k), str) or not owner[k].strip()
           or owner[k] in ("PENDING", "UNCLAIMED", "PLACEHOLDER") for k in required):
        raise StopRun("INCOMPLETE_REAL_OWNER_RECORD")
    if owner.get("task_start_monotonic") != START or owner.get("cumulative_budget_seconds") != TOTAL:
        raise StopRun("OWNER_SETUP_CLOCK_MISMATCH")
    if (owner.get("native_attempts_before") != 3 or owner.get("continuation_attempt") != CONTINUATION_ATTEMPT
        or owner.get("original_attempt") != 1 or owner.get("original_run_id") != ORIGINAL_RUN
        or owner.get("prior_seconds") != PRIOR_SECONDS or owner.get("remaining_seconds") != REMAINING
        or owner.get("original_execution") != "3c603750f688391919b816301fd99ed4b5b51448"
        or owner.get("original_outer_result") != "52996d491f2daaa50d0a4a9710604e5e4ebca7bf"
        or owner.get("consumed_run_id") != CONSUMED_RUN
        or owner.get("consumed_execution") != "fbabc629554d5cc458de1ab1bcd55590871a6bf1"
        or owner.get("consumed_journal") != "bdcf1766abaab82b910711ed66421a8e55e75876"
         or owner.get("consumed2_run_id") != CONSUMED2_RUN
         or owner.get("consumed2_execution") != "b5784183cbb3e80939bb4a7ddfda987dd4f48eaa"
         or owner.get("consumed2_journal") != "86c523ff7c0fc7eb53033cbcbee31ec64a222422"):
        raise StopRun("CONTINUATION_OR_CONSUMED_ATTEMPT_MISMATCH")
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
    restore_original_prefix(bundle, args.original_root)
    verify_consumed_continuation(bundle, args.consumed_root)
    verify_second_continuation(bundle, args.consumed2_root)
    reused_imports = verify_reused_import_root(bundle)
    preflight = {"status": "ALL_EXACT", "task": TASK, "providers": 10,
                 "provider_source_object_files": 20, "reused_local_admitted_objects": 3,
                  "pending_audit_objects": 0, "reused_import_root": reused_imports,
                  "new_proof_stages": 6, "source_nodes": 15,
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
    for t in bundle["targets"][3:]:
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
    expected = [(t["module"], k) for t in bundle["continuation"]["continuation_plan"] for k in t["stages"]]
    if [(s["module"], s["kind"]) for s in R["stages"]] != expected:
        raise StopRun("CONTINUATION_SIX_STAGE_SEQUENCE")
    R["status"] = "CONTINUATION_SIX_GATES_PASS_NOT_ADOPTED"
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

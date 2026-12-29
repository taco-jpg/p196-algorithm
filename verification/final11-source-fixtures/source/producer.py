#!/usr/bin/env python3
"""One fixed Final11 source-fixture invocation with separate immutable custody.

The four source files are immutable inputs. This producer never invokes Final11
main(), native compilers, canonical tests, caches, or original Actions endpoints.
"""
from __future__ import annotations
import argparse, base64, datetime as dt, hashlib, json, os, re, resource
from pathlib import Path
import signal, stat, subprocess, sys, tempfile, time
import urllib.error, urllib.request

REPOSITORY = "taco-jpg/p196-algorithm"
PARENT = "682d49d01b369983335b0ed353319161e884b9f0"
BRANCH = "maintenance/final11-source-fixtures301-f26-f28-r1"
CUSTODY = "p196-custody/final11-source-fixtures301-f26-f28-r1"
ACTION = "RUN_FIXED_FINAL11_SOURCE_FIXTURES_ONCE"
OWNER = 301
OWNERSHIP = {"assembly": ("p196-final-physical-migration-union-assembly-20261225", 26),
             "transport": ("p196-final-immutable-base-transport-closure-20261225", 28)}
FILES = {"source-tests/test_final11_fresh_scope.py":{"bytes":28312,"sha256":"2b8289cc5d129093114bdaec2283588d2b4f5ddcc1c7c1712a31e2cdbf26a58a","git_blob":"73e0ae183d4651a3fdef8e5b2cc8befc6b9e2de4"},"core/controls/final11.py":{"bytes":162653,"sha256":"27eb0615730384e5a499804e99e89e06a0a8be6a8fc84d9864b441e76f4a6a08","git_blob":"12408e68b743c31a7ad43954effbf8b2623d8dce"},"host/source/host_final11.py":{"bytes":99986,"sha256":"0558313981d15439c4bfe80449c7843f91f8b5a8d7d6558fef2d3ca581c564b3","git_blob":"c11f06d333f445acf5dbec788ec0eb69c5f5552b"},"core/controls/final11-plan.json":{"bytes":70556,"sha256":"86aa12d443ba4c9dafa565fcb39c12afe94e6dbd3072d55c64af092b9efb7c4f","git_blob":"e5ce3db51c0dbc7b9f97d41284c66ef982d2f1d5"}}
TEST_NAMES = ["test_01_actual_plan_is_inert_and_source_pins_join","test_02_all_seven_exact_count_boundaries","test_03_required_final_selectors_and_complete_pins","test_04_exact_original_aliases_match_both_actual_implementations","test_05_extension_donor_ledger_and_old_action_rejected","test_06_missing_or_extra_original_and_stale_role_pin_rejected","test_07_current_source_helper_consumers_and_attempt_join","test_08_zero_credit_and_all_five_audits_required","test_09_retained_constants_and_actual_early_identity_guard","test_10_exact_runtime_limits_and_exports","test_11_whole_phase_log_and_literal_query_rejections","test_12_complete_mathematical_map_and_existing_gate_inventory","test_13_shared_actual_scope_functions_are_literal_equal","test_14_all_five_fresh_audit_sources_survive_final_packaging"]
ARGV = ["python3", "-I", "-B", "source-tests/test_final11_fresh_scope.py", "-v"]
CAPS = {"wall_seconds":45, "cpu_seconds":45, "cleanup_seconds":5,
        "address_space_bytes":1073741824, "stack_bytes":67108864,
        "stdout_bytes":1048576, "stderr_bytes":1048576}
MAX_HTTP = 48
MAX_RESPONSE = 4 * 1024 * 1024
MAX_EVIDENCE = 16 * 1024 * 1024
DATA_FILES = ("tests.stdout", "tests.stderr", "execution.json", "run.stdout",
              "run.stderr", "run-outer-exit.json", "claim.json", "publication-request.json")
SOURCE_ROOT = None
SEED = OUT = None
API_COUNT = 0
API_DEADLINE = None
API_JOURNAL = []

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def pin(raw):
    return {"bytes":len(raw), "sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def strict(raw):
    def unique(pairs):
        value = {}
        for key, item in pairs:
            need(key not in value, "Duplicate JSON key")
            value[key] = item
        return value
    def invalid(_):
        raise ValueError("Nonfinite JSON")
    return json.loads(raw, object_pairs_hook=unique, parse_constant=invalid)

def encoded(value):
    return (json.dumps(value, sort_keys=True, separators=(",",":"), ensure_ascii=False) + "\n").encode()

def exact_pin(value):
    need(isinstance(value, dict) and set(value) == {"bytes","sha256","git_blob"},
         "Complete identity required")
    need(type(value["bytes"]) is int and value["bytes"] >= 0
         and re.fullmatch("[0-9a-f]{64}", value["sha256"] or "")
         and re.fullmatch("[0-9a-f]{40}", value["git_blob"] or ""), "Invalid complete identity")
    return value

def read(path, limit):
    info = path.lstat()
    need(stat.S_ISREG(info.st_mode) and info.st_nlink == 1 and info.st_size <= limit,
         "Bounded regular file required")
    with path.open("rb") as stream:
        raw = stream.read(limit + 1)
    need(len(raw) == info.st_size and len(raw) <= limit, "Complete bounded read required")
    return raw

def write(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    with os.fdopen(os.open(path, os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW, 0o600), "wb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    need(read(path, len(raw)) == raw, "Literal local readback differs")

def atomic(path, value, *, initial=False):
    raw = encoded(value)
    fd, temporary = tempfile.mkstemp(prefix="." + path.name + ".", dir=path.parent)
    try:
        with os.fdopen(fd, "wb") as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())
        need(not path.is_symlink(), "No symlink receipt replacement")
        if initial:
            os.link(temporary, path)
        else:
            os.replace(temporary, path)
    finally:
        try:
            os.unlink(temporary)
        except FileNotFoundError:
            pass

def now():
    return dt.datetime.now(dt.timezone.utc).isoformat().replace("+00:00", "Z")

def instant(value):
    need(isinstance(value, str) and value.endswith("Z"), "Strict UTC timestamp required")
    result = dt.datetime.fromisoformat(value[:-1] + "+00:00")
    need(result.tzinfo is not None, "Aware timestamp required")
    return result

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *args, **kwargs):
        raise RuntimeError("Git redirect rejected")

def api(method, suffix, value=None, allow_missing=False):
    global API_COUNT
    need(method in ("GET","POST","PATCH") and suffix.startswith("/git/"), "Only ordinary Git API")
    need("?" not in suffix and ".." not in suffix and "\\" not in suffix, "Fixed Git path required")
    need(API_COUNT < MAX_HTTP and time.monotonic() < API_DEADLINE, "Finite Git budget exhausted")
    token = os.environ.get("GH_TOKEN", "")
    need(token and "\r" not in token and "\n" not in token, "Git credential unavailable")
    raw_request = None if value is None else encoded(value)
    need(raw_request is None or len(raw_request) <= MAX_RESPONSE, "Bounded Git request required")
    request = urllib.request.Request("https://api.github.com/repos/" + REPOSITORY + suffix,
        data=raw_request, method=method, headers={"Authorization":"Bearer " + token,
        "Accept":"application/vnd.github+json", "X-GitHub-Api-Version":"2022-11-28",
        "Content-Type":"application/json"})
    API_COUNT += 1
    row = {"method":method, "path":suffix, "request":None if raw_request is None else pin(raw_request)}
    try:
        with urllib.request.build_opener(NoRedirect()).open(request, timeout=min(20, max(0.1, API_DEADLINE-time.monotonic()))) as response:
            raw = response.read(MAX_RESPONSE + 1)
            status = response.status
    except urllib.error.HTTPError as error:
        raw = error.read(MAX_RESPONSE + 1)
        status = error.code
        need(len(raw) <= MAX_RESPONSE, "Git error response limit exceeded")
        row.update(status=status, response_identity=pin(raw))
        API_JOURNAL.append(row)
        if allow_missing and status == 404:
            return None
        raise RuntimeError("Git API rejected fixed operation: " + str(status)) from None
    need(len(raw) <= MAX_RESPONSE, "Git response limit exceeded")
    row.update(status=status, response_identity=pin(raw))
    API_JOURNAL.append(row)
    need(status in (200,201), "Unexpected Git status")
    return strict(raw)

def blob_get(identity):
    exact_pin(identity)
    value = api("GET", "/git/blobs/" + identity["git_blob"])
    need(value.get("sha") == identity["git_blob"] and value.get("encoding") == "base64",
         "Git blob envelope differs")
    raw = base64.b64decode(value["content"].replace("\n", ""), validate=True)
    need(pin(raw) == identity, "Complete Git blob readback differs")
    return raw

def blob_put(raw):
    identity = pin(raw)
    value = api("POST", "/git/blobs", {"content":base64.b64encode(raw).decode(), "encoding":"base64"})
    need(value.get("sha") == identity["git_blob"], "Created blob differs")
    return identity

def flat_tree(files):
    rows = [{"path":name, "mode":"100644", "type":"blob", "sha":value["git_blob"]}
            for name, value in sorted(files.items())]
    raw = b"".join(b"100644 " + row["path"].encode() + b"\0" + bytes.fromhex(row["sha"]) for row in rows)
    expected = hashlib.sha1(b"tree " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    value = api("POST", "/git/trees", {"tree":rows})
    need(value.get("sha") == expected, "Created flat tree differs")
    actual = api("GET", "/git/trees/" + expected)
    got = [{k:r[k] for k in ("path","mode","type","sha")} for r in actual.get("tree",[])]
    need(actual.get("sha") == expected and not actual.get("truncated") and got == rows,
         "Complete flat tree readback differs")
    return expected

def commit_put(tree, parents, message):
    value = api("POST", "/git/commits", {"tree":tree, "parents":parents, "message":message})
    sha = value.get("sha", "")
    need(re.fullmatch("[0-9a-f]{40}", sha), "Created commit identity absent")
    actual = api("GET", "/git/commits/" + sha)
    need(actual.get("sha") == sha and actual["tree"]["sha"] == tree
         and [p["sha"] for p in actual["parents"]] == parents, "Actual commit/parents differ")
    return sha, actual

def observed_ref(branch, expected=None, absent=False):
    value = api("GET", "/git/ref/heads/" + branch, allow_missing=absent)
    if absent:
        need(value is None, "Fresh custody branch is required")
        return None
    need(value and value["ref"] == "refs/heads/" + branch and value["object"]["type"] == "commit"
         and value["object"]["sha"] == expected, "Exact fixed ref changed")
    return value

def approvals():
    source_raw = read(SEED/"SOURCE.json", 65536)
    input_raw = read(SEED/"INPUT.json", 65536)
    auth_raw = read(SEED/"AUTHORITY.json", 131072)
    source, selected, authority = map(strict, (source_raw,input_raw,auth_raw))
    seed = strict(read(SEED/"controller.json", 1048576))
    need(source["schema"] == "p196.final11.fixture-source-review.v1"
         and source["status"] == "PASS_SOURCE_ONLY" and source["reviewer_task"] == "/root"
         and source["action"] == ACTION and source["fixture_files"] == FILES
         and source["test_names"] == TEST_NAMES and source["actual_execution_accepted"] is False,
         "Genuine exact Root SOURCE review required")
    exact_pin(source["independent_review"])
    need(pin(read(Path(__file__), 131072)) == exact_pin(source["helper"])
         and pin(read(SEED/"workflow.yml", 65536)) == exact_pin(source["workflow"]),
         "Reviewed producer code differs")
    need(selected["schema"] == "p196.final11.fixture-input-review.v1"
         and selected["status"] == "PASS_FIXED_FOUR_SOURCE_INPUTS" and selected["reviewer_task"] == "/root"
         and selected["source_review"] == pin(source_raw) and selected["fixture_files"] == FILES
         and selected["parent"] == PARENT and selected["producer_branch"] == BRANCH
         and selected["custody_branch"] == CUSTODY and selected["argv"] == ARGV
         and selected["native_candidate"] is None, "Exact Root INPUT review required")
    exact_pin(selected["parent_actual_review"])
    need(authority["schema"] == "p196.final11.fixture-authority.v1"
         and authority["status"] == "AUTHORIZED_ONCE" and authority["reviewer_task"] == "/root"
         and authority["action"] == ACTION and authority["owner_agent"] == OWNER
         and authority["source_review"] == pin(source_raw) and authority["input_review"] == pin(input_raw)
         and authority["parent"] == PARENT and authority["producer_branch"] == BRANCH
         and authority["custody_branch"] == CUSTODY and authority["argv"] == ARGV
         and authority["fixture_limits"] == CAPS and authority["attempt"] == 1
         and authority["native_invocations"] == 0 and authority["original_Actions_requests"] == 0,
         "Fresh finite fixture-only authority required")
    moment = dt.datetime.now(dt.timezone.utc)
    issued, expires = instant(authority["issued_at"]), instant(authority["expires_at"])
    need(issued <= moment < expires and 0 < (expires-issued).total_seconds() <= 3600,
         "Current finite authority window required")
    need(set(authority["ownership"]) == set(OWNERSHIP), "Exact two ownership records required")
    for name, (task, fence) in OWNERSHIP.items():
        lease = authority["ownership"][name]
        need(lease["task"] == task and lease["owner_agent"] == OWNER and lease["fence"] == fence
             and lease["active"] is True and instant(lease["observed_at"]) <= moment < instant(lease["expires_at"]),
             "Genuine current26/28 ownership required")
        exact_pin(lease["complete_original_evidence"])
    need(seed["repository"] == REPOSITORY and seed["branch"] == BRANCH
         and seed["parent"] == PARENT and seed["attempt"] == 1
         and seed["commit"] == os.environ.get("GITHUB_SHA")
         and seed["run_id"] == int(os.environ["GITHUB_RUN_ID"])
         and seed["source"] == pin(source_raw) and seed["input"] == pin(input_raw)
         and seed["authority"] == pin(auth_raw), "Actual isolated controller joins differ")
    event_raw = read(Path(os.environ["GITHUB_EVENT_PATH"]), 1048576)
    event = strict(event_raw)
    need(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
         and os.environ.get("GITHUB_EVENT_NAME") == "push"
         and os.environ.get("GITHUB_RUN_ATTEMPT") == "1"
         and os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH
         and event.get("created") is False and event.get("deleted") is False
         and event.get("forced") is False and event.get("before") == PARENT
         and event.get("after") == seed["commit"], "Exact first nonforce update required")
    return {"source_raw":source_raw.decode(), "input_raw":input_raw.decode(),
            "authority_raw":auth_raw.decode(), "source":source, "input":selected,
            "authority":authority, "controller":seed, "event_raw":event_raw.decode()}

def source_snapshot(root):
    found = {}
    directory_count = 0
    observed_directories = set()
    expected_directories = {"", "source-tests", "core", "core/controls", "host", "host/source"}
    for current, dirs, files in os.walk(root, followlinks=False):
        relative_directory = Path(current).relative_to(root).as_posix()
        observed_directories.add("" if relative_directory == "." else relative_directory)
        need(observed_directories <= expected_directories, "Unexpected source directory")
        directory_count += 1
        need(directory_count <= 32 and len(found) + len(files) <= 32, "Fixed source layout exceeded")
        for name in dirs:
            need(not (Path(current)/name).is_symlink(), "Source directory symlink rejected")
        for name in files:
            path = Path(current)/name
            relative = path.relative_to(root).as_posix()
            need(relative in FILES, "Unexpected source file")
            raw = read(path, FILES[relative]["bytes"])
            need(stat.S_IMODE(path.lstat().st_mode) == 0o644, "Exact source file mode required")
            found[relative] = {"mode":"100644", **pin(raw)}
    need(observed_directories == expected_directories, "Exact source directory set required")
    need(set(found) == set(FILES), "All four exact source files required")
    for name, expected in FILES.items():
        need({k:found[name][k] for k in ("git_blob","bytes","sha256")} == expected,
             "Current complete source identity differs")
    return found

def named_outcomes(raw):
    text = raw.decode("utf-8", errors="strict")
    found = []
    for line in text.splitlines():
        match = re.fullmatch(r"(test_[A-Za-z0-9_]+) \(([^\r\n)]+)\) \.\.\. (.+)", line)
        if match:
            name, scope, outcome = match.groups()
            need(name in TEST_NAMES and scope in ("__main__.CurrentFullSourceFixtures",
                 "__main__.CurrentFullSourceFixtures." + name), "Unexpected fixture result identity")
            need(outcome == "ok", "Every selected fixture must pass without skip")
            found.append(name)
    summaries = re.findall(r"(?m)^Ran ([0-9]+) tests in ([0-9]+(?:\.[0-9]+)?)s$", text)
    need(len(found) == 14 and set(found) == set(TEST_NAMES) and len(set(found)) == 14,
         "Exactly14 distinct successful owned methods required")
    need(len(summaries) == 1 and summaries[0][0] == "14", "Exactly14 reported actual tests required")
    need([line for line in text.splitlines() if line.strip()][-1] == "OK",
         "Unqualified successful unittest terminal required")
    need(not re.search(r"(?im)^(?:FAILED|ERROR:|FAIL:|OK \()|\.\.\. (?:skipped|expected failure|unexpected success)", text),
         "Failure/error/skip/expected-failure/unexpected-success rejected")
    return {"test_names":found, "tests":14, "failures":0, "errors":0,
            "skips":0, "expected_failures":0, "unexpected_successes":0}

def limits():
    resource.setrlimit(resource.RLIMIT_AS, (CAPS["address_space_bytes"], CAPS["address_space_bytes"]))
    resource.setrlimit(resource.RLIMIT_CPU, (CAPS["cpu_seconds"], CAPS["cpu_seconds"]))
    resource.setrlimit(resource.RLIMIT_STACK, (CAPS["stack_bytes"], CAPS["stack_bytes"]))
    resource.setrlimit(resource.RLIMIT_FSIZE, (CAPS["stdout_bytes"], CAPS["stdout_bytes"]))

def group_exists(pid):
    try:
        os.killpg(pid, 0)
        return True
    except ProcessLookupError:
        return False

def kill_group(pid):
    try:
        os.killpg(pid, signal.SIGKILL)
    except ProcessLookupError:
        pass

def capture(root):
    begin = time.monotonic()
    result = {"argv":ARGV, "cwd":str(root), "started_at":now(), "finished_at":None,
              "elapsed_seconds":None, "returncode":None, "runner_status":"STARTING",
              "wall_limit_reached":False, "output_limit_reached":False,
              "interruption_signal":None, "remaining_descendants":False,
              "complete_streams":False, "limits":CAPS, "outcomes":None}
    child_env = {"PATH":str(Path(sys.executable).resolve().parent) + os.pathsep + os.defpath,
                 "LANG":"C.UTF-8", "LC_ALL":"C.UTF-8", "TMPDIR":str(SEED/"tmp")}
    result["environment"] = child_env
    process = None
    interrupted = {"signal":None}
    old_handlers = {}
    def receive(signum, frame):
        interrupted["signal"] = interrupted["signal"] or signum
        if process is not None:
            kill_group(process.pid)
    for signum in (signal.SIGINT, signal.SIGTERM):
        old_handlers[signum] = signal.signal(signum, receive)
    streams = []
    cleanup_end = None
    finalization_errors = []
    try:
        for name in ("tests.stdout","tests.stderr"):
            streams.append(os.fdopen(os.open(OUT/name, os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW, 0o600), "wb"))
        process = subprocess.Popen(ARGV, cwd=root, env=child_env, stdin=subprocess.DEVNULL,
             stdout=streams[0], stderr=streams[1], start_new_session=True,
             close_fds=True, preexec_fn=limits)
        result["pid"] = process.pid
        result["runner_status"] = "RUNNING"
        deadline = begin + CAPS["wall_seconds"]
        while process.poll() is None:
            if interrupted["signal"] is not None:
                kill_group(process.pid)
                break
            if time.monotonic() >= deadline:
                result["wall_limit_reached"] = True
                kill_group(process.pid)
                break
            if any((OUT/name).stat().st_size > CAPS[key] for name,key in
                   (("tests.stdout","stdout_bytes"),("tests.stderr","stderr_bytes"))):
                result["output_limit_reached"] = True
                kill_group(process.pid)
                break
            time.sleep(0.02)
        cleanup_end = time.monotonic() + CAPS["cleanup_seconds"]
        process.wait(timeout=max(0.001, cleanup_end-time.monotonic()))
        if group_exists(process.pid):
            result["remaining_descendants"] = True
            kill_group(process.pid)
            while group_exists(process.pid) and time.monotonic() < cleanup_end:
                time.sleep(0.02)
            need(not group_exists(process.pid), "Complete process-group cleanup failed")
        result["returncode"] = process.returncode
        result["runner_status"] = "EXITED"
    except Exception as error:
        result["runner_status"] = "CAPTURE_FAILED"
        result["error"] = {"type":type(error).__name__, "message":str(error)[:1024]}
    finally:
        if process is not None:
            kill_group(process.pid)
            if process.poll() is None:
                try:
                    cleanup_end = cleanup_end or (time.monotonic() + CAPS["cleanup_seconds"])
                    process.wait(timeout=max(0.001, cleanup_end-time.monotonic()))
                except subprocess.TimeoutExpired:
                    result["runner_status"] = "CLEANUP_FAILED"
            result["returncode"] = process.returncode
        for stream in streams:
            try:
                stream.flush()
                os.fsync(stream.fileno())
            except OSError as error:
                finalization_errors.append({"type":type(error).__name__, "errno":error.errno})
            finally:
                try:
                    stream.close()
                except OSError as error:
                    finalization_errors.append({"type":type(error).__name__, "errno":error.errno})
        for signum, old in old_handlers.items():
            signal.signal(signum, old)
        result["interruption_signal"] = interrupted["signal"]
        result["finished_at"] = now()
        result["elapsed_seconds"] = round(time.monotonic()-begin, 6)
    for name,key in (("tests.stdout","stdout_bytes"),("tests.stderr","stderr_bytes")):
        raw = read(OUT/name, CAPS[key])
        result[name] = pin(raw)
        if len(raw) > CAPS[key] or (len(raw) == CAPS[key] and result["returncode"] != 0):
            result["output_limit_reached"] = True
    result["finalization_errors"] = finalization_errors
    result["complete_streams"] = (not finalization_errors and result["runner_status"] == "EXITED"
        and result["returncode"] is not None and not result["remaining_descendants"]
        and not result["wall_limit_reached"] and not result["output_limit_reached"]
        and result["interruption_signal"] is None)
    if result["complete_streams"] and result["returncode"] == 0:
        try:
            result["outcomes"] = named_outcomes(read(OUT/"tests.stderr", CAPS["stderr_bytes"]))
        except Exception as error:
            result["outcome_error"] = {"type":type(error).__name__, "message":str(error)[:1024]}
    result["accepted"] = bool(result["complete_streams"] and result["returncode"] == 0
                               and result["outcomes"] is not None)
    return result

def durable_claim(controls):
    observed_ref(BRANCH, controls["controller"]["commit"])
    observed_ref(CUSTODY, absent=True)
    claim = {"schema":"p196.final11.fixture-invocation-claim.v1",
             "action":ACTION, "repository":REPOSITORY, "producer":controls["controller"]["commit"],
             "producer_tree":controls["controller"]["tree"], "run_id":controls["controller"]["run_id"],
             "attempt":1, "source":pin(controls["source_raw"].encode()),
             "input":pin(controls["input_raw"].encode()), "authority":pin(controls["authority_raw"].encode()),
             "created_at":now(), "status":"CLAIMED_BEFORE_TEST_EXECUTION",
             "fixture_files":FILES, "argv":ARGV, "native":0, "canonical_tests":0}
    raw = encoded(claim)
    identity = blob_put(raw)
    need(blob_get(identity) == raw, "Claim body full readback differs")
    tree = flat_tree({"claim.json":identity})
    commit, provider = commit_put(tree, [], "Claim one fixed Final11 source-fixture invocation")
    value = api("POST", "/git/refs", {"ref":"refs/heads/" + CUSTODY, "sha":commit})
    need(value["ref"] == "refs/heads/" + CUSTODY and value["object"]["sha"] == commit,
         "Fresh durable claim creation differs")
    observed_ref(CUSTODY, commit)
    write(OUT/"claim.json", raw)
    state = {"commit":commit, "tree":tree, "body":identity, "provider":provider}
    write(SEED/"claim-state.json", encoded(state))
    return state

def run():
    global SOURCE_ROOT
    initial = sorted(p.name for p in OUT.iterdir())
    need(initial == ["run.stderr","run.stdout"]
         and all(read(OUT/name, 0) == b"" for name in initial), "Fresh two empty outer streams required")
    record = {"schema":"p196.final11.owned-source-fixture-execution.v1",
              "status":"NOT_EXECUTED", "started_at":now(), "finished_at":None,
              "fixture_files":FILES, "expected_names":TEST_NAMES, "argv":ARGV,
              "controls":None, "claim":None, "before":None, "after":None, "capture":None,
              "producer_python":sys.version, "source_unchanged":False,
              "native_execution":0, "canonical_tests_executed":0, "FULL_acceptance":False,
              "official_replay_acceptance":False, "actual_final11_execution":False,
              "test_success":False, "publication":None, "artifact_upload":None}
    atomic(OUT/"execution.json", record, initial=True)
    try:
        controls = approvals()
        record["controls"] = controls
        SOURCE_ROOT = SEED/"source"
        need(not SOURCE_ROOT.exists() and not SOURCE_ROOT.is_symlink(), "Fresh isolated source root required")
        SOURCE_ROOT.mkdir(mode=0o700)
        (SEED/"tmp").mkdir(mode=0o700)
        for name, identity in FILES.items():
            path = SOURCE_ROOT/name
            raw = blob_get(identity)
            write(path, raw)
            path.chmod(0o644)
        record["before"] = source_snapshot(SOURCE_ROOT)
        approvals()
        record["claim"] = durable_claim(controls)
        record["status"] = "RUNNING"
        atomic(OUT/"execution.json", record)
        current = approvals()
        remaining = CAPS["wall_seconds"] + CAPS["cleanup_seconds"]
        moment = dt.datetime.now(dt.timezone.utc)
        need((instant(current["authority"]["expires_at"])-moment).total_seconds() >= remaining
             and all((instant(row["expires_at"])-moment).total_seconds() >= remaining
                     for row in current["authority"]["ownership"].values()),
             "Authority and ownership must cover the entire fixed fixture envelope")
        record["capture"] = capture(SOURCE_ROOT)
        record["after"] = source_snapshot(SOURCE_ROOT)
        record["source_unchanged"] = record["before"] == record["after"]
        record["test_success"] = bool(record["capture"]["accepted"] and record["source_unchanged"])
        record["status"] = "PASSED_14_SOURCE_FIXTURES_ONLY" if record["test_success"] else "FAILED_SOURCE_FIXTURES"
    except Exception as error:
        record["status"] = "FAILED_OR_NOT_EXECUTED"
        record["error"] = {"type":type(error).__name__, "message":str(error)[:1024]}
        print("Fixture producer failed: " + type(error).__name__ + ": " + str(error)[:1024], file=sys.stderr)
    finally:
        for name in ("tests.stdout","tests.stderr"):
            if not (OUT/name).exists():
                write(OUT/name, b"")
        record["finished_at"] = now()
        record["git_calls_so_far"] = API_COUNT
        record["git_journal"] = list(API_JOURNAL)
        atomic(OUT/"execution.json", record)
        atomic(SEED/"runtime-state.json", {"api_count":API_COUNT, "api_journal":API_JOURNAL})
    return 0 if record["test_success"] else 1

def publish():
    controls = approvals()
    claim = strict(read(SEED/"claim-state.json", 65536))
    execution_raw = read(OUT/"execution.json", 2*1024*1024)
    execution = strict(execution_raw)
    need(execution["controls"] == controls and execution["claim"] == claim,
         "Fixed invocation/claim controls differ")
    need(execution["native_execution"] == 0 and execution["canonical_tests_executed"] == 0
         and execution["FULL_acceptance"] is False and execution["official_replay_acceptance"] is False,
         "Fixture-only evidence scope required")
    outer = strict(read(OUT/"run-outer-exit.json", 1024))
    need(set(outer) == {"exit"} and type(outer["exit"]) is int and 0 <= outer["exit"] <= 255,
         "Actual run-helper outer exit required")
    need(not execution["test_success"] or outer["exit"] == 0, "Successful fixture phase requires true outer0")
    if execution["capture"] is not None:
        for name in ("tests.stdout","tests.stderr"):
            need(pin(read(OUT/name, 1048576)) == execution["capture"][name],
                 "Complete immutable fixture stream changed")
    expected_before = set(DATA_FILES) - {"publication-request.json"}
    need(set(p.name for p in OUT.iterdir()) == expected_before, "Exact original evidence files required")
    originals = {}
    for name in sorted(expected_before):
        limit = 1048576 if name.startswith("tests.") else (2*1048576 if name == "execution.json" else 65536)
        raw = read(OUT/name, limit)
        originals[name] = pin(raw)
    request = {"schema":"p196.final11.fixture-publication-request.v1",
               "status":"PREPUBLICATION_FIXED_ORIGINALS", "source":pin(controls["source_raw"].encode()),
               "input":pin(controls["input_raw"].encode()), "authority":pin(controls["authority_raw"].encode()),
               "producer_commit":controls["controller"]["commit"], "run_id":controls["controller"]["run_id"],
               "attempt":1, "custody_branch":CUSTODY, "required_parent":claim["commit"],
               "originals":originals, "fixture_test_success":execution["test_success"],
               "actual_DATA_commit":None, "artifact_upload":None, "native_credit":0,
               "qualification":"This original is created before publication; later Git/provider facts are separate."}
    write(OUT/"publication-request.json", encoded(request))
    files = {name:pin(read(OUT/name, 2*1048576)) for name in DATA_FILES}
    need(sum(v["bytes"] for v in files.values()) <= MAX_EVIDENCE, "Complete output bound exceeded")
    observed_ref(BRANCH, controls["controller"]["commit"])
    observed_ref(CUSTODY, claim["commit"])
    for name in DATA_FILES:
        need(blob_put(read(OUT/name, 2*1048576)) == files[name], "Exact original publication differs")
    tree = flat_tree(files)
    commit, commit_provider = commit_put(tree, [claim["commit"]],
        "Preserve complete Final11 source-fixture output for run " + str(controls["controller"]["run_id"]))
    value = api("PATCH", "/git/refs/heads/" + CUSTODY, {"sha":commit, "force":False})
    need(value["ref"] == "refs/heads/" + CUSTODY and value["object"]["sha"] == commit,
         "Sole claim-child custody update differs")
    actual_ref = observed_ref(CUSTODY, commit)
    for name, identity in files.items():
        need(blob_get(identity) == read(OUT/name, 2*1048576), "Whole published original readback differs")
    result = {"schema":"p196.final11.fixture-publication-result.v1",
              "status":"COMPLETE_8_ORIGINALS_PUBLISHED", "commit":commit, "tree":tree,
              "parents":[claim["commit"]], "ref":CUSTODY, "files":files,
              "actual_commit_provider":commit_provider, "actual_ref_provider":actual_ref,
              "fixture_test_success":execution["test_success"], "native_credit":0,
              "git_calls":API_COUNT, "git_journal":API_JOURNAL,
              "artifact_upload":None,
              "qualification":"Git custody success is separate from the fixed fixture result and from all native/canonical acceptance."}
    atomic(SEED/"publication-result.json", result)
    print(json.dumps({"status":result["status"], "commit":commit, "tree":tree,
                      "fixture_test_success":execution["test_success"], "native_credit":0}, sort_keys=True))
    return 0

def main():
    global SEED, OUT, API_COUNT, API_DEADLINE, API_JOURNAL
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("run","publish"))
    parser.add_argument("--seed", type=Path, required=True)
    args = parser.parse_args()
    os.umask(0o077)
    need(os.environ.get("GITHUB_RUN_ID","").isdigit(), "Actual run identity required")
    expected = Path(os.environ["RUNNER_TEMP"])/("p196-final11-fixture-" + os.environ["GITHUB_RUN_ID"] + "-1")
    SEED = args.seed
    need(SEED.is_absolute() and not SEED.is_symlink() and SEED.resolve() == expected.resolve(),
         "Exact fresh owned seed directory required")
    need(SEED.stat().st_uid == os.getuid() and stat.S_IMODE(SEED.stat().st_mode) == 0o700,
         "Private seed directory required")
    OUT = SEED/"evidence"
    need(OUT.is_dir() and not OUT.is_symlink(), "Private fixed evidence directory required")
    controller = strict(read(SEED/"controller.json", 1048576))
    need(controller["http_calls"] == 8, "Exact eight-read bootstrap required")
    API_COUNT = controller["http_calls"]
    API_JOURNAL = list(controller["git_journal"])
    resource.setrlimit(resource.RLIMIT_AS, (1073741824,1073741824))
    resource.setrlimit(resource.RLIMIT_CPU, (60,60))
    resource.setrlimit(resource.RLIMIT_STACK, (67108864,67108864))
    API_DEADLINE = time.monotonic() + (90 if args.mode == "run" else 180)
    if args.mode == "publish":
        previous = strict(read(SEED/"runtime-state.json", 1048576))
        API_COUNT = previous["api_count"]
        API_JOURNAL = previous["api_journal"]
    try:
        return run() if args.mode == "run" else publish()
    except Exception as error:
        detail = {"schema":"p196.final11.fixture-producer-error.v1", "mode":args.mode,
                  "type":type(error).__name__, "message":str(error)[:1024],
                  "git_calls":API_COUNT, "git_journal":API_JOURNAL, "native_credit":0}
        atomic(SEED/(args.mode + "-producer-error.json"), detail)
        print("Fixture producer failed: " + type(error).__name__ + ": " + str(error)[:1024], file=sys.stderr)
        return 1

if __name__ == "__main__":
    raise SystemExit(main())

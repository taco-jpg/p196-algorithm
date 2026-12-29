#!/usr/bin/env python3
"""Fixed chained-progress consumer19 and Final11 source fixtures; never native work."""
import argparse
import base64
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import selectors
import signal
import stat
import subprocess
import sys
import time

REPO = "taco-jpg/p196-algorithm"
BRANCH = "maintenance/subject-migration-chained-progress-fixtures301"
PARENT = "1f1939907a2da3fd91bcda1b6eea56559753484d"
FENCES = {"assembly": 29, "transport": 31, "organization": 35}
MIB = 1048576
INTERRUPTED = None


def need(ok, message):
    if not ok:
        raise ValueError(message)


def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def triple(value):
    need(isinstance(value, dict) and set(value) == {"bytes", "sha256", "git_blob"}, "Exact pin fields")
    need(type(value["bytes"]) is int and 0 <= value["bytes"] <= 64 * MIB, "Exact pin size")
    need(re.fullmatch("[0-9a-f]{64}", value["sha256"]) is not None, "SHA256")
    need(re.fullmatch("[0-9a-f]{40}", value["git_blob"]) is not None, "Git blob")
    return value


def pairs(items):
    out = {}
    for key, value in items:
        need(key not in out, "Duplicate JSON key")
        out[key] = value
    return out


def parsed(raw):
    return json.loads(raw.decode("utf-8"), object_pairs_hook=pairs,
                      parse_constant=lambda value: (_ for _ in ()).throw(ValueError("Nonfinite JSON")))


def encoded(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode()


def clean_path(path):
    path = Path(os.path.abspath(path))
    for item in (path, *path.parents):
        if item.exists() or item.is_symlink():
            need(not stat.S_ISLNK(item.lstat().st_mode), "Symlink path component")
    return path


def read_file(path, maximum, expected=None):
    path = clean_path(path)
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        before = os.fstat(fd)
        need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1, "Single-link regular input")
        need(before.st_size <= maximum, "Input size bound")
        raw = bytearray()
        while True:
            block = os.read(fd, min(65536, maximum + 1 - len(raw)))
            if not block:
                break
            raw.extend(block)
            need(len(raw) <= maximum, "Input overflow")
        after = os.fstat(fd)
        fields = ("st_dev", "st_ino", "st_size", "st_mtime_ns", "st_ctime_ns", "st_nlink", "st_mode")
        need(all(getattr(before, k) == getattr(after, k) for k in fields), "Input changed while read")
        need(len(raw) == before.st_size, "Complete input")
    finally:
        os.close(fd)
    raw = bytes(raw)
    if expected is not None:
        need(pin(raw) == triple(expected), "Whole input identity")
    return raw


def file_pin(path, maximum):
    path = clean_path(path)
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        before = os.fstat(fd)
        need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and before.st_size <= maximum,
             "Bounded regular file")
        sha = hashlib.sha256()
        git = hashlib.sha1(b"blob " + str(before.st_size).encode() + b"\0")
        count = 0
        while True:
            block = os.read(fd, 65536)
            if not block:
                break
            count += len(block)
            need(count <= maximum, "File overflow")
            sha.update(block)
            git.update(block)
        after = os.fstat(fd)
        fields = ("st_dev", "st_ino", "st_size", "st_mtime_ns", "st_ctime_ns", "st_nlink", "st_mode")
        need(count == before.st_size and all(getattr(before, k) == getattr(after, k) for k in fields),
             "File changed while hashed")
        return {"bytes": count, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}
    finally:
        os.close(fd)


def write_new(path, raw, maximum=MIB):
    need(len(raw) <= maximum, "Output size bound")
    path = clean_path(path)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    try:
        with os.fdopen(fd, "wb", closefd=False) as out:
            out.write(raw)
            out.flush()
            os.fsync(fd)
        need(os.fstat(fd).st_nlink == 1, "Exclusive output link")
    finally:
        os.close(fd)
    return pin(raw)


def clock():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def mark_interrupt(signum, frame):
    global INTERRUPTED
    INTERRUPTED = signum


def alive(group):
    try:
        os.killpg(group, 0)
        return True
    except ProcessLookupError:
        return False


def kill(group, signum):
    try:
        os.killpg(group, signum)
    except ProcessLookupError:
        pass


def limits(cpu, fsize=MIB):
    need(fsize in (MIB, 33554433), "Exact owned-fixture file-size profile")
    resource.setrlimit(resource.RLIMIT_CPU, (cpu, cpu + 1))
    resource.setrlimit(resource.RLIMIT_AS, (1024 * MIB, 1024 * MIB))
    resource.setrlimit(resource.RLIMIT_STACK, (64 * MIB, 64 * MIB))
    resource.setrlimit(resource.RLIMIT_FSIZE, (fsize, fsize))


def execute(label, argv, cwd, work, output, wall, term, reap, cpu, cap=MIB, fsize=MIB):
    """Capture two independent complete streams; overflow is always a failure."""
    work.mkdir(mode=0o700)
    home, tmp = work / "home", work / "tmp"
    home.mkdir(mode=0o700)
    tmp.mkdir(mode=0o700)
    env = {"PATH": "/usr/local/bin:/usr/bin:/bin", "HOME": str(home), "TMPDIR": str(tmp),
           "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8", "TZ": "UTC", "GIT_CONFIG_NOSYSTEM": "1"}
    streams, handles, selected = {}, {}, selectors.DefaultSelector()
    for role in ("stdout", "stderr"):
        path = output / (label + "." + role)
        fd = os.open(clean_path(path), os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        handles[role] = os.fdopen(fd, "wb")
        streams[role] = {"path": path.name, "observed_bytes": 0, "retained_bytes": 0,
                         "overflow": False, "eof": False}
    start, started = time.monotonic(), clock()
    proc, terminating, killed, timed_out, error = None, None, False, False, None
    leftover_descendants = False
    before_cpu = resource.getrusage(resource.RUSAGE_CHILDREN)
    try:
        proc = subprocess.Popen(argv, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE, close_fds=True,
                                start_new_session=True, preexec_fn=lambda: limits(cpu, fsize))
        for role in ("stdout", "stderr"):
            pipe = getattr(proc, role)
            os.set_blocking(pipe.fileno(), False)
            selected.register(pipe, selectors.EVENT_READ, role)
        while selected.get_map() or proc.poll() is None:
            now = time.monotonic()
            if now - start >= wall:
                timed_out = True
            bad = timed_out or INTERRUPTED is not None or any(v["overflow"] for v in streams.values())
            if proc.poll() is not None and alive(proc.pid):
                leftover_descendants = True
                bad = True
            if bad and terminating is None:
                terminating = now
                kill(proc.pid, signal.SIGTERM)
            if terminating is not None and now - terminating >= term and not killed:
                kill(proc.pid, signal.SIGKILL)
                killed = True
            if terminating is not None and now - terminating >= term + reap:
                break
            for key, _ in selected.select(0.05):
                role, pipe = key.data, key.fileobj
                block = os.read(pipe.fileno(), 65536)
                if not block:
                    streams[role]["eof"] = True
                    selected.unregister(pipe)
                    pipe.close()
                    continue
                row = streams[role]
                row["observed_bytes"] += len(block)
                room = max(0, cap - row["retained_bytes"])
                keep = block[:room]
                handles[role].write(keep)
                row["retained_bytes"] += len(keep)
                if len(block) > room:
                    row["overflow"] = True
        if proc.poll() is None:
            kill(proc.pid, signal.SIGKILL)
            killed = True
            try:
                proc.wait(timeout=max(0.0, (terminating if terminating is not None else start + wall) + term + reap - time.monotonic()))
            except subprocess.TimeoutExpired:
                pass
    except BaseException as exc:
        error = type(exc).__name__ + ": " + str(exc)[:160]
    finally:
        if proc is not None and proc.poll() is not None and alive(proc.pid):
            leftover_descendants = True
        if proc is not None and (proc.poll() is None or alive(proc.pid)):
            kill(proc.pid, signal.SIGKILL)
            killed = True
            try:
                proc.wait(timeout=max(0.0, (terminating if terminating is not None else start + wall) + term + reap - time.monotonic()))
            except subprocess.TimeoutExpired:
                pass
        for key in list(selected.get_map().values()):
            key.fileobj.close()
        selected.close()
        for out in handles.values():
            out.flush()
            os.fsync(out.fileno())
            out.close()
    reaped = proc is not None and proc.poll() is not None
    group_absent = proc is not None and not alive(proc.pid)
    after_cpu = resource.getrusage(resource.RUSAGE_CHILDREN)
    for role, row in streams.items():
        row["identity"] = file_pin(output / row["path"], cap)
        row["complete"] = row["eof"] and not row["overflow"]
    result = {"schema": "p196.chained-progress-source-fixtures.phase.v1", "phase": label, "argv": argv,
              "cwd": str(cwd), "started_at": started, "finished_at": clock(),
              "elapsed_seconds": time.monotonic() - start,
              "cpu_seconds": after_cpu.ru_utime + after_cpu.ru_stime - before_cpu.ru_utime - before_cpu.ru_stime,
              "returncode": proc.returncode if reaped else None, "timed_out": timed_out,
              "interruption_signal": INTERRUPTED, "termination_requested": terminating is not None,
              "SIGKILL_requested": killed, "process_reaped": reaped, "group_absent": group_absent,
              "leftover_descendants": leftover_descendants,
              "error": error, "streams": streams,
              "limits": {"wall": wall, "term": term, "reap": reap, "cpu_soft": cpu, "cpu_hard": cpu + 1,
                         "AS": 1024 * MIB, "stack": 64 * MIB, "FSIZE": fsize, "each_stream": cap}}
    result["capture_passed"] = bool(reaped and group_absent and proc.returncode == 0 and
        not timed_out and not leftover_descendants and INTERRUPTED is None and error is None and all(x["complete"] for x in streams.values()))
    return result


def git_value(label, args, repository, root, log):
    out = root / "git-capture"
    out.mkdir(mode=0o700, exist_ok=True)
    result = execute(label, ["/usr/bin/git", "-C", str(repository)] + args, repository,
                     root / ("work-" + label), out, 15, 1, 2, 10, 8192)
    raw = read_file(out / (label + ".stdout"), 8192)
    err = read_file(out / (label + ".stderr"), 8192)
    log.append({"receipt": result, "stdout_base64": base64.b64encode(raw).decode(),
                "stderr_base64": base64.b64encode(err).decode()})
    need(result["capture_passed"], "Fixed Git metadata command failed: " + label)
    return raw


def control_pin(name):
    raw = os.environ["P196_" + name + "_PIN"]
    value = triple(parsed(raw.encode()))
    need(json.dumps(value, sort_keys=True, separators=(",", ":")) == raw, "Canonical control pin")
    return value


def validate_controls(controller, manifest):
    names = ("SOURCE", "INPUT", "AUTHORITY")
    pins = {name: control_pin(name) for name in names}
    need(len({p["git_blob"] for p in pins.values()}) == 3, "Distinct current controls")
    raw = {name: read_file(controller / ("control/Root-" + name + ".json"), 65536, pins[name])
           for name in names}
    values = {name: parsed(body) for name, body in raw.items()}
    source, inputs, grant = (values[name] for name in names)
    need(source["schema"] == "p196.chained-progress-source-fixtures.Root-SOURCE.v1" and
         source["issuer"] == "Root" and source["organizer_id"] == 301 and
         source["approval"] == "APPROVE_FIXED_SOURCE_ONLY", "Genuine SOURCE fields")
    expected_manifest = pin(read_file(controller / "control/manifest.json", 131072))
    need(source["manifest"] == expected_manifest, "SOURCE manifest")
    for key in ("source_packet", "independent_review", "workflow_template"):
        triple(source[key])
    for key in ("final11_current_source","final11_current_review","final11_bound_source","final11_bound_review","discovery_data","discovery_adoption","integration_source","integration_Root_review","integration_independent_review"):
        triple(source[key])
        need(source[key] == manifest[key], "SOURCE exact accepted subject: " + key)
    need(inputs["schema"] == "p196.chained-progress-source-fixtures.Root-INPUT.v1" and
         inputs["issuer"] == "Root" and inputs["organizer_id"] == 301, "Genuine INPUT fields")
    need(inputs["source_control"] == pins["SOURCE"] and inputs["manifest"] == expected_manifest and
         inputs["subject_selection"] == manifest["subject_selection"] and inputs["subjects"] == manifest["subjects"] and
         inputs["branch"] == BRANCH and inputs["controller_parent"] == PARENT,
         "Exact fixed input and controller context")
    need(grant["schema"] == "p196.chained-progress-source-fixtures.Root-AUTHORITY.v1" and
         grant["issuer"] == "Root" and grant["organizer_id"] == 301, "Genuine authority fields")
    need(grant["repository"] == REPO and grant["branch"] == BRANCH and grant["controller_parent"] == PARENT and
         grant["source_control"] == pins["SOURCE"] and grant["input_control"] == pins["INPUT"] and
         grant["manifest"] == expected_manifest and grant["ownership"] == FENCES and
         encoded(grant["uses"]) == encoded(manifest["uses"]), "Exact authority scope")
    need(set(grant["ownership_evidence"]) == set(FENCES), "Complete ownership receipts")
    for value in grant["ownership_evidence"].values():
        triple(value)
    issued = dt.datetime.fromisoformat(grant["issued_at"].replace("Z", "+00:00"))
    expires = dt.datetime.fromisoformat(grant["expires_at"].replace("Z", "+00:00"))
    now = dt.datetime.now(dt.timezone.utc)
    need(issued.tzinfo is not None and expires.tzinfo is not None and issued <= now < expires and
         0 < (expires - issued).total_seconds() <= 7200, "Current finite authority time")
    need(os.environ.get("GITHUB_REPOSITORY") == REPO and os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH and
         os.environ.get("GITHUB_EVENT_NAME") == "push" and os.environ.get("GITHUB_RUN_ATTEMPT") == "1",
         "Exact first-attempt push context")
    event = parsed(read_file(os.environ["GITHUB_EVENT_PATH"], MIB))
    need(event["before"] == "0" * 40 and event["after"] == os.environ["GITHUB_SHA"] and
         event["created"] is True and event["deleted"] is False and event["forced"] is False,
         "First-created nonforce event")
    workflow = read_file(controller / ".github/workflows/infrastructure-probe.yml", 65536)
    text = workflow.decode()
    for name in names:
        literal = os.environ["P196_" + name + "_PIN"]
        need(text.count(literal) == 1, "Exact workflow control substitution")
        text = text.replace(literal, "__ROOT_" + name + "_PIN_JSON__")
    need(pin(text.encode()) == source["workflow_template"], "Complete rendered workflow inverse")
    return raw, pins, {"issued_at": grant["issued_at"], "expires_at": grant["expires_at"],
                      "ownership": grant["ownership"], "ownership_evidence": grant["ownership_evidence"]}


def controller_snapshot(controller, paths):
    return {path: file_pin(controller / path, 2 * MIB) for path in paths}


def subject_snapshot(root, manifest):
    result = {}
    for row in manifest["subject_files"]:
        result[row["path"]] = file_pin(root / row["path"], MIB)
        need(result[row["path"]] == row["identity"], "Subject whole identity: " + row["path"])
    return result


def require_maintenance_scope(plan, identity):
    maintenance = plan["maintenance"]
    count, ids = maintenance.get("test_count"), maintenance.get("ordered_test_ids")
    need(type(count) is int and count > 0
         and isinstance(ids, list) and len(ids) == count
         and all(isinstance(value, str) and value for value in ids)
         and len(set(ids)) == count, "Complete bound actual discovery count and unique ordered IDs required")
    observed = identity((json.dumps(ids, indent=2, sort_keys=True, allow_nan=False) + "\n").encode())
    original = identity((json.dumps(ids, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode())
    need(maintenance.get("ordered_test_ids_identity") == observed,
         "Complete ordered discovery IDs differ from their bound identity")
    binding = maintenance.get("actual_discovery")
    need(isinstance(binding, dict) and set(binding) == {
        "schema", "source_cut", "tools_tree", "complete_tools_inventory", "producer_manifest",
        "records", "ordered_ids", "original_ordered_ids", "observed_count", "tests_executed_by_probe", "historical_outcome"},
        "Complete Root-adopted actual discovery binding required")
    required = maintenance["discovery_binding_requirements"]
    need(binding["schema"] == "p196.final11.bound-actual-discovery.v1"
         and binding["tools_tree"] == plan["python_tool_universe"]["tree"]
         and binding["tools_tree"] == required["tools_tree"]
         and binding["complete_tools_inventory"] == required["complete_tools_inventory"]
         and binding["producer_manifest"] == required["producer_manifest"]
         and binding["ordered_ids"] == observed and binding["original_ordered_ids"] == original
         and type(binding["observed_count"]) is int and binding["observed_count"] == count
         and type(binding["tests_executed_by_probe"]) is int and binding["tests_executed_by_probe"] == 0,
         "Actual discovery provenance or measured scope differs")
    source = binding["source_cut"]
    need(isinstance(source, dict) and set(source) == {"commit", "tree", "tools_tree"}
         and all(isinstance(source[key], str) and re.fullmatch(r"[0-9a-f]{40}", source[key])
                 for key in source)
         and source["tools_tree"] == binding["tools_tree"],
         "Immutable actual discovery source selection required")
    records = binding["records"]
    need(isinstance(records, dict) and set(records) == set(required["complete_DATA_records"]),
         "Every original discovery DATA body and Root adoption must be pinned")
    for value in records.values():
        need(isinstance(value, dict) and set(value) == {"bytes", "sha256", "git_blob"}
             and type(value["bytes"]) is int and value["bytes"] >= 0
             and isinstance(value["sha256"], str) and re.fullmatch(r"[0-9a-f]{64}", value["sha256"])
             and isinstance(value["git_blob"], str) and re.fullmatch(r"[0-9a-f]{40}", value["git_blob"]),
             "Complete exact discovery DATA identity required")
    prior_matches = count == maintenance["historical_discovery_test_count"]
    historical = binding["historical_outcome"]
    need(isinstance(historical, dict) and type(historical.get("returncode")) is int
         and type(historical.get("unchanged_prior_predicate_passed")) is bool,
         "Exact historical discovery exit and predicate types required")
    need(historical == {
        "status": "passed" if prior_matches else "failed",
        "returncode": 0 if prior_matches else 1,
        "unchanged_prior_predicate_passed": prior_matches},
        "Historical discovery predicate and true original exit must be preserved")
    return {"count": count, "ids": ids, "identity": observed, "binding": binding}


def materialize_subjects(controller, root, manifest):
    bundle = parsed(read_file(controller / "control/subjects.json", 2 * MIB, manifest["subjects"]))
    need(bundle["schema"] == "p196.chained-progress-source-fixtures.subject-bundle.v1" and
         len(bundle["files"]) == 22 and
         [r["path"] for r in bundle["files"]] == ["consumer19/test_continuation_consumer.py","consumer19/before/package_native_evidence.py","consumer19/after/package_native_evidence.py","consumer19/after/bootstrap_native.py","consumer19/after/export_successful_outputs.py","consumer19/after/preserve_outputs.py","consumer19/after/run_native_evidence.py","full-continuation/before/binding-template.json","full-continuation/package/binding-template.json","full-continuation/package/role-interface.json","full-continuation/package/donor.json","final11/source-tests/test_final11_fresh_scope.py","final11/source-tests/test_final11_progress_admission.py","final11/core/controls/final11.py","final11/host/source/host_final11.py","final11/core/controls/final11-plan.json","final11/source-tests/references/final11-before.py","final11/source-tests/references/progress-consumer.py","final11/source-tests/progress-inputs/before/binding-template.json","final11/source-tests/progress-inputs/package/binding-template.json","final11/source-tests/progress-inputs/package/role-interface.json","final11/source-tests/progress-inputs/package/donor.json"] and
         [{k: r[k] for k in ("path", "mode", "identity")} for r in bundle["files"]] == manifest["subject_files"],
         "Complete fixed subject domain")
    for row in bundle["files"]:
        path = row["path"]
        need(re.fullmatch(r"(consumer19|full-continuation|final11)/[A-Za-z0-9_./-]+", path) is not None and
             ".." not in Path(path).parts and row["mode"] == "100644", "Safe exact subject path")
        raw = row["complete_utf8"].encode()
        need(pin(raw) == row["identity"], "Bundle body identity")
        target = root / path
        target.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
        write_new(target, raw)
        os.chmod(target, 0o400)
    actual = subject_snapshot(root, manifest)
    selection = manifest["subject_selection"]
    need(selection["schema"] == "p196.chained-progress-source-fixtures.subject-selection.v1" and
         selection["phase_groups"] == 3 and selection["child_invocations"] == 3 and
         selection["expected_fixture_methods"] == 50, "Exact three-suite fixture selection")
    for key, path in (("consumer_core", "consumer19/after/package_native_evidence.py"),
                      ("consumer_bootstrap", "consumer19/after/bootstrap_native.py"),
                      ("consumer_exporter", "consumer19/after/export_successful_outputs.py"),
                      ("final11_core", "final11/core/controls/final11.py"),
                      ("final11_host", "final11/host/source/host_final11.py"),
                      ("final11_plan", "final11/core/controls/final11-plan.json")):
        need(actual[path] == triple(selection[key]), "Exact bound subject selector: " + key)
    plan = parsed(read_file(root / "final11/core/controls/final11-plan.json", MIB))
    admitted = require_maintenance_scope(plan, pin)
    need(type(selection["actual_canonical_count"]) is int and
         selection["actual_canonical_count"] == admitted["count"] and
         selection["ordered_ids_identity"] == admitted["identity"] and
         selection["actual_discovery_binding_identity"] == pin(encoded(admitted["binding"])) and
         selection["discovery_source_cut"] == admitted["binding"]["source_cut"] and
         admitted["binding"]["records"]["Root-adoption.json"] == manifest["discovery_adoption"],
         "Only genuine actual discovery-bound subjects may reach the fixtures")
    return actual


def tree_hash(rows):
    trie = {}
    for path, mode, blob in rows:
        parts = path.split("/")
        current = trie
        for part in parts[:-1]:
            current = current.setdefault(part, {})
            need(isinstance(current, dict), "Tree path collision")
        need(parts[-1] not in current, "Duplicate tree leaf")
        current[parts[-1]] = (mode, blob)
    def build(node):
        chunks = []
        for name, value in sorted(node.items(), key=lambda pair: pair[0] + ("/" if isinstance(pair[1], dict) else "")):
            mode, blob = ("40000", build(value)) if isinstance(value, dict) else value
            chunks.append(mode.encode() + b" " + name.encode() + b"\0" + bytes.fromhex(blob))
        raw = b"".join(chunks)
        return hashlib.sha1(b"tree " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    return build(trie)


def authorize(controller, root):
    output = root / "evidence"
    root.mkdir(mode=0o700)
    output.mkdir(mode=0o700)
    result = {"schema": "p196.chained-progress-source-fixtures.authorization-result.v1", "status": "failed",
              "run_id": int(os.environ["GITHUB_RUN_ID"]), "attempt": 1, "started_at": clock(),
              "git_commands": [], "real_map_materialized": False}
    try:
        manifest_raw = read_file(controller / "control/manifest.json", 131072)
        manifest = parsed(manifest_raw)
        need(manifest["schema"] == "p196.chained-progress-source-fixtures.manifest.v1" and
             manifest["repository"] == REPO and manifest["branch"] == BRANCH and
             manifest["controller_parent"] == PARENT and manifest["ownership"] == FENCES, "Fixed manifest context")
        for key, filename in (("runner", "run.py"), ("publisher", "publish.py")):
            need(file_pin(controller / ("control/" + filename), MIB) == manifest[key], "Producer whole identity")
        need(file_pin(controller / "control/subjects.json", 2 * MIB) == manifest["subjects"], "Bundle whole identity")
        raw_controls, pins, ownership = validate_controls(controller, manifest)
        for name, raw in raw_controls.items():
            write_new(output / ("Root-" + name + ".json"), raw, 65536)
        sha = os.environ["GITHUB_SHA"]
        need(re.fullmatch("[0-9a-f]{40}", sha) is not None, "Actual controller SHA")
        head = git_value("controller-head", ["rev-parse", "--verify", "HEAD"], controller, root, result["git_commands"]).strip().decode()
        body = git_value("controller-commit", ["cat-file", "-p", "HEAD"], controller, root, result["git_commands"])
        need(head == sha and hashlib.sha1(b"commit " + str(len(body)).encode() + b"\0" + body).hexdigest() == sha,
             "Actual complete controller commit")
        header = body.split(b"\n\n", 1)[0].decode().splitlines()
        parents = [line[7:] for line in header if line.startswith("parent ")]
        trees = [line[5:] for line in header if line.startswith("tree ")]
        need(parents == [PARENT] and len(trees) == 1, "Sole selected controller parent")
        raw_tree = git_value("controller-leaves", ["ls-tree", "-r", "-z", "--full-tree", "HEAD"],
                             controller, root, result["git_commands"])
        rows = []
        for item in raw_tree.split(b"\0"):
            if not item:
                continue
            metadata, path = item.split(b"\t", 1)
            mode, kind, blob = metadata.decode().split()
            need(kind == "blob" and mode == "100644", "Typed controller regular leaf")
            rows.append((path.decode("ascii"), mode, blob))
        need(sorted(path for path, _, _ in rows) == sorted(manifest["controller_files"]) and len(rows) == 8,
             "Minimal exact control tree; no inherited workflow")
        snapshots = controller_snapshot(controller, manifest["controller_files"])
        need(all(snapshots[path]["git_blob"] == blob for path, _, blob in rows) and tree_hash(rows) == trees[0],
             "All controller leaves and raw root")
        subjects = root / "subjects"
        subjects.mkdir(mode=0o700)
        subject_pins = materialize_subjects(controller, subjects, manifest)
        need(INTERRUPTED is None, "Authorization interrupted or timed out")
        result.update(status="passed", controller={"commit": sha, "tree": trees[0], "parents": parents},
                      manifest=pin(manifest_raw), controls=pins, ownership=ownership,
                      controller_files=snapshots, subject_files=subject_pins, Python=sys.version)
    except BaseException as exc:
        result["error"] = type(exc).__name__ + ": " + str(exc)[:240]
    result["finished_at"] = clock()
    write_new(output / "authorization.json", encoded(result))
    print(json.dumps({"phase": "authorization", "status": result["status"],
                      "receipt": file_pin(output / "authorization.json", MIB)}, sort_keys=True))
    return 0 if result["status"] == "passed" else 1




def fixture_check(row, phase, output):
    err = read_file(output / (phase["name"] + ".stderr"), MIB).decode("utf-8")
    matched = re.findall(r"^(test_[A-Za-z0-9_]+) \(([^)\r\n]+)\) \.\.\. ([^\r\n]+)$", err, re.M)
    expected = phase["methods"]
    need([m[0] for m in matched] == expected and all(m[2] == "ok" for m in matched),
         "Every exact named fixture must pass")
    need(all(m[1] == "__main__." + phase["class"] + "." + m[0] for m in matched), "Fixture class identities")
    need(re.search(r"\nRan " + str(len(expected)) + r" tests in [0-9.]+s\n\nOK\n\Z", err) is not None,
         "Complete exact unittest footer")
    stdout = read_file(output / (phase["name"] + ".stdout"), MIB)
    if phase["name"] == "final11-fresh":
        need(stdout == b"", "Exact fresh-scope fixture stdout must be empty")
    else:
        need(phase["name"] in ("consumer-progress", "final11-progress"), "Exact JSON fixture phase")
        receipt_schema, receipt_count = {
            "consumer-progress": ("p196.native-continuation-consumer.synthetic-tests.v1", 19),
            "final11-progress": ("p196.final11-progress-admission.synthetic-tests.v1", 17)
        }[phase["name"]]
        value = parsed(stdout)
        need(set(value) == {"schema", "synthetic_only", "expected_count", "actual_count", "selected_tests",
             "failures", "errors", "skips", "expected_failures", "unexpected_successes",
             "network_calls", "native_invocations", "production_approval", "native_acceptance", "status"},
             "Complete original progress fixture receipt fields")
        need(stdout == (json.dumps(value, sort_keys=True) + "\n").encode(), "Exact complete progress receipt encoding")
        need(value["schema"] == receipt_schema and
             value["synthetic_only"] is True and type(value["expected_count"]) is int and
             type(value["actual_count"]) is int and value["expected_count"] == value["actual_count"] == receipt_count and
             value["selected_tests"] == ["__main__." + phase["class"] + "." + name for name in expected] and
             all(value[key] == [] for key in ("failures", "errors", "skips", "expected_failures", "unexpected_successes")) and
             type(value["network_calls"]) is int and value["network_calls"] == 0 and
             type(value["native_invocations"]) is int and value["native_invocations"] == 0 and
             value["production_approval"] is False and value["native_acceptance"] is False and
             value["status"] == "passed", "Exact successful synthetic progress fixture receipt")
        row["original_fixture_receipt"] = value
        row["original_fixture_receipt_identity"] = pin(stdout)
    row["exact_named_fixture_count"] = len(expected)
    row["exact_named_fixtures"] = expected
    row["fixture_source"] = phase["source_identity"]
    row["qualified_fixture_ids"] = [phase["source"] + "::" + phase["class"] + "." + name
                                   for name in expected]

def phase_run(phase, root, manifest, retain_receipt=True):
    output, subjects = root / "evidence", root / "subjects"
    row, source_before = None, None
    try:
        source_before = subject_snapshot(subjects, manifest)
        need(phase["wall"] == phase["cpu"] == 45 and phase["term"] == 2 and phase["reap"] == 3,
             "Unchanged R1 fixture time profile")
        need(phase["FSIZE"] == MIB, "Unchanged R1 file-size limit for all three suites")
        argv = [sys.executable] + phase["argv"]
        row = execute(phase["name"], argv, subjects / phase["cwd"], root / ("work-" + phase["name"]),
                      output, phase["wall"], phase["term"], phase["reap"], phase["cpu"],
                      fsize=phase["FSIZE"])
        row["status"] = "failed"
        need(row["capture_passed"], "Phase exit, complete streams and cleanup")
        fixture_check(row, phase, output)
        row["status"] = "passed"
    except BaseException as exc:
        if row is None:
            row = {"schema": "p196.chained-progress-source-fixtures.phase.v1", "phase": phase["name"],
                   "status": "failed", "returncode": None, "capture_passed": False}
        row["semantic_error"] = type(exc).__name__ + ": " + str(exc)[:240]
    row["source_before"] = source_before
    try:
        row["source_after"] = subject_snapshot(subjects, manifest)
    except BaseException as exc:
        row["status"] = "failed"
        row["source_after_error"] = type(exc).__name__ + ": " + str(exc)[:240]
    for role in ("stdout", "stderr"):
        path = output / (phase["name"] + "." + role)
        if not path.exists() and not path.is_symlink():
            write_new(path, b"")
    if retain_receipt:
        write_new(output / (phase["name"] + ".receipt.json"), encoded(row))
    return row

def skipped(phase, root, reason, retain_receipt=True):
    row = {"schema": "p196.chained-progress-source-fixtures.phase.v1", "phase": phase["name"],
           "status": "skipped", "returncode": None, "capture_passed": False, "reason": reason}
    for role in ("stdout", "stderr"):
        write_new(root / "evidence" / (phase["name"] + "." + role), b"")
    if retain_receipt:
        write_new(root / "evidence" / (phase["name"] + ".receipt.json"), encoded(row))
    return row


def run_all(controller, root):
    output = root / "evidence"
    manifest = parsed(read_file(controller / "control/manifest.json", 131072))
    summary = {"schema": "p196.chained-progress-source-fixtures.run-summary.v1", "status": "failed",
               "run_id": int(os.environ["GITHUB_RUN_ID"]), "attempt": 1,
               "started_at": clock(), "phases": {}, "native_invocations": 0,
               "worker_invocations": 0, "map_edits": 0, "real_map_materialized": False,
               "repository_ref_writes": 0}
    preflight = {"schema": "p196.chained-progress-source-fixtures.preflight.v1", "status": "failed",
                 "real_map_materialized": False}
    source_after = {"schema": "p196.chained-progress-source-fixtures.source-after.v1", "status": "failed"}
    admitted = False
    try:
        auth = parsed(read_file(output / "authorization.json", MIB))
        need(auth["status"] == "passed" and auth["run_id"] == summary["run_id"] and
             auth["controller"]["commit"] == os.environ["GITHUB_SHA"], "Exact passed authorization")
        controls, pins, ownership = validate_controls(controller, manifest)
        need(pins == auth["controls"] and pin(encoded(manifest)) == auth["manifest"],
             "Unchanged exact controls and canonical manifest")
        need(controller_snapshot(controller, manifest["controller_files"]) == auth["controller_files"],
             "All controller files unchanged before children")
        preflight["subjects"] = subject_snapshot(root / "subjects", manifest)
        need([p["name"] for p in manifest["phases"]] ==
             ["consumer-progress", "final11-fresh", "final11-progress"] and
             all("suites" not in phase for phase in manifest["phases"]),
             "Exact three individual fixture suites")
        admitted = True
        preflight["status"] = "passed"
    except BaseException as exc:
        preflight["admission_error"] = type(exc).__name__ + ": " + str(exc)[:240]
    preflight["finished_at"] = clock()
    summary["preflight"] = preflight
    for phase in manifest["phases"]:
        reason = None
        if not admitted:
            reason = "Current controls or complete immutable subjects were not admitted"
        elif INTERRUPTED is not None:
            reason = "Producer interruption; no further child authorized"
        summary["phases"][phase["name"]] = (skipped(phase, root, reason) if reason is not None
                                          else phase_run(phase, root, manifest))
    try:
        need(admitted, "No admitted source to close")
        source_after["subjects"] = subject_snapshot(root / "subjects", manifest)
        source_after["controller"] = controller_snapshot(controller, manifest["controller_files"])
        need(source_after["controller"] == auth["controller_files"], "Controller source changed")
        validate_controls(controller, manifest)
        source_after["status"] = "passed"
    except BaseException as exc:
        source_after["error"] = type(exc).__name__ + ": " + str(exc)[:240]
    source_after["finished_at"] = clock()
    write_new(output / "source-after.json", encoded(source_after))
    summary["source_after"] = file_pin(output / "source-after.json", MIB)
    summary["interruption_signal"] = INTERRUPTED
    summary["actual_fixture_methods"] = sum(x.get("exact_named_fixture_count", 0)
                                             for x in summary["phases"].values())
    summary["qualified_fixture_ids"] = [name for phase in summary["phases"].values()
                                         for name in phase.get("qualified_fixture_ids", [])]
    summary["status"] = "passed" if (admitted and preflight["status"] == "passed" and
        source_after["status"] == "passed" and INTERRUPTED is None and
        len(summary["phases"]) == 3 and summary["actual_fixture_methods"] == 50 and
        len(set(summary["qualified_fixture_ids"])) == 50 and
        all(x["status"] == "passed" for x in summary["phases"].values())) else "failed"
    summary["finished_at"] = clock()
    summary["qualification"] = "Owned current chained-progress source fixtures only:19 consumer+14 fresh+17 progress against exact selected subjects. No owner probe, map/accounting/canonical-test/native execution or final repository acceptance."
    write_new(output / "run-summary.json", encoded(summary))
    print(json.dumps({"status": summary["status"], "receipt": file_pin(output / "run-summary.json", MIB),
                      "phases": {k: v["status"] for k, v in summary["phases"].items()}}, sort_keys=True))
    return 0 if summary["status"] == "passed" else 1

def main():
    sys.dont_write_bytecode = True
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("action", choices=("authorize", "execute"))
    cli.add_argument("--controller", required=True)
    cli.add_argument("--run-root", required=True)
    args = cli.parse_args()
    need(re.fullmatch("[1-9][0-9]{0,19}", os.environ.get("GITHUB_RUN_ID", "")) is not None and
         os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "One exact workflow attempt")
    workspace = clean_path(os.environ["GITHUB_WORKSPACE"])
    temporary = clean_path(os.environ["RUNNER_TEMP"])
    controller, root = (clean_path(value) for value in (args.controller, args.run_root))
    need(controller == workspace / "controller" and
         root == temporary / ("p196-chained-progress-source-fixtures-" + os.environ["GITHUB_RUN_ID"] + "-1"),
         "Exact isolated directories")
    for signum in (signal.SIGTERM, signal.SIGINT, signal.SIGALRM):
        signal.signal(signum, mark_interrupt)
    signal.setitimer(signal.ITIMER_REAL, 90 if args.action == "authorize" else 480)
    try:
        return authorize(controller, root) if args.action == "authorize" else run_all(controller, root)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except Exception as error:
        print(json.dumps({"status": "failed", "stage": "producer-infrastructure",
                          "error_type": type(error).__name__}, sort_keys=True), file=sys.stderr)
        raise SystemExit(1)

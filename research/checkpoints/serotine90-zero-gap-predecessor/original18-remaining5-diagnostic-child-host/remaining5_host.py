#!/usr/bin/env python3
"""Inactive remaining-five host. One new diagnostic carrier; no old provider routes."""
from pathlib import Path, PurePosixPath
import ast
import copy
import hashlib
import importlib.util
import io
import json
import os
import re
import stat
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve(strict=True).parent
SPEC_GIT = "06b5c2c591b164bb0bd3c816308f04f0007eb4e3"
REPOSITORY = "taco-jpg/p196-algorithm"

def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "computed_git_blob": hashlib.sha1(
                ("blob " + str(len(raw)) + "\0").encode("ascii") + raw).hexdigest()}


def fingerprint(st):
    return (st.st_dev, st.st_ino, st.st_mode, st.st_size,
            st.st_mtime_ns, st.st_ctime_ns, st.st_nlink)


def safe_relative(name):
    require(isinstance(name, str) and name and len(name) <= 4096
            and "\\" not in name and "\0" not in name, "Invalid relative path")
    p = PurePosixPath(name)
    require(not p.is_absolute() and str(p) == name
            and all(x not in ("", ".", "..") for x in p.parts), "Unsafe relative path")
    return Path(*p.parts)


def root_directory(value):
    require(isinstance(value, str) and Path(value).is_absolute(), "Root is not absolute")
    path = Path(value)
    for part in reversed([path, *path.parents]):
        st = part.lstat()
        require(stat.S_ISDIR(st.st_mode) and not part.is_symlink(), "Redirected root")
    return path.resolve(strict=True)


def safe_parents(path, root, create=False):
    require(path.is_relative_to(root), "Path escapes the owned root")
    cursor = root
    for part in path.relative_to(root).parts[:-1]:
        cursor = cursor / part
        if create and not cursor.exists() and not cursor.is_symlink():
            cursor.mkdir(mode=0o700)
        st = cursor.lstat()
        require(stat.S_ISDIR(st.st_mode) and not cursor.is_symlink(), "Redirected parent")
    return path


def file_record(path, maximum, keep=False, tick=None):
    root_directory(str(path.parent))
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode) and not path.is_symlink()
            and 0 <= before.st_size <= maximum, "Missing or oversized regular file")
    h = hashlib.sha256()
    g = hashlib.sha1(("blob " + str(before.st_size) + "\0").encode("ascii"))
    chunks = [] if keep else None
    total = 0
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW), "rb") as stream:
        require(fingerprint(os.fstat(stream.fileno())) == fingerprint(before), "File changed on open")
        while True:
            if tick:
                tick()
            chunk = stream.read(1024 * 1024)
            if not chunk:
                break
            total += len(chunk)
            require(total <= maximum, "File grew beyond its bound")
            h.update(chunk)
            g.update(chunk)
            if keep:
                chunks.append(chunk)
        end_fd = os.fstat(stream.fileno())
    after = path.lstat()
    require(total == before.st_size and fingerprint(before) == fingerprint(end_fd)
            == fingerprint(after), "File changed while reading")
    rec = {"bytes": total, "sha256": h.hexdigest(), "computed_git_blob": g.hexdigest()}
    return (rec, b"".join(chunks)) if keep else rec


def new_bytes(path, raw, root, readonly=False):
    safe_parents(path, root, create=True)
    require(not path.exists() and not path.is_symlink(), "Existing output is forbidden")
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    with os.fdopen(fd, "wb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    if readonly:
        path.chmod(0o444)
    return identity(raw)


def json_bytes(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode("utf-8")


def new_json(path, value, root):
    return new_bytes(path, json_bytes(value), root)


def read_json(path, maximum):
    rec, raw = file_record(path, maximum, True)
    return json.loads(raw.decode("utf-8", errors="strict")), raw, rec


def expected_record(actual, expected, label):
    require(actual["bytes"] == expected["bytes"] and actual["sha256"] == expected["sha256"]
            and actual["computed_git_blob"] == expected["computed_git_blob"], "Wrong exact bytes: " + label)


def failure_record(error):
    # Do not expose authorization headers or signed object-storage redirect URLs.
    if isinstance(error, urllib.error.HTTPError):
        code = error.code
        error.close()
        return {"type": "HTTPError", "status_code": code, "message": "Bounded HTTP request failed"}
    if isinstance(error, urllib.error.URLError):
        return {"type": "URLError", "message": "Bounded network transfer failed"}
    return {"type": type(error).__name__, "message": str(error)[:4096]}


def git(root, args, maximum=8 * 1024 * 1024):
    result = subprocess.run(["git", *args], cwd=root, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, timeout=30, check=False,
                            env={**os.environ, "GIT_OPTIONAL_LOCKS": "0"})
    require(result.returncode == 0 and len(result.stdout) <= maximum
            and len(result.stderr) <= maximum, "Read-only Git source check failed")
    return result.stdout


def current_environment(spec):
    w = spec["workflow"]
    env = os.environ
    require(env.get("GITHUB_REPOSITORY") == spec["repository"]
            and env.get("GITHUB_EVENT_NAME") == "push"
            and env.get("GITHUB_REF") == "refs/heads/" + spec["branch"]
            and env.get("GITHUB_RUN_ATTEMPT") == "1", "Wrong isolated attempt")
    require(env.get("GITHUB_WORKFLOW") == w["name"] and env.get("GITHUB_JOB") == w["job_key"],
            "Wrong current workflow or job")
    require(env.get("GITHUB_WORKFLOW_REF") ==
            spec["repository"] + "/" + w["active_path"] + "@refs/heads/" + spec["branch"],
            "Wrong current workflow source path")
    source = env.get("GITHUB_SHA", "")
    require(re.fullmatch("[0-9a-f]{40}", source) is not None
            and env.get("GITHUB_WORKFLOW_SHA") == source, "Unbound workflow commit")
    run = env.get("GITHUB_RUN_ID", "")
    require(re.fullmatch("[1-9][0-9]*", run) is not None, "Missing actual run ID")
    return {"repository": spec["repository"], "source_commit": source,
            "run_id": int(run), "attempt": 1, "workflow_name": w["name"],
            "job_key": w["job_key"], "job_name": w["job_name"],
            "workflow_path": w["active_path"], "branch": spec["branch"]}



def load_spec():
    spec, raw, rec = read_json(HERE / "host-spec.json", 1024 * 1024)
    require(rec["computed_git_blob"] == SPEC_GIT
            and spec["schema"] == "p196-original18-remaining5-diagnostic-child-host-spec-v1"
            and spec["repository"] == REPOSITORY, "Wrong exact continuation host specification")
    return spec, raw


def pin_shape(rec):
    require(type(rec) is dict and type(rec.get("bytes")) is int and rec["bytes"] >= 0
            and type(rec.get("sha256")) is str and re.fullmatch("[0-9a-f]{64}", rec["sha256"])
            and type(rec.get("computed_git_blob", rec.get("git_blob"))) is str
            and re.fullmatch("[0-9a-f]{40}", rec.get("computed_git_blob", rec.get("git_blob"))),
            "Unbound exact byte identity")


def projected(rec):
    return {"bytes": rec["bytes"], "sha256": rec["sha256"],
            "computed_git_blob": rec.get("computed_git_blob", rec.get("git_blob"))}


def exact_module(path, rec, name):
    actual, raw = file_record(path, 1024 * 1024, True)
    expected_record(actual, projected(rec), name)
    ast.parse(raw.decode("utf-8", errors="strict"), filename=str(path))
    info = importlib.util.spec_from_file_location(name, path)
    require(info is not None and info.loader is not None, "Cannot import exact local source")
    module = importlib.util.module_from_spec(info)
    info.loader.exec_module(module)
    return module


def require_bound(spec):
    require(spec["state"] == "ROOT_BOUND_FOR_DIAGNOSTIC_CHILD_REMAINING5",
            "Inactive: actual diagnostic carrier and genuine stage12 source selection remain unbound")
    p = spec["parent"]
    for key in ("source_commit", "base_commit", "root_diagnostic_review"):
        require(type(p[key]) is str and re.fullmatch("[0-9a-f]{40}", p[key]),
                "Unbound diagnostic parent " + key)
    for key in ("run_id", "job_id", "payload_files", "regular_files"):
        require(type(p[key]) is int and p[key] > 0, "Unbound diagnostic parent " + key)
    art = p["artifact"]
    require(type(art["id"]) is int and art["id"] > 0
            and art["id"] not in spec["forbidden_new_artifact_ids"]
            and type(art["bytes"]) is int and 0 < art["bytes"] <= spec["limits"]["parent_max_archive_bytes"]
            and type(art["sha256"]) is str and re.fullmatch("[0-9a-f]{64}", art["sha256"]),
            "Only the actually bound new diagnostic artifact may be requested")
    require(p["attempt"] == 1 and p["regular_files"] == p["payload_files"] + 1,
            "Wrong diagnostic attempt or inventory count")
    pin_shape(p["binding"])
    for key, member in (("transport_result", "receipts/transport-result.json"),
                        ("raw_export_index", "raw-export-index.json")):
        leaf = p[key]
        require(set(leaf) == {"member", "identity_resolution", "record"}
                and leaf["member"] == member, "Wrong fixed diagnostic receipt route")
        require(leaf["identity_resolution"] in ("OBSERVED_EXACT_PIN", "PINNED_PARENT_BINDING"),
                "Unknown diagnostic leaf identity mode")
        if leaf["identity_resolution"] == "OBSERVED_EXACT_PIN":
            pin_shape(leaf["record"])
        else:
            require(leaf["record"] is None, "Do not invent an unobserved leaf identity")
    choice, selected = spec["source_decision"], spec["effective_scope"]
    require(type(choice) is dict and type(selected) is dict,
            "The genuine stage12 source decision has not been supplied")
    require(choice["full_public_statements_and_audits_unchanged"] is True
            and choice["module"] == spec["original302"]["failed_stage"]["module"],
            "Source decision changes the fixed interface or module")
    for key in ("diagnostic_review", "source_review", "inverse_git_blob"):
        require(type(choice[key]) is str and re.fullmatch("[0-9a-f]{40}", choice[key]),
                "Unbound diagnostic/source review")
    require(choice["diagnostic_review"] == p["root_diagnostic_review"],
            "Source decision is not tied to this genuine diagnostic")
    pin_shape(choice["selected_source"])
    pin_shape(selected)
    for relative in (choice["path"], selected["path"]):
        require(safe_relative(relative).is_relative_to(safe_relative(spec["workflow"]["packet_directory"])),
                "Selected source/scope is outside its reviewed packet")
    require(spec["counts"] == {
        "fresh_modules": 5, "fresh_endpoints": 6, "fresh_arguments": 86, "native_stages": 15,
        "first_stage": 12, "last_stage": 26, "retained_accepted_dependencies": 15,
        "retained_infrastructure": 4, "retained_row_identification": 1, "retained_objects": 20,
        "final_objects": 25, "current_retained_prefix_compiles": 0,
        "current_retained_prefix_replays": 0, "current_retained_prefix_audit_runs": 0,
        "new_parent_endpoint_requests": 1, "old302_requests": 0, "oldR95_requests": 0,
        "old295_requests": 0, "old291_requests": 0, "ledger_entries_added": 0},
        "Wrong fixed remaining-five scope")


def source_preflight(spec, raw):
    require_bound(spec)
    workspace = root_directory(os.environ["GITHUB_WORKSPACE"])
    tmp = root_directory(os.environ["RUNNER_TEMP"])
    w = spec["workflow"]
    require(HERE == workspace / safe_relative(w["packet_directory"]), "Wrong host source directory")
    env = current_environment(spec)
    activation, _, arec = read_json(workspace / w["activation_path"], 65536)
    fields = {"schema", "state", "repository", "branch", "workflow_name", "job_key", "job_name",
              "workflow_path", "workflow_git_blob", "spec_git_blob", "controller_git_blob",
              "parent_artifact_id", "base_commit", "root_host_review", "fresh_carrier_clearance"}
    require(set(activation) == fields
            and activation["schema"] == "p196-original18-remaining5-activation-v1"
            and activation["state"] == "ROOT_BOUND_FOR_ONE_DIAGNOSTIC_CHILD_AND_REMAINING5",
            "Inactive or malformed host activation")
    for key in ("base_commit", "root_host_review", "fresh_carrier_clearance"):
        require(type(activation[key]) is str and re.fullmatch("[0-9a-f]{40}", activation[key]),
                "Missing actual clean base, host review, or exclusive carrier clearance")
    expected = {"repository": REPOSITORY, "branch": spec["branch"], "workflow_name": w["name"],
                "job_key": w["job_key"], "job_name": w["job_name"], "workflow_path": w["active_path"],
                "spec_git_blob": SPEC_GIT, "parent_artifact_id": spec["parent"]["artifact"]["id"]}
    require(all(activation[k] == v for k, v in expected.items()), "Activation scope differs")
    self_rec, self_raw = file_record(HERE / "remaining5_host.py", 256 * 1024, True)
    require(activation["controller_git_blob"] == self_rec["computed_git_blob"], "Wrong host pin")
    ast.parse(self_raw.decode("utf-8"), filename="remaining5_host.py")
    irec, inactive = file_record(workspace / w["inactive_path"], 256 * 1024, True)
    crec, active = file_record(workspace / w["active_path"], 256 * 1024, True)
    require(inactive == active and irec == crec
            and activation["workflow_git_blob"] == crec["computed_git_blob"], "Wrong active workflow")
    require(git(workspace, ["rev-list", "--parents", "-n", "1", "HEAD"]).decode().strip().split()
            == [env["source_commit"], activation["base_commit"]], "Wrong sole clean parent")
    delta = git(workspace, ["diff", "--name-status", "-z", activation["base_commit"],
                            env["source_commit"]]).decode("utf-8").split("\0")
    require(delta[-1] == "" and len(delta) == 5, "Activation must change exactly two paths")
    changed = {delta[j+1]: delta[j] for j in (0, 2)}
    require(changed == {w["active_path"]: "A", w["activation_path"]: "M"}, "Wrong activation paths")
    require(git(workspace, ["status", "--porcelain=v1", "--untracked-files=all"]) == b"",
            "Dirty checkout before any request")
    template = dict(activation)
    template.update(state="INACTIVE_SOURCE_ONLY", base_commit=None,
                    root_host_review=None, fresh_carrier_clearance=None)
    require(json.loads(git(workspace, ["show", activation["base_commit"] + ":" +
                                      w["activation_path"]]).decode()) == template,
            "Clean base lacks the exact inactive binding")
    records = {w["controller_path"]: self_rec, w["spec_path"]: identity(raw), w["inactive_path"]: irec}
    for rec in [*spec["frozen"].values(), spec["effective_scope"],
                {"path": spec["source_decision"]["path"], **spec["source_decision"]["selected_source"]}]:
        path = workspace / safe_relative(rec["path"])
        actual, body = file_record(path, 1024 * 1024, True)
        expected_record(actual, projected(rec), rec["path"])
        if path.suffix == ".py":
            ast.parse(body.decode("utf-8"), filename=str(path))
        records[rec["path"]] = actual
    for path, rec in records.items():
        before = git(workspace, ["show", activation["base_commit"] + ":" + path])
        require(identity(before) == rec, "Reviewed source changed after the clean base")
    env.update(base_commit=activation["base_commit"],
               root_host_review=activation["root_host_review"],
               fresh_carrier_clearance=activation["fresh_carrier_clearance"])
    receipt = {"schema": "p196-original18-remaining5-source-gate-v1",
               "status": "EXACT_SOURCE_GATE_PASSED", **env, "activation_record": arec,
               "source_records": records, "changed_paths": changed,
               "new_parent_requests_before_gate": 0, "old_original_requests": 0}
    return workspace, tmp, receipt


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, new_url):
        return None


class TimedSeekReader:
    """Read-only nested ZIP view; every explicit seek/read observes the host deadline."""
    def __init__(self, stream, size, tick):
        self.stream, self.size, self.tick = stream, size, tick
        require(stream.seekable(), "Nested ZIP stream does not support bounded local seek")
    def read(self, size=-1):
        self.tick()
        require(size >= -1, "Invalid nested read size")
        result = self.stream.read(size)
        self.tick()
        require(0 <= self.stream.tell() <= self.size, "Nested archive position escaped its size")
        return result
    def seek(self, offset, whence=0):
        self.tick()
        require(whence in (0, 1, 2), "Invalid nested seek")
        target = offset if whence == 0 else self.stream.tell() + offset if whence == 1 else self.size + offset
        require(0 <= target <= self.size, "Nested seek escapes archive")
        result = self.stream.seek(offset, whence)
        self.tick()
        require(result == target, "Nested stream seek did not reach its exact position")
        return result
    def tell(self):
        return self.stream.tell()
    def seekable(self):
        return True
    def readable(self):
        return True


class RemainingFiveHost:
    def __init__(self, spec, raw, workspace, tmp, source):
        self.spec, self.raw, self.workspace, self.tmp, self.source = spec, raw, workspace, tmp, source
        self.started = time.monotonic()
        self.out = tmp / spec["paths"]["output_directory"]
        require(not self.out.exists() and not self.out.is_symlink(), "Owned output already exists")
        self.out.mkdir(mode=0o700)
        for name in ("original", "metadata", "receipts", "source", "runtime-cache",
                     spec["paths"]["original302_directory"], spec["paths"]["diagnostic_directory"]):
            (self.out / name).mkdir(mode=0o700)
        self.counts = {"current_job_metadata_requests": 0, "parent_archive_endpoint_requests": 0,
                       "parent_storage_transfers": 0}
        self.event_number = 0
        self.archive_record = None
        self.job_id = None
        self.status = "STARTED_NO_NEW_ACCEPTANCE"
        self.native_started = False
        self.native_failure = None
        self.parent_files = {}
        self.resolved_parent_receipt_records = {}
        self.original_archive_records = {}
        self.parent_binding = None
        self.runtime = tmp / spec["paths"]["runtime_directory"]
        self.inputs = tmp / spec["paths"]["inputs_directory"]
        self.original_root = self.out / spec["paths"]["original302_directory"]
        self.original_runtime_zip = self.out / spec["paths"]["runtime_zip"]
        self.selected_source_raw = None
        new_json(self.out / "receipts/source-preflight.json", source, self.out)
        for relative, pin in source["source_records"].items():
            actual, body = file_record(workspace / safe_relative(relative), pin["bytes"], True)
            expected_record(actual, pin, relative)
            new_bytes(self.out / "source" / relative.replace("/", "__"), body, self.out, readonly=True)
        self.load_modules_and_scope()
        self.event("BOUND_SOURCE_AND_ZERO_PARENT_REQUESTS")

    def remaining(self):
        left = self.spec["limits"]["prepare_wall_seconds"] - (time.monotonic() - self.started)
        require(left > 0, "Remaining-five host preparation deadline exhausted")
        return left

    def event(self, state, **extra):
        self.event_number += 1
        return new_json(self.out / ("receipts/request-event-" + str(self.event_number).zfill(3) + ".json"),
                        {**self.source, "schema": "p196-original18-remaining5-request-event-v1",
                         "event": self.event_number, "state": state, **self.counts,
                         "old302_R95_295_291_endpoint_requests": 0, **extra}, self.out)

    def auth_headers(self, token):
        return {"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
                "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "p196-original18-remaining5"}

    def load_modules_and_scope(self):
        files = self.spec["frozen"]
        def imported(key):
            rec = files[key]
            return exact_module(self.workspace / safe_relative(rec["path"]), rec, "remaining5_" + key)
        self.g = imported("standalone")
        self.c = imported("continuation")
        self.exporter = imported("exporter")
        self.runtime_helper = imported("runtime_helper")
        old, old_raw = self.g.load_scope()
        expected_record(identity(old_raw), projected(files["scope"]), "frozen scope")
        pin = self.spec["effective_scope"]
        selected, selected_raw, actual = read_json(self.workspace / safe_relative(pin["path"]), 1024 * 1024)
        expected_record(actual, projected(pin), "selected effective scope")
        decision = self.spec["source_decision"]
        expected = copy.deepcopy(old)
        target = expected["targets"][1]
        require(target["module"] == decision["module"], "Wrong first failed source")
        new_pin = decision["selected_source"]
        for key in ("bytes", "sha256", "git_blob"):
            target[key] = new_pin[key]
        nodes = [n for n in expected["source_nodes"] if n["module"] == target["module"]]
        require(len(nodes) == 1, "Nonunique selected source node")
        for key in ("bytes", "sha256", "git_blob"):
            nodes[0][key] = new_pin[key]
        require(selected == expected, "Effective scope is not the exact two-record source overlay")
        rec, self.selected_source_raw = file_record(
            self.workspace / safe_relative(decision["path"]), new_pin["bytes"], True)
        expected_record(rec, projected(new_pin), "reviewed source selection")
        text = self.selected_source_raw.decode("utf-8", errors="strict")
        imports = re.findall(r"(?m)^import ([A-Za-z0-9_.]+)\s*$", text)
        require(imports == target["imports"], "The selected proof imports changed")
        require(all(text.count(row["full_header"]) == 1 for row in target["full_statements"]),
                "Selected proof lost or duplicated a complete public statement")
        cp = files["continuation_spec"]
        continuation, continuation_raw, rec = read_json(
            self.workspace / safe_relative(cp["path"]), 1024 * 1024)
        expected_record(rec, projected(cp), "historical continuation specification")
        require(continuation["original302"] == self.spec["original302"]
                and selected["limits"] == self.spec["native_limits"],
                "Historical302 identity or finite native limits changed")
        continuation["state"] = "ROOT_BOUND_FOR_VALIDATED302_CONTINUATION"
        continuation["continuation"]["remaining_modules"][0]["source"] = copy.deepcopy(new_pin)
        continuation["unresolved"]["root_original302_validation_record"] = self.spec["parent"]["root_diagnostic_review"]
        continuation["unresolved"]["stage12_diagnostic_review"] = decision["diagnostic_review"]
        continuation["unresolved"]["reviewed_source_decision"] = copy.deepcopy(decision)
        self.scope, self.scope_raw, self.continuation_spec = selected, selected_raw, continuation
        new_bytes(self.out / "receipts/historical-scope.original.json", old_raw, self.out, readonly=True)
        new_bytes(self.out / "receipts/selected-scope.original.json", selected_raw, self.out, readonly=True)
        new_bytes(self.out / "receipts/historical-continuation-spec.original.json",
                  continuation_raw, self.out, readonly=True)
        new_json(self.out / "receipts/effective-continuation-spec.json", continuation, self.out)
    def current_job(self, token):
        c = self.spec["current_job_metadata"]
        url = c["endpoint_template"].format(run_id=self.source["run_id"])
        require(self.counts["current_job_metadata_requests"] == 0, "Current metadata already requested")
        self.counts["current_job_metadata_requests"] = 1
        self.event("CURRENT_JOB_REQUEST_STARTED")
        partial = self.out / "metadata/current-jobs.original.partial.json"
        fd = os.open(partial, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        response = None
        begin = time.monotonic()
        try:
            response = urllib.request.build_opener(NoRedirect()).open(
                urllib.request.Request(url, headers=self.auth_headers(token)),
                timeout=min(c["timeout_seconds"], self.remaining()))
            require(response.status == 200 and response.geturl() == url, "Wrong current jobs response")
            total = 0
            with os.fdopen(fd, "wb", closefd=False) as out:
                while True:
                    self.remaining()
                    require(time.monotonic() - begin < c["timeout_seconds"], "Current jobs deadline")
                    block = response.read(65536)
                    if not block:
                        break
                    total += len(block)
                    require(total <= c["maximum_bytes"], "Oversized current jobs response")
                    out.write(block)
                out.flush()
                os.fsync(out.fileno())
        finally:
            if response is not None:
                response.close()
            os.close(fd)
        final = self.out / c["raw_receipt_member"]
        partial.chmod(0o444)
        partial.rename(final)
        data, _, rec = read_json(final, c["maximum_bytes"])
        require(type(data) is dict and type(data.get("total_count")) is int
                and data["total_count"] == 1 and type(data.get("jobs")) is list
                and len(data["jobs"]) == 1, "Wrong current job count")
        job = data["jobs"][0]
        require(type(job.get("id")) is int and job["id"] > 0
                and type(job.get("run_id")) is int and job["run_id"] == self.source["run_id"],
                "Wrong numeric current run/job")
        fields = {"head_sha": self.source["source_commit"], "name": self.spec["workflow"]["job_name"],
                  "workflow_name": self.spec["workflow"]["name"], "head_branch": self.spec["branch"],
                  "status": "in_progress"}
        require(all(job.get(k) == v for k, v in fields.items())
                and job.get("url") == "https://api.github.com/repos/" + REPOSITORY +
                    "/actions/jobs/" + str(job["id"]), "Wrong current job/source/workflow")
        self.job_id = job["id"]
        new_json(self.out / "receipts/current-job-binding.json",
                 {**self.source, "schema": "p196-original18-remaining5-current-job-binding-v1",
                  "job_id": self.job_id, "raw_metadata_record": rec}, self.out)
        self.event("CURRENT_JOB_AUTHENTICATED")

    def response_parent(self, token):
        require(self.job_id is not None, "Current job must be bound before original acquisition")
        require(self.counts["parent_archive_endpoint_requests"] == 0, "Diagnostic parent already requested")
        url = "https://api.github.com/repos/" + REPOSITORY + "/actions/artifacts/" + \
              str(self.spec["parent"]["artifact"]["id"]) + "/zip"
        self.counts["parent_archive_endpoint_requests"] = 1
        self.event("DIAGNOSTIC_PARENT_DIRECT_REQUEST_STARTED")
        location = None
        try:
            response = urllib.request.build_opener(NoRedirect()).open(
                urllib.request.Request(url, headers=self.auth_headers(token)),
                timeout=min(self.spec["limits"]["http_seconds"], self.remaining()))
        except urllib.error.HTTPError as error:
            try:
                require(error.code == 302, "Diagnostic parent endpoint did not return one exact redirect")
                location = error.headers.get("Location")
            finally:
                error.close()
        else:
            response.close()
            raise RuntimeError("Diagnostic parent endpoint unexpectedly returned a direct body")
        require(type(location) is str, "Missing original302 redirect")
        parts = urllib.parse.urlsplit(location)
        require(parts.scheme == "https" and parts.hostname is not None
                and parts.username is None and parts.password is None and parts.port in (None, 443)
                and (parts.hostname.endswith(".blob.core.windows.net")
                     or parts.hostname.endswith(".githubusercontent.com")
                     or parts.hostname.endswith(".amazonaws.com")), "Unsafe storage redirect")
        self.counts["parent_storage_transfers"] = 1
        self.event("DIAGNOSTIC_PARENT_STORAGE_TRANSFER_STARTED")
        # Neither the signed URL nor the bearer token is recorded; storage gets no bearer.
        response = urllib.request.build_opener(NoRedirect()).open(
            urllib.request.Request(location, headers={"User-Agent": "p196-original18-remaining5"}),
            timeout=min(self.spec["limits"]["http_seconds"], self.remaining()))
        if response.status != 200:
            response.close()
            raise RuntimeError("Diagnostic parent storage transfer failed")
        return response

    def acquire(self, token):
        art = self.spec["parent"]["artifact"]
        partial = self.out / self.spec["paths"]["partial"]
        final = self.out / self.spec["paths"]["archive"]
        require(not partial.exists() and not final.exists(), "Prior diagnostic parent custody exists")
        fd = os.open(partial, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        response = None
        total = 0
        digest = hashlib.sha256()
        begin = time.monotonic()
        try:
            response = self.response_parent(token)
            length = response.headers.get("Content-Length")
            require(length is None or (re.fullmatch("[0-9]+", length) and int(length) == art["bytes"]),
                    "Wrong original302 Content-Length")
            with os.fdopen(fd, "wb", closefd=False) as out:
                while True:
                    self.remaining()
                    require(time.monotonic() - begin < self.spec["limits"]["download_wall_seconds"],
                            "Diagnostic parent download deadline")
                    block = response.read(self.spec["limits"]["chunk_bytes"])
                    if not block:
                        break
                    total += len(block)
                    require(total <= art["bytes"], "Diagnostic parent exceeds exact bytes")
                    out.write(block)
                    digest.update(block)
                out.flush()
                os.fsync(out.fileno())
        finally:
            if response is not None:
                response.close()
            os.close(fd)
        require(total == art["bytes"] and digest.hexdigest() == art["sha256"], "Wrong complete original302 ZIP")
        partial.chmod(0o444)
        partial.rename(final)
        self.archive_record = file_record(final, art["bytes"], tick=self.remaining)
        require(self.archive_record["bytes"] == art["bytes"]
                and self.archive_record["sha256"] == art["sha256"], "Diagnostic parent changed after transfer")
        self.event("WHOLE_DIAGNOSTIC_PARENT_AUTHENTICATED")
        return final



    def zip_members(self, archive, maximum_entries, total_limit):
        infos = archive.infolist()
        require(len(infos) <= maximum_entries, "ZIP entry count exceeds its bound")
        members, names, directories, total = {}, set(), set(), 0
        for info in infos:
            self.remaining()
            name = info.filename[:-1] if info.is_dir() and info.filename.endswith("/") else info.filename
            rel = safe_relative(name)
            require(info.orig_filename == info.filename and name not in names and not info.flag_bits & 1,
                    "Ambiguous, duplicate, or encrypted ZIP entry")
            names.add(name)
            kind = stat.S_IFMT(info.external_attr >> 16)
            require(kind in ((0, stat.S_IFDIR) if info.is_dir() else (0, stat.S_IFREG)),
                    "ZIP contains a link or special file")
            directories.update(p.as_posix() for p in rel.parents if str(p) != ".")
            if info.is_dir():
                directories.add(name)
            else:
                require(0 <= info.file_size <= total_limit, "Unbounded ZIP leaf")
                total += info.file_size
                require(total <= total_limit, "ZIP expansion exceeds its exact host bound")
                members[name] = info
        require(not (set(members) & directories), "ZIP file is also a directory")
        return members

    def read_member(self, archive, info, expected):
        require(info.file_size == expected["bytes"] <= self.spec["limits"]["small_json_bytes"],
                "Wrong bounded JSON member size")
        self.remaining()
        raw = archive.read(info)
        self.remaining()
        expected_record(identity(raw), projected(expected), info.filename)
        return json.loads(raw.decode("utf-8", errors="strict")), raw

    def stream_member(self, archive, info, expected, destination=None):
        require(type(expected["bytes"]) is int and info.file_size == expected["bytes"],
                "ZIP member size differs from binding")
        output = None
        if destination is not None:
            safe_parents(destination, self.out, create=True)
            output = os.fdopen(os.open(destination, os.O_WRONLY | os.O_CREAT | os.O_EXCL |
                                       os.O_NOFOLLOW, 0o600), "wb")
        sha = hashlib.sha256()
        gh = hashlib.sha1(("blob " + str(info.file_size) + "\0").encode("ascii"))
        count = 0
        try:
            with archive.open(info, "r") as source:
                while True:
                    self.remaining()
                    block = source.read(self.spec["limits"]["chunk_bytes"])
                    if not block:
                        break
                    count += len(block)
                    require(count <= info.file_size, "Expanded member exceeds declared length")
                    sha.update(block)
                    gh.update(block)
                    if output is not None:
                        output.write(block)
            if output is not None:
                output.flush()
                os.fsync(output.fileno())
        finally:
            if output is not None:
                output.close()
        rec = {"bytes": count, "sha256": sha.hexdigest(), "computed_git_blob": gh.hexdigest()}
        expected_record(rec, projected(expected), info.filename)
        if destination is not None:
            destination.chmod(0o444)
        return rec

    def authenticate_parent_and_original(self, path):
        p, original, lim = self.spec["parent"], self.spec["original302"], self.spec["limits"]
        whole_before = fingerprint(path.lstat())
        with zipfile.ZipFile(path, "r") as outer:
            members = self.zip_members(outer, lim["parent_zip_entries"], lim["parent_uncompressed_bytes"])
            require(len(members) == p["regular_files"] and p["binding"]["member"] in members,
                    "Actual diagnostic carrier inventory differs")
            binding, binding_raw = self.read_member(outer, members[p["binding"]["member"]], p["binding"])
            require(binding["schema"] == p["expected_producer"]["binding_schema"]
                    and binding["status"] == "COMPLETE_OUTPUT_INVENTORY"
                    and binding["source_commit"] == p["source_commit"]
                    and str(binding["run_id"]) == str(p["run_id"])
                    and str(binding["attempt"]) == "1"
                    and binding["custody_errors"] == []
                    and binding["unverified_diagnostic_files"] == {}
                    and binding["file_count"] == len(binding["files"]) == p["payload_files"]
                    and set(members) == set(binding["files"]) | {p["binding"]["member"]},
                    "Diagnostic source, inventory, or custody failure")
            require(binding["current_request_counts_known"] is True
                    and binding["current_request_counts"] == {
                        "current_job_metadata_requests": 1,
                        "original302_archive_endpoint_requests": 1, "original302_storage_transfers": 1}
                    and binding["prior_connector_requests"] == 1 and binding["combined302_requests"] == 2
                    and binding["whole_original302_member"] == p["original302_member"]
                    and binding["whole_original302_verified"] is True
                    and binding["unverified_partial_member"] is None
                    and binding["original_acquisitions_by_collector"] == 0
                    and binding["native_processes"] == 0 and binding["native_acceptance"] is False
                    and binding["original_r95_295_291_requests"] == 0
                    and binding["every_original_member_remains_in_complete_original_zip"] is True,
                    "Wrong diagnostic custody or acquisition boundary")
            original_pin = binding["files"][p["original302_member"]]
            require(original_pin["bytes"] == original["artifact"]["bytes"]
                    and original_pin["sha256"] == original["artifact"]["sha256"],
                    "Diagnostic carrier does not retain the exact original302")
            new_bytes(self.out / self.spec["paths"]["diagnostic_directory"] / "artifact-bindings.original.json",
                      binding_raw, self.out, readonly=True)
            selected_metadata = {p["transport_result"]["member"]: p["transport_result"],
                                 p["raw_export_index"]["member"]: p["raw_export_index"]}
            for name, info in sorted(members.items(), key=lambda row: row[1].header_offset):
                if name == p["binding"]["member"]:
                    continue
                expected = binding["files"][name]
                require(name == p["original302_member"] or
                        (expected["bytes"] <= lim["individual_nonarchive_bytes"]),
                        "Unexpected second large carrier in diagnostic output")
                destination = None
                if name in selected_metadata:
                    leaf = selected_metadata[name]
                    pin_shape(expected)
                    require(expected["bytes"] <= lim["small_json_bytes"], "Unbounded diagnostic receipt")
                    if leaf["identity_resolution"] == "OBSERVED_EXACT_PIN":
                        expected_record(projected(expected), projected(leaf["record"]), name)
                    else:
                        require(leaf["identity_resolution"] == "PINNED_PARENT_BINDING"
                                and leaf["record"] is None, "Wrong exact binding-derived leaf mode")
                    self.resolved_parent_receipt_records[name] = projected(expected)
                    destination = self.out / self.spec["paths"]["diagnostic_directory"] / safe_relative(name)
                self.parent_files[name] = self.stream_member(outer, info, expected, destination)
            result, _, _ = read_json(self.out / self.spec["paths"]["diagnostic_directory"] /
                                     p["transport_result"]["member"], lim["small_json_bytes"])
            require(result["schema"] == p["expected_producer"]["transport_schema"]
                    and result["source_commit"] == p["source_commit"]
                    and result["base_commit"] == p["base_commit"] and result["run_id"] == p["run_id"]
                    and result["job_id"] == p["job_id"] and result["attempt"] == 1
                    and result["status"] in ("ORIGINAL302_COMPLETE_DIAGNOSTIC_TRANSPORT",
                                            "FAILED_OR_PARTIAL_DIAGNOSTIC_TRANSPORT")
                    and result["native_processes"] == 0 and result["native_acceptance"] is False
                    and result["current_request_counts"] == binding["current_request_counts"]
                    and result["all_originals_remain_in_output"] is True,
                    "Diagnostic transport metadata disagrees with the actual carrier")
            expected_record(result["whole_original_record"], projected(original_pin), "retained original302")
            require(set(self.resolved_parent_receipt_records) == set(selected_metadata),
                    "A fixed diagnostic receipt was not authenticated")
            export_index, _, _ = read_json(self.out / self.spec["paths"]["diagnostic_directory"] /
                                           p["raw_export_index"]["member"], lim["small_json_bytes"])
            require(export_index["schema"] == "p196-original302-diagnostic-export-index-v1"
                    and export_index["scope"] == "AUTHENTICATED_RAW_BYTE_TRANSPORT_ONLY"
                    and export_index["semantic_joins_performed"] is False
                    and export_index["raw_json_reserialized"] is False
                    and export_index["all_original_files_retained_in_whole_zip"] is True
                    and export_index["native_acceptance"] is False,
                    "Diagnostic raw-export index semantics differ")
            expected_record(export_index["console_ndjson_record"],
                            projected(binding["files"]["raw-export.ndjson"]), "raw diagnostic NDJSON")
            with outer.open(members[p["original302_member"]], "r") as original_stream:
                view = TimedSeekReader(original_stream, original_pin["bytes"], self.remaining)
                with zipfile.ZipFile(view, "r") as inner:
                    self.authenticate_original_members(inner)
        require(fingerprint(path.lstat()) == whole_before, "Whole new carrier changed during admission")
        self.parent_binding = binding
        new_json(self.out / "receipts/diagnostic-child-and-original302-authenticated.json", {
            "schema": "p196-original18-remaining5-carrier-admission-v1",
            "status": "WHOLE_DIAGNOSTIC_CHILD_AND_ALL204_ORIGINAL302_MEMBERS_AUTHENTICATED",
            "new_carrier": p["artifact"], "new_carrier_record": self.archive_record,
            "new_binding_record": identity(binding_raw),
            "resolved_parent_receipt_records": self.resolved_parent_receipt_records,
            "original302_record": projected(original_pin),
            "original302_member": p["original302_member"],
            "original302_files": self.original_files, "original_nested_archives": self.original_archive_records,
            "original302_materialized_regular_files": len(self.original_files) - 2,
            "whole_current_carrier_is_only_large_custody_copy": True,
            "original295_materialized": False, "native_acceptance": False}, self.out)
        self.event("COMPLETE_CARRIER_AND_ORIGINAL302_BYTES_AUTHENTICATED")

    def authenticate_original_members(self, archive):
        p, lim = self.spec["original302"], self.spec["limits"]
        members = self.zip_members(archive, 1024, 10 * 1024 ** 3)
        require(len(members) == p["regular_files_including_binding"] and p["host_binding"]["member"] in members,
                "Original302 exact204-member closure differs")
        binding, raw = self.read_member(archive, members[p["host_binding"]["member"]], p["host_binding"])
        require(set(members) == set(binding["files"]) | {p["host_binding"]["member"]}
                and len(binding["files"]) == p["payload_files"],
                "Original302 complete member set differs")
        virtual = {p["retained_runtime_zip"], p["retained_original295_zip"]}
        require(virtual <= set(members), "Original302 lost a nested original")
        self.original_files = {p["host_binding"]["member"]: identity(raw)}
        new_bytes(self.original_root / p["host_binding"]["member"], raw, self.out, readonly=True)
        small_total = 0
        for name, info in sorted(members.items(), key=lambda row: row[1].header_offset):
            if name == p["host_binding"]["member"]:
                continue
            expected = binding["files"][name]
            if name in virtual:
                if name == p["retained_runtime_zip"]:
                    require(expected["sha256"] == self.spec["runtime"]["zip_sha256"]
                            and expected["bytes"] <= self.spec["runtime"]["zip_max_bytes"],
                            "Wrong retained exact R95 archive")
                    destination = self.original_runtime_zip
                else:
                    require(expected["bytes"] == p["original295_zip"]["bytes"]
                            and expected["sha256"] == p["original295_zip"]["sha256"],
                            "Wrong specified bytes/SHA256 of whole original295")
                    destination = None
            else:
                small_total += expected["bytes"]
                require(expected["bytes"] <= lim["individual_nonarchive_bytes"]
                        and small_total <= lim["nonarchive_bytes"], "Original302 nonarchive byte bound")
                destination = self.original_root / safe_relative(name)
            rec = self.stream_member(archive, info, expected, destination)
            self.original_files[name] = rec
            if name in virtual:
                self.original_archive_records[name] = rec
        require(set(self.original_archive_records) == virtual and len(self.original_files) == 204,
                "Original302 archive authentication incomplete")


    def materialize_runtime(self):
        # Only the already authenticated nested R95 ZIP is opened. The donor's network methods are never called.
        helper = self.runtime_helper
        adapter = object.__new__(helper.RuntimeBootstrap)
        adapter.spec = {"runtime": self.spec["runtime"], "limits": self.spec["limits"]}
        adapter.runtime, adapter.scope, adapter.g = self.runtime, self.scope, self.g
        adapter.archive_record = self.original_archive_records[self.spec["original302"]["retained_runtime_zip"]]
        adapter.out = self.out
        adapter.counts = {"runtime_archive_endpoint_request_attempts": 0}
        adapter.remaining = self.remaining
        adapter.event = self.event
        adapter.extract_runtime(self.original_runtime_zip)
        self.runtime_receipt = adapter.runtime_receipt
        self.event("SAME_CARRIED_R95_RUNTIME4672_MATERIALIZED_WITH_ZERO_RUNTIME_REQUESTS")

    def materialize_inputs(self):
        require(not self.inputs.exists() and not self.inputs.is_symlink(), "Owned input root already exists")
        self.inputs.mkdir(mode=0o700)
        g, p = self.g, self.spec["original302"]
        records = {}
        def install_input(relative, raw, expected):
            self.remaining()
            expected_record(identity(raw), projected(expected), relative)
            records[relative] = new_bytes(self.inputs / safe_relative(relative), raw, self.inputs, readonly=True)
        def read_original(member, expected):
            path = g.regular_path(self.original_root, member)
            rec, raw = g.file_record(path, expected["bytes"], True)
            g.require_identity(rec, expected, member)
            return raw
        for row in self.scope["exact_input_texts"]:
            install_input(row["path"], read_original(
                p["child_evidence_prefix"] + "original-inputs/" + row["path"], row), row)
        ledger = self.scope["current291"]
        install_input(ledger["ledger_input"], read_original(
            p["child_evidence_prefix"] + "original-inputs/" + ledger["ledger_input"], ledger["ledger"]),
            ledger["ledger"])
        for node in self.scope["source_nodes"]:
            pin = g.source_pin(node)
            raw = self.selected_source_raw if node["module"] == self.spec["source_decision"]["module"] else                 read_original(p["child_context_prefix"] + node["context_path"], pin)
            install_input(node["input_path"], raw, pin)
        for row in [*self.scope["infrastructure"], *self.scope["targets"]]:
            execution_pin = row.get("audit_execution", row["audit"])
            raw = read_original(p["child_context_prefix"] + row["context_audit"], execution_pin)
            suffix = row.get("audit_print_suffix", "").encode("utf-8")
            if suffix:
                require(raw.endswith(suffix), "Executed audit lacks the exact retained print suffix")
                raw = raw[:-len(suffix)]
            install_input(row["audit_input"], raw, row["audit"])
        for row in self.scope["accepted_dependencies"]:
            install_input(row["object_input"], read_original(
                p["child_context_prefix"] + row["context_object"], row["object"]), row["object"])
        require(len(records) == 58, "Wrong selected native input file count")
        new_json(self.out / "receipts/selected-native-inputs.json", {
            "schema": "p196-original18-remaining5-selected-inputs-v1",
            "status": "EXACT58_INPUTS_FROM_AUTHENTICATED302_AND_REVIEWED_SINGLE_SOURCE",
            "files": records, "file_count": len(records), "accepted_dependency_objects": 15,
            "new_objects_installed": 0, "source_decision": self.spec["source_decision"],
            "native_acceptance": False}, self.out)
        self.event("SELECTED58_NATIVE_INPUTS_MATERIALIZED")

    def actual_binding(self):
        require(self.job_id is not None and self.parent_binding is not None
                and set(self.original_archive_records) ==
                    {self.spec["original302"]["retained_runtime_zip"],
                     self.spec["original302"]["retained_original295_zip"]},
                "Missing live whole-carrier authority")
        jobs = self.out / self.spec["current_job_metadata"]["raw_receipt_member"]
        jobs_record = file_record(jobs, self.spec["current_job_metadata"]["maximum_bytes"])
        art = self.spec["parent"]["artifact"]
        binding = {
            "schema": "p196-original18-standalone-root-binding-v1",
            "state": "ROOT_BOUND_FOR_STANDALONE_RUN", "supplier_mode": "RETAIN_VALIDATED_ORIGINAL302_PREFIX",
            "source_commit": self.source["source_commit"], "base_commit": self.source["base_commit"],
            "run_id": self.source["run_id"], "job_id": self.job_id, "attempt": 1,
            "input_root": str(self.inputs), "runtime_root": str(self.runtime),
            "root_input_review": self.source["root_host_review"],
            "input_origin": {"kind": "ROOT_VERIFIED_CHILD_CARRIER", "artifact_id": art["id"],
                             "record_git_blob": self.spec["parent"]["root_diagnostic_review"]},
            "whole_current_carrier_custody": {
                "root": str(self.out), "relative_path": self.spec["paths"]["archive"],
                "artifact_id": art["id"], "bytes": art["bytes"], "sha256": art["sha256"]},
            "historical_compatibility_record": None,
            "continuation302": {
                "historical_original302_artifact_id": self.spec["original302"]["artifact"]["id"],
                "original_root": str(self.original_root), "current_jobs_metadata_path": str(jobs),
                "current_jobs_metadata_record": jobs_record,
                "original302_inside_current_carrier": self.spec["parent"]["original302_member"],
                "nested_archives_verified_from_live_bytes": self.original_archive_records}}
        raw = json_bytes(binding)
        actual, job = self.c.checked_current_binding(self.g, self.continuation_spec,
                                                      self.scope, raw, self.spec)
        new_bytes(self.out / "receipts/native-run-binding.original.json", raw, self.out, readonly=True)
        return actual, raw, job

    def execute_remaining(self):
        binding, raw, job = self.actual_binding()
        self.remaining()
        Gate = self.c.make_continuation_class(self.g, self.exporter, self.continuation_spec,
                                              self.original_archive_records)
        gate = Gate(self.scope, self.scope_raw, binding, raw, job)
        self.g.write_json(gate.evidence / "effective-continuation-spec.json", self.continuation_spec)
        self.g.write_json(gate.evidence / "outer-host-source.json", self.source)
        self.native_started = True
        self.status = "RUNNING_ONLY_REMAINING_FIVE_STAGES12_THROUGH26"
        failure = None
        try:
            gate.run()
        except BaseException as error:
            failure = failure_record(error)
        finally:
            try:
                gate.close_receipt(failure)
            except BaseException as error:
                if failure is None:
                    failure = failure_record(error)
            try:
                report = gate.raw_exporter.collect_existing()
                print("ORIGINAL18_NATIVE_RAW_SUMMARY " +
                      json.dumps(report, sort_keys=True, separators=(",", ":")), flush=True)
            except BaseException as error:
                print("ORIGINAL18_NATIVE_RAW_EXPORT_FAILURE " +
                      json.dumps(failure_record(error), sort_keys=True), flush=True)
                if failure is None:
                    failure = failure_record(error)
        self.native_failure = failure
        require(failure is None, "Remaining-five native gate failed; exact receipts and raw streams are retained")
        self.status = "FIVE_REMAINING_MODULES_SIX_FULL_ENDPOINTS_ACCEPTED_WITH_RETAINED302_PREFIX"

    def run(self):
        token = os.environ.get("GH_TOKEN", "")
        require(token, "Authorized current metadata and one new diagnostic-parent request need a token")
        self.current_job(token)
        archive = self.acquire(token)
        self.authenticate_parent_and_original(archive)
        self.materialize_runtime()
        self.materialize_inputs()
        self.execute_remaining()

    def close(self, failure):
        new_json(self.out / "receipts/host-result.json", {
            "schema": "p196-original18-remaining5-host-result-v1",
            "status": self.status if failure is None else "FAILED_NO_COMPLETE_REMAINING5_ACCEPTANCE",
            **{k: self.source[k] for k in ("source_commit", "base_commit", "run_id", "attempt")},
            "job_id": self.job_id, "failure": failure, "native_failure": self.native_failure,
            "native_started": self.native_started, "request_counts": self.counts,
            "whole_current_carrier_record": self.archive_record,
            "old302_R95_295_291_endpoint_requests": 0,
            "fixed_current_scope": self.spec["counts"], "canonical_ledger_written": False,
            "elapsed_seconds": time.monotonic() - self.started}, self.out)


def collect(spec):
    """Always retain complete/partial carrier bytes and the entire attempted native child."""
    started = time.monotonic()
    tmp = root_directory(os.environ["RUNNER_TEMP"])
    out = tmp / spec["paths"]["output_directory"]
    if not out.exists():
        require(not out.is_symlink(), "Redirected collection output")
        out.mkdir(mode=0o700)
    root_directory(str(out))
    binding_path = out / spec["paths"]["binding"]
    require(not binding_path.exists() and not binding_path.is_symlink(), "Collection is single-use")
    errors, unverified, files = [], {}, {}
    counts = None
    relocated = False
    fallback = False
    def remaining():
        require(time.monotonic() - started < spec["limits"]["collection_wall_seconds"],
                "Remaining-five collection deadline")
    # Measure the small original counter before hashing any multi-GB file.
    try:
        events = sorted((out / "receipts").glob("request-event-*.json"))
        require(len(events) <= 64, "Unbounded request event count")
        if events:
            observed, _, _ = read_json(events[-1], 65536)
            require(observed["schema"] == "p196-original18-remaining5-request-event-v1"
                    and observed["source_commit"] == os.environ.get("GITHUB_SHA")
                    and str(observed["run_id"]) == os.environ.get("GITHUB_RUN_ID")
                    and observed["attempt"] == 1, "Wrong actual request observation")
            keys = ("current_job_metadata_requests", "parent_archive_endpoint_requests",
                    "parent_storage_transfers")
            require(all(type(observed[k]) is int and observed[k] in (0, 1) for k in keys)
                    and observed["parent_storage_transfers"] <= observed["parent_archive_endpoint_requests"],
                    "Invalid measured acquisition counts")
            counts = {k: observed[k] for k in keys}
    except BaseException as error:
        errors.append({"phase": "request-observation", **failure_record(error)})
    child = tmp / spec["paths"]["child_work_directory"]
    target = out / spec["paths"]["child_directory"]
    if child.exists() or child.is_symlink():
        try:
            root_directory(str(child))
            require(not target.exists() and not target.is_symlink(), "Child custody already exists")
            require(child.stat().st_dev == out.stat().st_dev, "Cross-device child relocation")
            os.rename(child, target)
            relocated = True
        except BaseException as error:
            fallback = True
            errors.append({"phase": "child-relocation", **failure_record(error)})
    total = 0
    try:
        for directory, dirs, names in os.walk(out, followlinks=False):
            remaining()
            for name in dirs:
                path = Path(directory) / name
                require(path.is_dir() and not path.is_symlink(), "Redirected collected directory")
            for name in sorted(names):
                remaining()
                path = Path(directory) / name
                member = path.relative_to(out).as_posix()
                safe_relative(member)
                require(member != spec["paths"]["binding"]
                        and len(files) + len(unverified) < spec["limits"]["collection_file_limit"],
                        "Collection file limit exceeded")
                maximum = spec["limits"]["parent_max_archive_bytes"] if member in (
                    spec["paths"]["archive"], spec["paths"]["partial"]) else spec["limits"]["nonarchive_bytes"]
                try:
                    rec = file_record(path, maximum, tick=remaining)
                    total += rec["bytes"]
                    require(total <= spec["limits"]["collection_total_bytes"], "Collection total byte bound")
                    files[member] = rec
                except BaseException as error:
                    unverified[member] = {"classification": "UNVERIFIED_DIAGNOSTIC_BYTES",
                                          "observed_bytes": path.lstat().st_size,
                                          "retained_in_output": True, "reason": failure_record(error)}
    except BaseException as error:
        errors.append({"phase": "whole-output-inventory", **failure_record(error)})
    verified = False
    art = spec["parent"]["artifact"]
    if spec["paths"]["archive"] in files:
        rec = files[spec["paths"]["archive"]]
        verified = rec["bytes"] == art["bytes"] and rec["sha256"] == art["sha256"]
        if not verified or spec["paths"]["partial"] in files:
            errors.append({"phase": "carrier-identity", "message": "Invalid complete/partial custody relationship"})
    acceptance_member = spec["paths"]["child_directory"] + "/evidence/continuation-acceptance.json"
    result = {
        "schema": "p196-original18-remaining5-diagnostic-child-custody-v1",
        "status": "COMPLETE_OUTPUT_INVENTORY" if not errors and not unverified else "PARTIAL_OUTPUT_INVENTORY",
        "source_commit": os.environ.get("GITHUB_SHA"), "run_id": os.environ.get("GITHUB_RUN_ID"),
        "attempt": os.environ.get("GITHUB_RUN_ATTEMPT"), "request_counts": counts,
        "request_counts_known": counts is not None, "old302_R95_295_291_endpoint_requests": 0,
        "whole_current_carrier_member": spec["paths"]["archive"] if verified else None,
        "whole_current_carrier_verified": verified, "whole_parent_artifact": art,
        "historical_original302_retained_inside_parent": verified,
        "original302_R95_295_291_nested_bytes_preserved": verified,
        "child_directory_relocated_once": relocated, "fallback_child_upload_required": fallback,
        "files": files, "copied_files": len(files), "unverified_diagnostic_files": unverified,
        "custody_errors": errors, "collector_original_requests": 0, "collector_native_processes": 0,
        "observed_continuation_acceptance_record": files.get(acceptance_member),
        "native_acceptance_claimed_by_collector": False}
    rec = new_json(binding_path, result, out)
    print("ORIGINAL18_REMAINING5_CUSTODY " + json.dumps({
        "status": result["status"], "binding_record": rec, "files": len(files),
        "unverified_files": len(unverified), "custody_errors": len(errors),
        "request_counts": counts, "whole_current_carrier_verified": verified,
        "fallback_child_upload_required": fallback, "native_acceptance": False},
        sort_keys=True, separators=(",", ":")), flush=True)
    if errors or unverified:
        raise SystemExit(1)


def main():
    require(len(sys.argv) == 2 and sys.argv[1] in ("plan", "preflight", "run", "collect"),
            "Use only the reviewed remaining-five entry")
    spec, raw = load_spec()
    if sys.argv[1] == "plan":
        print(json.dumps({"state": spec["state"], "scope": spec["counts"],
                          "parent": spec["parent"]["artifact"], "source_decision": spec["source_decision"],
                          "native_ready": False}, sort_keys=True))
        return
    if sys.argv[1] == "collect":
        collect(spec)
        return
    workspace, tmp, source = source_preflight(spec, raw)
    if sys.argv[1] == "preflight":
        return
    host = None
    failure = None
    try:
        host = RemainingFiveHost(spec, raw, workspace, tmp, source)
        host.run()
    except BaseException as error:
        failure = failure_record(error)
    finally:
        if host is not None:
            host.close(failure)
    if failure is not None:
        print("ORIGINAL18_REMAINING5_FAILURE " + json.dumps(failure, sort_keys=True), flush=True)
        raise SystemExit(1)


if __name__ == "__main__":
    main()

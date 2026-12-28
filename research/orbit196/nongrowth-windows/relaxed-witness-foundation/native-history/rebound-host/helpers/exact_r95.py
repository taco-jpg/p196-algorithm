#!/usr/bin/env python3
"""Exact R95 runtime bootstrap and source-bound wrapper for unchanged child295."""
from pathlib import Path, PurePosixPath
import ast
import hashlib
import json
import os
import re
import signal
import stat
import subprocess
import sys
import tarfile
import time
import types
import urllib.error
import urllib.parse
import urllib.request
import zipfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve(strict=True).parent
SPEC_GIT = "5179b66d9e2dfad3985a0d3f7a647df3168f9947"
REPOSITORY = "taco-jpg/p196-algorithm"
HOST_SCHEMA = "p196-original18-r95-child295-actions-host-v1"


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


def load_spec():
    spec, raw, rec = read_json(HERE / "host-spec.json", 1024 * 1024)
    require(rec["computed_git_blob"] == SPEC_GIT and spec["schema"] == HOST_SCHEMA
            and spec["repository"] == REPOSITORY, "Wrong immutable host specification")
    return spec, raw, rec


def git(root, args, maximum=8 * 1024 * 1024):
    result = subprocess.run(["git", *args], cwd=root, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, timeout=30, check=False,
                            env={**os.environ, "GIT_OPTIONAL_LOCKS": "0"})
    require(result.returncode == 0 and len(result.stdout) <= maximum
            and len(result.stderr) <= maximum, "Read-only Git source check failed")
    return result.stdout


def exact_module(path, pin, name):
    rec, raw = file_record(path, pin["bytes"], True)
    expected_record(rec, pin, path.name)
    ast.parse(raw.decode("utf-8"), filename=str(path))
    module = types.ModuleType(name)
    module.__file__ = str(path)
    module.__package__ = ""
    sys.modules[name] = module
    exec(compile(raw, str(path), "exec"), module.__dict__)
    return module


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


def source_preflight(spec, spec_raw):
    workspace = root_directory(os.environ["GITHUB_WORKSPACE"])
    tmp = root_directory(os.environ["RUNNER_TEMP"])
    w = spec["workflow"]
    require(HERE == workspace / safe_relative(w["host_directory"]), "Wrong host source directory")
    env = current_environment(spec)
    activation, activation_raw, activation_rec = read_json(
        workspace / safe_relative(w["activation_path"]), 65536)
    keys = {"schema", "state", "repository", "branch", "workflow_name", "job_key",
            "job_name", "workflow_path", "workflow_git_blob", "host_spec_git_blob",
            "host_controller_git_blob", "child_author_index", "child_review_index",
            "runtime_artifact_id", "child295_artifact_id", "base_commit", "root_input_review"}
    require(set(activation) == keys and activation["schema"] ==
            "p196-original18-r95-child295-activation-v1"
            and activation["state"] == "ROOT_BOUND_FOR_ONE_RUNTIME_AND_CHILD295",
            "Host activation is incomplete")
    for field in ("base_commit", "root_input_review"):
        require(isinstance(activation[field], str)
                and re.fullmatch("[0-9a-f]{40}", activation[field]) is not None,
                "Missing Root activation authority")
    for field, value in (("repository", spec["repository"]), ("branch", spec["branch"]),
                         ("workflow_name", w["name"]), ("job_key", w["job_key"]),
                         ("job_name", w["job_name"]), ("workflow_path", w["active_path"]),
                         ("host_spec_git_blob", SPEC_GIT),
                         ("child_author_index", spec["child"]["author_index"]),
                         ("child_review_index", spec["child"]["reviewed_index"]),
                         ("runtime_artifact_id", spec["runtime"]["artifact_id"]),
                         ("child295_artifact_id", spec["child"]["original295_artifact_id"])):
        require(activation[field] == value, "Activation field differs: " + field)
    self_rec, self_raw = file_record(HERE / "bootstrap_host.py", 256 * 1024, True)
    require(activation["host_controller_git_blob"] == self_rec["computed_git_blob"],
            "Activation does not bind the current host")
    ast.parse(self_raw.decode("utf-8"), filename="bootstrap_host.py")
    inactive_rec, inactive_raw = file_record(workspace / w["inactive_path"], 256 * 1024, True)
    active_rec, active_raw = file_record(workspace / w["active_path"], 256 * 1024, True)
    require(active_raw == inactive_raw and active_rec == inactive_rec
            and activation["workflow_git_blob"] == active_rec["computed_git_blob"],
            "Active workflow differs from the reviewed inactive copy")
    parents = git(workspace, ["rev-list", "--parents", "-n", "1", "HEAD"]).decode().strip().split()
    require(parents == [env["source_commit"], activation["base_commit"]], "Wrong sole clean parent")
    changes = git(workspace, ["diff", "--name-status", "-z", activation["base_commit"],
                              env["source_commit"]]).decode("utf-8").split("\0")
    require(changes[-1] == "", "Malformed exact activation diff")
    rows = changes[:-1]
    require(len(rows) == 4, "Activation changes more than two paths")
    actual_changes = {rows[i+1]: rows[i] for i in range(0, len(rows), 2)}
    require(actual_changes == {w["active_path"]: "A", w["activation_path"]: "M"},
            "Activation is not the exact new-workflow plus binding delta")
    require(git(workspace, ["status", "--porcelain=v1", "--untracked-files=all"]) == b"",
            "Checkout is dirty before acquisition")
    base_activation_raw = git(workspace, ["show", activation["base_commit"] + ":" + w["activation_path"]])
    template = dict(activation)
    template.update(state="INACTIVE_SOURCE_ONLY", base_commit=None, root_input_review=None)
    require(json.loads(base_activation_raw.decode("utf-8")) == template,
            "The clean parent lacks the exact inactive activation template")
    selected = {row["path"]: row for row in spec["child"]["files"]}
    require(len(selected) == 30, "The frozen child source set changed")
    tracked = {}
    for item in git(workspace, ["ls-tree", "-r", "-z", activation["base_commit"], "--",
                               spec["child"]["publication_directory"], w["host_directory"]]).split(b"\0"):
        if not item:
            continue
        header, path = item.split(b"\t", 1)
        mode, kind, pin = header.decode("ascii").split()
        if kind == "blob":
            tracked[path.decode("utf-8")] = (mode, pin)
    checked = {}
    for name, row in selected.items():
        rec, raw = file_record(workspace / safe_relative(name), max(row["bytes"], 1), True)
        expected_record(rec, row, name)
        require(name in tracked and tracked[name][1] == row["computed_git_blob"]
                and tracked[name][0] in ("100644", "100755"), "Frozen child differs from clean base")
        if name.endswith(".py"):
            ast.parse(raw.decode("utf-8"), filename=name)
        checked[name] = rec
    for name, rec in ((w["controller_path"], self_rec),
                      (w["spec_path"], identity(spec_raw)),
                      (w["inactive_path"], inactive_rec)):
        require(name in tracked and tracked[name][1] == rec["computed_git_blob"],
                "The clean parent does not contain the exact host source")
    for name in (spec["paths"]["runtime_directory"], spec["paths"]["child_work_directory"],
                 spec["paths"]["child_inputs_directory"]):
        p = tmp / name
        require(not p.exists() and not p.is_symlink(), "An owned attempt directory already exists")
    binding_path = workspace / spec["child"]["binding_output_path"]
    require(not binding_path.exists() and not binding_path.is_symlink(), "A prior child run binding exists")
    child_spec, _, _ = read_json(workspace / spec["child"]["authority_spec_path"], 1024 * 1024)
    require(child_spec["source_activation_blockers"] == []
            and child_spec["parent"]["artifact"]["id"] == spec["child"]["original295_artifact_id"],
            "The selected child is blocked or names another parent")
    controller_pin = selected[spec["child"]["controller_path"]]
    g = exact_module(workspace / spec["child"]["controller_path"], controller_pin,
                     "original18_host_frozen_standalone")
    scope, scope_raw = g.load_scope()
    require(scope["runtime"]["manifest_sha256"] == spec["runtime"]["manifest_sha256"]
            and scope["runtime"]["regular_file_count"] == 4672
            and scope["runtime"]["provider_requests"] == 0
            and scope["counts"]["new_targets"] == 6, "Frozen child runtime boundary changed")
    wrapper_pin = selected[spec["child"]["wrapper_path"]]
    wrapper = exact_module(workspace / spec["child"]["wrapper_path"], wrapper_pin,
                           "original18_host_frozen_wrapper")
    wrapper.exact_scope(child_spec, scope)
    env.update(base_commit=activation["base_commit"], root_input_review=activation["root_input_review"])
    receipt = {"schema": "p196-original18-host-source-preflight-v1", "status": "EXACT_SOURCE_GATE_PASSED",
               **env, "activation_record": activation_rec, "host_source_record": self_rec,
               "host_spec_record": identity(spec_raw), "workflow_record": active_rec,
               "frozen_child_files": checked, "changed_paths": actual_changes,
               "python_ast_and_import_gate_executed_by_host": True,
               "runtime_archive_requests": 0, "original295_requests": 0,
               "original291_requests": 0, "native_processes": 0}
    return workspace, tmp, activation, receipt, g, scope


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, new_url):
        return None


class RuntimeBootstrap:
    def __init__(self, spec, spec_raw, workspace, tmp, activation, source_receipt, g, scope):
        self.spec, self.spec_raw = spec, spec_raw
        self.workspace, self.tmp, self.activation = workspace, tmp, activation
        self.source_receipt, self.g, self.scope = source_receipt, g, scope
        self.started = time.monotonic()
        self.out = tmp / spec["paths"]["host_output_directory"]
        require(not self.out.exists() and not self.out.is_symlink(), "Owned host evidence already exists")
        self.out.mkdir(mode=0o700)
        for name in ("original", "metadata", "receipts", "host-source", "logs"):
            (self.out / name).mkdir(mode=0o700)
        self.runtime = tmp / spec["paths"]["runtime_directory"]
        self.counts = {"current_job_metadata_request_attempts": 0,
                       "runtime_archive_endpoint_request_attempts": 0,
                       "runtime_object_storage_transfer_attempts": 0}
        self.event_number = 0
        self.archive_record = None
        self.job = None
        self.runtime_receipt = None
        self.events = []
        new_json(self.out / "receipts/source-preflight.json", source_receipt, self.out)
        for path in (spec["workflow"]["controller_path"], spec["workflow"]["spec_path"],
                     spec["workflow"]["inactive_path"], spec["workflow"]["activation_path"],
                     spec["workflow"]["active_path"]):
            rec, raw = file_record(workspace / path, 1024 * 1024, True)
            name = path.replace("/", "__")
            new_bytes(self.out / "host-source" / name, raw, self.out, readonly=True)
        self.event("READY_WITH_ZERO_REQUESTS")

    def remaining(self):
        left = self.spec["limits"]["runtime_prepare_wall_seconds"] - (time.monotonic() - self.started)
        require(left > 0, "Runtime bootstrap deadline exhausted")
        return left

    def event(self, state, **fields):
        self.event_number += 1
        value = {"schema": "p196-original18-host-acquisition-event-v1",
                 "event": self.event_number, "state": state, **self.counts,
                 "source_commit": self.source_receipt["source_commit"],
                 "run_id": self.source_receipt["run_id"], "attempt": 1,
                 "current_metadata_is_not_an_original_archive": True,
                 "child295_accounting_owned_by_unchanged_child": True,
                 "original291_provider_requests": 0,
                 "elapsed_seconds": time.monotonic() - self.started, **fields}
        name = "receipts/acquisition-event-" + str(self.event_number).zfill(3) + ".json"
        rec = new_json(self.out / name, value, self.out)
        self.events.append({"member": name, "record": rec})
        return value

    def auth_headers(self, token):
        return {"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
                "X-GitHub-Api-Version": self.spec["current_job_metadata"]["api_version"],
                "User-Agent": "p196-original18-exact-runtime-host"}

    def job_metadata(self, token):
        contract = self.spec["current_job_metadata"]
        run_id = self.source_receipt["run_id"]
        url = contract["endpoint_template"].format(run_id=run_id)
        require(self.counts["current_job_metadata_request_attempts"] == 0, "Current metadata was already requested")
        self.counts["current_job_metadata_request_attempts"] = 1
        self.event("CURRENT_JOB_METADATA_REQUEST_STARTED")
        partial = self.out / "metadata/current-jobs.original.partial.json"
        fd = os.open(partial, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        started = time.monotonic()
        response = None
        total = 0
        try:
            request = urllib.request.Request(url, headers=self.auth_headers(token))
            response = urllib.request.build_opener(NoRedirect()).open(
                request, timeout=min(contract["timeout_seconds"], self.remaining()))
            require(response.status == 200 and response.geturl() == url, "Wrong current metadata response")
            with os.fdopen(fd, "wb", closefd=False) as target:
                while True:
                    self.remaining()
                    require(time.monotonic() - started < contract["timeout_seconds"], "Current metadata deadline exhausted")
                    chunk = response.read(self.spec["limits"]["chunk_bytes"])
                    if not chunk:
                        break
                    total += len(chunk)
                    require(total <= contract["maximum_bytes"], "Current metadata exceeds its bound")
                    target.write(chunk)
                target.flush()
                os.fsync(target.fileno())
        finally:
            if response is not None:
                response.close()
            os.close(fd)
        final = self.out / contract["raw_receipt_member"]
        partial.chmod(0o444)
        partial.rename(final)
        data, raw, rec = read_json(final, contract["maximum_bytes"])
        require(type(data) is dict and type(data.get("total_count")) is int
                and data["total_count"] == 1 and type(data.get("jobs")) is list
                and len(data["jobs"]) == 1, "Current attempt does not have the sole expected job")
        job = data["jobs"][0]
        require(type(job) is dict and type(job.get("id")) is int and job["id"] > 0
                and type(job.get("run_id")) is int and job["run_id"] == run_id,
                "Current numeric run/job identity differs")
        expected = {"head_sha": self.source_receipt["source_commit"],
                    "name": self.spec["workflow"]["job_name"],
                    "workflow_name": self.spec["workflow"]["name"],
                    "head_branch": self.spec["branch"], "status": "in_progress"}
        for key, value in expected.items():
            require(job.get(key) == value, "Current job metadata differs: " + key)
        require(job.get("url") == "https://api.github.com/repos/" + REPOSITORY +
                "/actions/jobs/" + str(job["id"]), "Current job repository route differs")
        self.job = {"job_id": job["id"], "raw_record": rec, "raw_member": contract["raw_receipt_member"],
                    "run_id": run_id, "attempt": 1, **expected}
        self.event("CURRENT_JOB_METADATA_AUTHENTICATED", job_id=job["id"], raw_metadata_record=rec)
        return self.job

    def runtime_response(self, token):
        rt = self.spec["runtime"]
        url = "https://api.github.com/repos/" + REPOSITORY + "/actions/artifacts/" + str(rt["artifact_id"]) + "/zip"
        require(self.counts["runtime_archive_endpoint_request_attempts"] == 0, "Runtime original was already requested")
        self.counts["runtime_archive_endpoint_request_attempts"] = 1
        self.event("R95_RUNTIME_ORIGINAL_REQUEST_STARTED", runtime_artifact_id=rt["artifact_id"])
        request = urllib.request.Request(url, headers=self.auth_headers(token))
        location = None
        try:
            response = urllib.request.build_opener(NoRedirect()).open(
                request, timeout=min(self.spec["limits"]["http_call_seconds"], self.remaining()))
        except urllib.error.HTTPError as error:
            try:
                require(error.code == 302, "Runtime archive endpoint did not return its exact redirect")
                location = error.headers.get("Location")
            finally:
                error.close()
        else:
            response.close()
            raise RuntimeError("Runtime archive endpoint unexpectedly returned a direct body")
        require(isinstance(location, str), "Runtime redirect is missing")
        parsed = urllib.parse.urlsplit(location)
        require(parsed.scheme == "https" and parsed.hostname is not None
                and parsed.username is None and parsed.password is None
                and parsed.port in (None, 443)
                and (parsed.hostname.endswith(".blob.core.windows.net")
                     or parsed.hostname.endswith(".githubusercontent.com")
                     or parsed.hostname.endswith(".amazonaws.com")),
                "Runtime redirect is not an allowed HTTPS object-storage host")
        self.counts["runtime_object_storage_transfer_attempts"] = 1
        self.event("R95_RUNTIME_TRANSFER_STARTED")
        # The signed URL is never written to a receipt; no bearer token is sent to storage.
        response = urllib.request.build_opener(NoRedirect()).open(
            urllib.request.Request(location, headers={"User-Agent": "p196-original18-exact-runtime-host"}),
            timeout=min(self.spec["limits"]["http_call_seconds"], self.remaining()))
        if response.status != 200:
            response.close()
            raise RuntimeError("Runtime object-storage transfer did not succeed")
        return response

    def acquire_runtime(self, token):
        rt = self.spec["runtime"]
        partial = self.out / self.spec["paths"]["runtime_partial"]
        final = self.out / self.spec["paths"]["runtime_archive"]
        require(not final.exists() and not final.is_symlink()
                and not partial.exists() and not partial.is_symlink(), "Prior runtime custody exists")
        fd = os.open(partial, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        response = None
        total = 0
        sha = hashlib.sha256()
        started = time.monotonic()
        try:
            response = self.runtime_response(token)
            length = response.headers.get("Content-Length")
            if length is not None:
                require(re.fullmatch("[0-9]+", length) is not None
                        and int(length) <= rt["zip_max_bytes"], "Unbounded runtime Content-Length")
            with os.fdopen(fd, "wb", closefd=False) as target:
                while True:
                    self.remaining()
                    require(time.monotonic() - started < self.spec["limits"]["runtime_download_wall_seconds"],
                            "Runtime download deadline exhausted")
                    chunk = response.read(self.spec["limits"]["chunk_bytes"])
                    if not chunk:
                        break
                    total += len(chunk)
                    require(total <= rt["zip_max_bytes"], "Runtime archive exceeds its exact upper bound")
                    target.write(chunk)
                    sha.update(chunk)
                target.flush()
                os.fsync(target.fileno())
            if length is not None:
                require(total == int(length), "Runtime transfer ended before its advertised length")
        finally:
            if response is not None:
                response.close()
            os.close(fd)
        self.remaining()
        require(total > 0 and sha.hexdigest() == rt["zip_sha256"], "Wrong complete original runtime ZIP")
        # Whole/partial custody was already inside the output before hashing or promotion.
        partial.chmod(0o444)
        partial.rename(final)
        self.archive_record = file_record(final, rt["zip_max_bytes"], tick=self.remaining)
        require(self.archive_record["bytes"] == total and self.archive_record["sha256"] == rt["zip_sha256"],
                "Runtime changed before complete custody was recorded")
        self.event("R95_RUNTIME_ZIP_AUTHENTICATED", archive_record=self.archive_record,
                   retained_member=self.spec["paths"]["runtime_archive"])
        return final

    def zip_member(self, archive, info, destination, expected_sha, maximum):
        require(not info.is_dir() and not info.flag_bits & 1 and 0 <= info.file_size <= maximum
                and stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG), "Wrong runtime ZIP member type")
        fd = os.open(destination, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        total = 0
        sha = hashlib.sha256()
        try:
            with archive.open(info, "r") as source, os.fdopen(fd, "wb", closefd=False) as target:
                while True:
                    self.remaining()
                    chunk = source.read(self.spec["limits"]["chunk_bytes"])
                    if not chunk:
                        break
                    total += len(chunk)
                    require(total <= info.file_size and total <= maximum, "Runtime ZIP member exceeds bound")
                    target.write(chunk)
                    sha.update(chunk)
                target.flush()
                os.fsync(target.fileno())
        finally:
            os.close(fd)
        require(total == info.file_size and sha.hexdigest() == expected_sha, "Wrong original runtime member bytes")
        destination.chmod(0o444)
        return file_record(destination, maximum, tick=self.remaining)

    def extract_runtime(self, zip_path):
        spec, rt, limits = self.spec, self.spec["runtime"], self.spec["limits"]
        require(not self.runtime.exists() and not self.runtime.is_symlink(), "Runtime extraction already exists")
        self.runtime.mkdir(mode=0o700)
        manifest_path = self.runtime / rt["manifest_relative_path"]
        tar_path = self.runtime / "runtime.tar.gz"
        with zipfile.ZipFile(zip_path, "r") as archive:
            infos = archive.infolist()
            require(1 <= len(infos) <= limits["runtime_zip_members"], "Runtime ZIP member bound exceeded")
            members = {}
            for info in infos:
                name = info.filename[:-1] if info.is_dir() and info.filename.endswith("/") else info.filename
                safe_relative(name)
                require(name not in members and info.orig_filename == info.filename
                        and not info.flag_bits & 1, "Duplicate or encrypted runtime ZIP member")
                require(stat.S_IFMT(info.external_attr >> 16) in
                        (0, stat.S_IFREG, stat.S_IFDIR), "Special runtime ZIP member")
                members[name] = info
            require(rt["manifest_member"] in members and rt["tar_member"] in members, "Missing pinned runtime members")
            manifest_rec = self.zip_member(archive, members[rt["manifest_member"]], manifest_path,
                                           rt["manifest_sha256"], limits["runtime_manifest_bytes"])
            tar_rec = self.zip_member(archive, members[rt["tar_member"]], tar_path,
                                     rt["tar_sha256"], rt["zip_max_bytes"])
            zip_member_inventory = [{"path": name, "bytes": item.file_size,
                                     "compressed_bytes": item.compress_size,
                                     "directory": item.is_dir()} for name, item in sorted(members.items())]
        manifest, raw, check_rec = read_json(manifest_path, limits["runtime_manifest_bytes"])
        require(check_rec == manifest_rec and type(manifest.get("files")) is list
                and manifest["checker_commit"] == rt["checker_commit"]
                and type(manifest["p196_compilations"]) is int and manifest["p196_compilations"] == 0
                and type(manifest["p196_replays"]) is int and manifest["p196_replays"] == 0,
                "Pinned runtime provenance differs")
        expected = {}
        directories = {"runtime"}
        total_bytes = 0
        regular = 0
        for row in manifest["files"]:
            self.remaining()
            require(type(row) is dict, "Malformed runtime inventory row")
            name = row["path"]
            rel = safe_relative(name)
            require(rel.parts[0] == "runtime" and name not in expected, "Duplicate runtime inventory path")
            require(row["type"] in ("file", "symlink", "directory"), "Unknown runtime manifest type")
            if row["type"] == "file":
                require(type(row["bytes"]) is int and row["bytes"] >= 0
                        and re.fullmatch("[0-9a-f]{64}", row["sha256"]) is not None, "Invalid runtime file pin")
                total_bytes += row["bytes"]
                regular += 1
            elif row["type"] == "symlink":
                require(isinstance(row["target"], str) and row["target"]
                        and "\0" not in row["target"]
                        and not Path(row["target"]).is_absolute(), "Unsafe pinned runtime link")
            else:
                directories.add(name)
            for parent in rel.parents:
                if str(parent) != ".":
                    directories.add(parent.as_posix())
            expected[name] = row
        require(regular == rt["regular_file_count"] == 4672
                and total_bytes <= limits["runtime_total_file_bytes"]
                and len(expected) <= limits["runtime_tar_members"], "Unbounded or incomplete runtime inventory")
        leaves = {name for name, row in expected.items() if row["type"] != "directory"}
        require(not any(name in leaves for name in directories), "Runtime leaf is also a parent directory")
        seen, seen_leaves, links = set(), set(), []
        extracted_bytes = 0
        with tarfile.open(tar_path, "r|gz") as archive:
            for item in archive:
                self.remaining()
                raw_name = item.name[:-1] if item.name.endswith("/") else item.name
                name = raw_name[2:] if raw_name.startswith("./") else raw_name
                rel = safe_relative(name)
                require(rel.parts[0] == "runtime" and name not in seen
                        and len(seen) < limits["runtime_tar_members"], "Duplicate or misplaced runtime tar member")
                seen.add(name)
                target = self.runtime / rel
                safe_parents(target, self.runtime, create=True)
                if item.isdir():
                    require(name in directories, "Unexpected runtime directory")
                    if not target.exists():
                        target.mkdir(mode=0o755)
                    require(target.is_dir() and not target.is_symlink(), "Runtime directory redirected")
                    continue
                require(name in expected, "Unlisted runtime tar leaf")
                row = expected[name]
                require((item.isfile() and row["type"] == "file")
                        or (item.issym() and row["type"] == "symlink"),
                        "Runtime tar type differs or uses a hardlink/special member")
                require(not target.exists() and not target.is_symlink(), "Duplicate extracted runtime leaf")
                seen_leaves.add(name)
                if item.issym():
                    require(item.linkname == row["target"], "Runtime symbolic link target differs")
                    resolved = (target.parent / item.linkname).resolve(strict=False)
                    require(resolved.is_relative_to(self.runtime), "Runtime symbolic link escapes extraction")
                    links.append((target, item.linkname))
                    continue
                require(item.size == row["bytes"], "Runtime tar file size differs")
                source = archive.extractfile(item)
                require(source is not None, "Missing runtime tar bytes")
                fd = os.open(target, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
                count = 0
                sha = hashlib.sha256()
                try:
                    with source, os.fdopen(fd, "wb", closefd=False) as output:
                        while True:
                            self.remaining()
                            chunk = source.read(limits["chunk_bytes"])
                            if not chunk:
                                break
                            count += len(chunk)
                            extracted_bytes += len(chunk)
                            require(count <= row["bytes"] and extracted_bytes <= limits["runtime_total_file_bytes"],
                                    "Expanded runtime exceeds its exact bound")
                            output.write(chunk)
                            sha.update(chunk)
                        output.flush()
                        os.fsync(output.fileno())
                finally:
                    os.close(fd)
                require(count == row["bytes"] and sha.hexdigest() == row["sha256"],
                        "Expanded runtime file identity differs")
                target.chmod(0o444 | (item.mode & 0o111))
        require(seen_leaves == leaves and extracted_bytes == total_bytes, "Incomplete extracted runtime closure")
        for target, value in links:
            self.remaining()
            safe_parents(target, self.runtime)
            os.symlink(value, target)
        for name in directories:
            path = self.runtime / safe_relative(name)
            require(path.is_dir() and not path.is_symlink(), "Missing exact runtime directory")
        records, raw_checked, mf_record = self.g.runtime_inventory(self.scope, self.runtime, True)
        require(raw_checked == raw, "Frozen runtime validator read different manifest bytes")
        self.remaining()
        new_bytes(self.out / "receipts/runtime-manifest.original.json", raw, self.out, readonly=True)
        inventory = {"schema": "p196-original18-exact-r95-runtime-materialization-v1",
                     "status": "COMPLETE_PINNED4672_RUNTIME_MATERIALIZED",
                     "original_runtime_artifact_id": rt["artifact_id"],
                     "original_runtime_run_id": rt["run_id"],
                     "original_runtime_source_commit": rt["source_commit"],
                     "archive_record": self.archive_record, "manifest_record": manifest_rec,
                     "tar_record": tar_rec, "zip_member_inventory": zip_member_inventory,
                     "expanded_regular_files": regular, "expanded_regular_bytes": total_bytes,
                     "checker_commit": rt["checker_commit"], "runtime_root": str(self.runtime),
                     "complete_frozen_runtime_validator_executed": True,
                     "runtime_file_fingerprints": records,
                     "host_runtime_provider_request_attempts": self.counts["runtime_archive_endpoint_request_attempts"],
                     "unchanged_child_runtime_provider_requests": 0,
                     "tool_builds": 0, "elan_installations": 0, "mathematical_compilations": 0,
                     "mathematical_replays": 0}
        inventory_record = new_json(self.out / "receipts/runtime-materialization.json", inventory, self.out)
        self.runtime_receipt = {"record": inventory_record, "member": "receipts/runtime-materialization.json",
                                "manifest_record": manifest_rec, "tar_record": tar_rec}
        self.event("EXACT_R95_RUNTIME_MATERIALIZED", receipt=inventory_record, regular_files=4672)
        return inventory

    def bind_child(self):
        require(self.job is not None and self.runtime_receipt is not None and self.archive_record is not None,
                "Runtime/current job evidence is incomplete")
        template_path = self.workspace / self.spec["child"]["binding_template_path"]
        binding, _, _ = read_json(template_path, 65536)
        child_spec, _, _ = read_json(self.workspace / self.spec["child"]["authority_spec_path"], 1024 * 1024)
        artifact = child_spec["parent"]["artifact"]
        review = self.activation["root_input_review"]
        binding.update(state="ROOT_BOUND_FOR_STANDALONE_RUN",
                       source_commit=self.source_receipt["source_commit"],
                       base_commit=self.activation["base_commit"],
                       run_id=self.source_receipt["run_id"], job_id=self.job["job_id"], attempt=1,
                       input_root=str(self.tmp / self.spec["paths"]["child_inputs_directory"]),
                       runtime_root=str(self.runtime), root_input_review=review,
                       input_origin={"kind": "ROOT_VERIFIED_CHILD_CARRIER",
                                     "artifact_id": artifact["id"],
                                     "record_git_blob": self.spec["child"]["reviewed_index"]},
                       whole_current_carrier_custody={
                           "root": str(self.tmp / self.spec["paths"]["child_work_directory"] / "evidence"),
                           "relative_path": "original/original295.zip",
                           "artifact_id": artifact["id"], "bytes": artifact["bytes"],
                           "sha256": artifact["sha256"]})
        binding["child295_intake"].update(enabled=True, root_input_review=review)
        require(binding["historical_compatibility_record"] is None
                and binding["supplier_mode"] == "REGENERATE_FOUR_EXACT_ESTABLISHED_SOURCES",
                "A different supplier route was selected")
        raw = json_bytes(binding)
        rows = {row["path"]: row for row in self.spec["child"]["files"]}
        wrapper = exact_module(self.workspace / self.spec["child"]["wrapper_path"],
                               rows[self.spec["child"]["wrapper_path"]], "original18_host_binding_wrapper")
        wrapper.check_binding(self.g, self.scope, raw, child_spec, self.tmp)
        path = self.workspace / self.spec["child"]["binding_output_path"]
        new_bytes(path, raw, self.workspace, readonly=True)
        record = new_bytes(self.out / "receipts/child-run-binding.original.json", raw, self.out, readonly=True)
        self.remaining()
        ready = {"schema": "p196-original18-host-ready-v1",
                 "status": "EXACT_RUNTIME_AND_CURRENT_JOB_BOUND_CHILD295_NOT_YET_REQUESTED",
                 **{k: self.source_receipt[k] for k in ("repository", "source_commit", "base_commit", "run_id",
                                                        "attempt", "workflow_name", "job_key", "job_name",
                                                        "workflow_path", "branch", "root_input_review")},
                 "job_id": self.job["job_id"], "current_job_metadata": self.job,
                 "runtime_materialization": self.runtime_receipt,
                 "runtime_archive_record": self.archive_record,
                 "child_binding_record": record, "child_binding_path": str(path),
                 "host_acquisition_counts": dict(self.counts),
                 "original295_request_attempts_before_child": 0, "original291_provider_requests": 0,
                 "frozen_child_source_unchanged": True, "native_acceptance_claimed": False,
                 "elapsed_seconds": time.monotonic() - self.started}
        new_json(self.out / "receipts/host-ready.json", ready, self.out)
        self.event("UNCHANGED_CHILD295_READY")
        return ready

    def execute(self):
        token = os.environ.get("GH_TOKEN", "")
        require(token, "The authorized read-only host requests require a token")
        self.job_metadata(token)
        archive = self.acquire_runtime(token)
        self.extract_runtime(archive)
        ready = self.bind_child()
        self.remaining()
        print("ORIGINAL18_HOST_READY " + json.dumps({
            "status": ready["status"], "source_commit": ready["source_commit"],
            "run_id": ready["run_id"], "job_id": ready["job_id"],
            "runtime_original_requests": 1, "original295_requests": 0,
            "original291_requests": 0, "runtime_files": 4672
        }, sort_keys=True, separators=(",", ":")), flush=True)


def record_child_exit(spec, exit_text):
    require(re.fullmatch("[0-9]+", exit_text) is not None and 0 <= int(exit_text) <= 255,
            "Invalid measured child shell status")
    tmp = root_directory(os.environ["RUNNER_TEMP"])
    out = root_directory(str(tmp / spec["paths"]["host_output_directory"]))
    ready, _, ready_rec = read_json(out / "receipts/host-ready.json", spec["limits"]["host_small_bytes"])
    env = current_environment(spec)
    require(ready["source_commit"] == env["source_commit"] and ready["run_id"] == env["run_id"]
            and ready["attempt"] == 1, "Child status belongs to another run")
    streams = {}
    for name in ("child.stdout.bin", "child.stderr.bin"):
        path = out / "logs" / name
        if path.exists() and not path.is_symlink():
            streams[name] = file_record(path, 32 * 1024 * 1024)
    new_json(out / "receipts/child-shell-exit.json", {
        "schema": "p196-original18-host-child-shell-exit-v1",
        "source_commit": env["source_commit"], "run_id": env["run_id"],
        "job_id": ready["job_id"], "attempt": 1, "exit_code": int(exit_text),
        "host_ready_record": ready_rec, "raw_wrapper_streams": streams,
        "exit_zero_alone_is_not_acceptance": True,
        "unchanged_child_wall_limit_seconds": 1800,
    }, out)
    print("ORIGINAL18_CHILD_SHELL_EXIT " + json.dumps({
        "exit_code": int(exit_text), "source_commit": env["source_commit"],
        "run_id": env["run_id"], "job_id": ready["job_id"],
        "raw_wrapper_streams": streams, "exit_zero_alone_is_not_acceptance": True
    }, sort_keys=True, separators=(",", ":")), flush=True)


def collect_host(spec):
    started = time.monotonic()
    tmp = root_directory(os.environ["RUNNER_TEMP"])
    out = tmp / spec["paths"]["host_output_directory"]
    if not out.exists():
        require(not out.is_symlink(), "Redirected host collection root")
        out.mkdir(mode=0o700)
    root_directory(str(out))
    for name in ("original", "metadata", "receipts", "host-source", "logs"):
        path = out / name
        if not path.exists():
            require(not path.is_symlink(), "Redirected collection directory")
            path.mkdir(mode=0o700)
        root_directory(str(path))
    binding_path = out / "artifact-bindings.json"
    require(not binding_path.exists() and not binding_path.is_symlink(), "Host collection is single-use")
    errors = []
    records, unverified = {}, {}
    counts = None
    count_record = None
    child_count = None
    child_count_known = False
    child_collection = None
    child_collection_record = None
    child_acceptance = None
    child_acceptance_record = None
    runtime_complete = False
    child_complete = False
    child_moved = False
    fallback = False
    total_bytes = 0
    nonarchive_bytes = 0
    complete = True

    def remaining():
        require(time.monotonic() - started < spec["limits"]["host_collection_wall_seconds"],
                "Host collection wall deadline exhausted")

    # Measure the small durable request counters before hashing either original ZIP.
    try:
        candidates = sorted((out / "receipts").glob("acquisition-event-*.json"))
        require(len(candidates) <= 64, "Unbounded acquisition event list")
        if candidates:
            event, raw, rec = read_json(candidates[-1], 65536)
            fields = ("current_job_metadata_request_attempts",
                      "runtime_archive_endpoint_request_attempts",
                      "runtime_object_storage_transfer_attempts")
            require(event["schema"] == "p196-original18-host-acquisition-event-v1"
                    and event["source_commit"] == os.environ.get("GITHUB_SHA")
                    and str(event["run_id"]) == os.environ.get("GITHUB_RUN_ID")
                    and event["attempt"] == 1, "Counter belongs to another attempt")
            require(all(type(event[name]) is int and event[name] in (0, 1) for name in fields)
                    and event["runtime_object_storage_transfer_attempts"] <=
                        event["runtime_archive_endpoint_request_attempts"],
                    "Invalid measured host request counts")
            counts = {name: event[name] for name in fields}
            count_record = {"member": candidates[-1].relative_to(out).as_posix(), "record": rec}
            new_bytes(out / "receipts/host-acquisition-accounting.original.json", raw, out)
    except BaseException as error:
        errors.append({"phase": "early-host-request-accounting", **failure_record(error)})

    child_original = tmp / spec["paths"]["child_work_directory"]
    child_destination = out / spec["paths"]["child_final_directory"]
    # The complete child directory moves once, before any large integrity read.
    # Its files are not copied, hardlinked, rewritten or substituted.
    try:
        if child_original.exists() or child_original.is_symlink():
            root_directory(str(child_original))
            require(not child_destination.exists() and not child_destination.is_symlink(),
                    "A second child custody directory already exists")
            require(child_original.stat().st_dev == out.stat().st_dev,
                    "Atomic child custody move crosses a filesystem")
            child_original.rename(child_destination)
            child_moved = True
        elif child_destination.exists() or child_destination.is_symlink():
            raise RuntimeError("Unexpected prior relocated child directory")
    except BaseException as error:
        fallback = child_original.exists()
        errors.append({"phase": "atomic-child-custody-relocation", **failure_record(error)})

    # Read the child's existing measurement; absence is unknown, never invented zero.
    try:
        if child_moved:
            candidate = child_destination / "artifact-bindings.json"
            if candidate.exists():
                child_collection, _, child_collection_record = read_json(candidate, 8 * 1024 * 1024)
                require(child_collection["schema"] == "p196-original18-child295-whole-custody-collection-v1"
                        and child_collection["source_commit"] == os.environ.get("GITHUB_SHA")
                        and str(child_collection["run_id"]) == os.environ.get("GITHUB_RUN_ID")
                        and str(child_collection["attempt"]) == "1",
                        "Child collection belongs to another run")
                known = child_collection["request_count_known"]
                measured = child_collection["original295_request_count"]
                require(type(known) is bool and
                        ((known and type(measured) is int and measured in (0, 1))
                         or (not known and measured is None)), "Invalid child request measurement")
                child_count_known, child_count = known, measured
    except BaseException as error:
        errors.append({"phase": "early-child-request-accounting", **failure_record(error)})

    runtime_name = spec["paths"]["runtime_archive"]
    runtime_partial = spec["paths"]["runtime_partial"]
    child_name = spec["paths"]["child_final_directory"] + "/evidence/original/original295.zip"
    child_partial = spec["paths"]["child_final_directory"] + "/evidence/original/UNVERIFIED-original295.zip"
    archive_limits = {
        runtime_name: spec["runtime"]["zip_max_bytes"],
        runtime_partial: spec["runtime"]["zip_max_bytes"],
        child_name: spec["child"]["original295_bytes"],
        child_partial: spec["child"]["original295_bytes"],
    }
    relocation = {
        "schema": "p196-original18-host-child-custody-relocation-v1",
        "execution_child_root": str(child_original),
        "retained_child_root": str(child_destination) if child_moved else None,
        "artifact_child_prefix": spec["paths"]["child_final_directory"] if child_moved else None,
        "same_filesystem_directory_rename_completed": child_moved,
        "fallback_child_upload_required": fallback,
        "historical_absolute_receipt_paths_not_rewritten": True,
        "product_bytes_inode_stats_and_link_counts_not_rewritten": True,
        "duplicate_child_archive_copy_attempted": False,
        "runtime_extraction_root": str(tmp / spec["paths"]["runtime_directory"]),
        "runtime_original_retained_member": runtime_name,
        "extracted_runtime_tool_files_not_rebuilt": True,
    }
    new_json(out / "receipts/custody-relocation.json", relocation, out)

    try:
        for directory, dirs, names in os.walk(out, followlinks=False):
            remaining()
            for name in list(dirs):
                path = Path(directory) / name
                require(path.is_dir() and not path.is_symlink(), "Unexpected collected directory or symlink")
            for name in sorted(names):
                remaining()
                path = Path(directory) / name
                member = path.relative_to(out).as_posix()
                safe_relative(member)
                require(member != "artifact-bindings.json"
                        and len(records) + len(unverified) < spec["limits"]["host_collection_max_files"],
                        "Host collection file bound exceeded")
                try:
                    maximum = archive_limits.get(member, spec["limits"]["host_nonarchive_max_bytes"])
                    rec = file_record(path, maximum, tick=remaining)
                    total_bytes += rec["bytes"]
                    if member not in archive_limits:
                        nonarchive_bytes += rec["bytes"]
                    require(total_bytes <= spec["limits"]["host_collection_max_total_bytes"]
                            and nonarchive_bytes <= spec["limits"]["host_nonarchive_max_bytes"],
                            "Host evidence aggregate bound exceeded")
                    records[member] = rec
                except BaseException as error:
                    complete = False
                    st = path.lstat()
                    unverified[member] = {"observed_bytes": st.st_size,
                                          "reason": failure_record(error),
                                          "bytes_retained_in_output": True}
    except BaseException as error:
        complete = False
        errors.append({"phase": "whole-host-custody-inventory", **failure_record(error)})

    try:
        if runtime_name in records:
            rec = records[runtime_name]
            runtime_complete = (rec["sha256"] == spec["runtime"]["zip_sha256"]
                                and 0 < rec["bytes"] <= spec["runtime"]["zip_max_bytes"])
            require(runtime_complete and runtime_partial not in records,
                    "Complete runtime custody identity or uniqueness differs")
        if child_name in records:
            rec = records[child_name]
            child_complete = (rec["sha256"] == spec["child"]["original295_sha256"]
                              and rec["bytes"] == spec["child"]["original295_bytes"])
            require(child_complete and child_partial not in records,
                    "Complete child295 custody identity or uniqueness differs")
        if child_collection is not None:
            child_files = child_collection["files"]
            require(type(child_files) is dict and child_collection["copied_files"] == len(child_files),
                    "Malformed child collection file map")
            prefix = spec["paths"]["child_final_directory"] + "/"
            require(all(prefix + name in records and records[prefix + name] == rec
                        for name, rec in child_files.items()), "A retained child file changed after collection")
            expected_child_paths = set(child_files) | set(child_collection["unverified_diagnostic_files"]) | {"artifact-bindings.json"}
            observed_child_paths = {name[len(prefix):] for name in set(records) | set(unverified)
                                    if name.startswith(prefix)}
            require(observed_child_paths == expected_child_paths, "Relocated child closure differs")
        acceptance_path = child_destination / "evidence/child295-acceptance.json"
        if child_moved and acceptance_path.exists():
            child_acceptance, _, child_acceptance_record = read_json(acceptance_path, 8 * 1024 * 1024)
            ready, _, ready_rec = read_json(out / "receipts/host-ready.json", 8 * 1024 * 1024)
            status, _, status_rec = read_json(out / "receipts/child-shell-exit.json", 65536)
            require(child_acceptance["schema"] == "p196-original18-child295-scoped-acceptance-v1"
                    and child_acceptance["status"] ==
                        "SIX_NEW_STANDALONE_MODULES_EIGHT_FULL_ENDPOINTS_WITH_WHOLE295_PRESERVED",
                    "Wrong observed child acceptance schema")
            for key in ("source_commit", "base_commit", "run_id", "job_id", "attempt"):
                require(child_acceptance[key] == ready[key], "Child acceptance current identity differs")
            require(status["exit_code"] == 0 and status["source_commit"] == ready["source_commit"]
                    and status["run_id"] == ready["run_id"] and status["job_id"] == ready["job_id"],
                    "Child acceptance lacks its measured successful shell exit")
            require(child_acceptance["new_standalone_modules"] == child_acceptance["new_same_object_replays"] == 6
                    and child_acceptance["new_full_endpoints"] == 8
                    and child_acceptance["new_explicit_arguments"] == 110
                    and child_acceptance["retained_current_products"] == 322
                    and child_acceptance["retained_current_module_descriptors"] == 46
                    and child_acceptance["infrastructure_source_regenerations"] == 4
                    and child_acceptance["infrastructure_new_mathematical_credit"] == 0
                    and child_acceptance["canonical_ledger_entries_added"] == 0,
                    "Observed child scope differs")
            require(runtime_complete and child_complete and child_count_known and child_count == 1
                    and counts == {"current_job_metadata_request_attempts": 1,
                                   "runtime_archive_endpoint_request_attempts": 1,
                                   "runtime_object_storage_transfer_attempts": 1}
                    and child_collection is not None
                    and child_collection["status"] == "COMPLETE_CUSTODY_INVENTORY"
                    and child_collection["custody_errors"] == []
                    and child_collection["whole_original295_identity_verified"] is True,
                    "Observed child success lacks complete whole-archive custody")
    except BaseException as error:
        errors.append({"phase": "observed-receipt-and-custody-join", **failure_record(error)})
    if time.monotonic() - started >= spec["limits"]["host_collection_wall_seconds"]:
        complete = False
        errors.append({"phase": "final-deadline", "message": "Collection exceeded its reviewed deadline"})
    result = {
        "schema": "p196-original18-r95-child295-complete-host-custody-v1",
        "status": "COMPLETE_CUSTODY_INVENTORY" if complete and not errors and not fallback else
                  "PARTIAL_DIAGNOSTIC_CUSTODY_INVENTORY",
        "repository": spec["repository"], "source_commit": os.environ.get("GITHUB_SHA"),
        "run_id": os.environ.get("GITHUB_RUN_ID"), "attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "workflow_name": spec["workflow"]["name"], "job_name": spec["workflow"]["job_name"],
        "host_spec_git_blob": SPEC_GIT,
        "host_acquisition_counts": counts, "host_acquisition_counts_known": counts is not None,
        "host_acquisition_counter_observation": count_record,
        "original_runtime_artifact_id": spec["runtime"]["artifact_id"],
        "runtime_original_archive_member": runtime_name if runtime_complete else None,
        "runtime_original_record": records.get(runtime_name),
        "runtime_original_identity_verified": runtime_complete,
        "runtime_unverified_partial_member": runtime_partial if runtime_partial in set(records) | set(unverified) else None,
        "child295_original_artifact_id": spec["child"]["original295_artifact_id"],
        "child295_request_count": child_count, "child295_request_count_known": child_count_known,
        "child295_original_archive_member": child_name if child_complete else None,
        "child295_original_record": records.get(child_name), "child295_original_identity_verified": child_complete,
        "child295_unverified_partial_member": child_partial if child_partial in set(records) | set(unverified) else None,
        "original291_provider_requests": 0, "child_runtime_provider_requests": 0,
        "whole_nested_original291_and_older_remain_inside295": child_complete,
        "raw_child_collection_record": child_collection_record,
        "observed_child_acceptance_record": child_acceptance_record,
        "observed_child_acceptance_present": child_acceptance is not None,
        "child_directory_relocated_once": child_moved, "fallback_child_upload_required": fallback,
        "files": records, "copied_files": len(records), "unverified_diagnostic_files": unverified,
        "inventory_complete": complete, "custody_errors": errors,
        "native_acceptance_claimed_by_collector": False, "original_acquisitions_by_collector": 0,
        "native_processes_by_collector": 0, "runtime_tool_builds": 0,
        "collection_elapsed_seconds": time.monotonic() - started,
        "wall_limit_seconds": spec["limits"]["host_collection_wall_seconds"],
    }
    binding_record = new_json(binding_path, result, out)
    print("ORIGINAL18_HOST_COLLECTION " + json.dumps({
        "status": result["status"], "binding_record": binding_record,
        "files": len(records), "unverified_files": len(unverified),
        "host_acquisition_counts": counts, "child295_request_count": child_count,
        "child295_request_count_known": child_count_known,
        "runtime_identity_verified": runtime_complete, "child295_identity_verified": child_complete,
        "child_fallback_upload_required": fallback, "native_acceptance_claimed": False,
        "custody_errors": errors}, sort_keys=True, separators=(",", ":")), flush=True)
    if errors or not complete or fallback:
        raise SystemExit(1)


def main():
    require(len(sys.argv) >= 2, "A reviewed host entry is required")
    spec, raw, _ = load_spec()
    command = sys.argv[1]
    if command == "preflight":
        require(len(sys.argv) == 2, "Unexpected source-gate arguments")
        _, _, _, receipt, _, _ = source_preflight(spec, raw)
        print("ORIGINAL18_HOST_PREFLIGHT " + json.dumps({
            "status": receipt["status"], "source_commit": receipt["source_commit"],
            "base_commit": receipt["base_commit"], "child_files": len(receipt["frozen_child_files"]),
            "activation_paths": 2, "original_requests": 0, "native_processes": 0
        }, sort_keys=True, separators=(",", ":")), flush=True)
    elif command == "prepare":
        require(len(sys.argv) == 2, "Unexpected bootstrap arguments")
        context = source_preflight(spec, raw)
        bootstrap = RuntimeBootstrap(spec, raw, *context)
        previous = {sig: signal.getsignal(sig) for sig in (signal.SIGTERM, signal.SIGINT)}
        def interrupted(signum, frame):
            raise RuntimeError("Runtime bootstrap interrupted by signal " + str(signum))
        for sig in previous:
            signal.signal(sig, interrupted)
        try:
            bootstrap.execute()
        except BaseException as error:
            for sig in previous:
                signal.signal(sig, signal.SIG_IGN)
            new_json(bootstrap.out / "receipts/host-bootstrap-failure.json", {
                "schema": "p196-original18-host-bootstrap-failure-v1",
                "status": "FAILED_NO_CHILD_ACTIVATION", "failure": failure_record(error),
                "source_commit": context[3]["source_commit"], "run_id": context[3]["run_id"],
                "attempt": 1, "measured_host_counts": dict(bootstrap.counts),
                "original295_requests": 0, "original291_requests": 0,
                "all_acquired_bytes_already_in_output": True,
                "elapsed_seconds": time.monotonic() - bootstrap.started,
            }, bootstrap.out)
            raise SystemExit(1)
        finally:
            for sig, old in previous.items():
                signal.signal(sig, old)
    elif command == "record-child-exit":
        require(len(sys.argv) == 3, "Measured shell status is required")
        record_child_exit(spec, sys.argv[2])
    elif command == "collect":
        require(len(sys.argv) == 2, "Unexpected collection arguments")
        collect_host(spec)
    else:
        raise RuntimeError("Unknown host entry")


if __name__ == "__main__":
    main()

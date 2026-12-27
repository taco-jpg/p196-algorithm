#!/usr/bin/env python3
"""Data-only original302 diagnostic transport. No Lean, replay, or old-original acquisition."""
from pathlib import Path, PurePosixPath
import ast
import base64
import hashlib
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
SPEC_GIT = "301ee6f60887bc0e235d3e2f8d2f08fb95970791"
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
    spec, raw, rec = read_json(HERE / "transport-spec.json", 1024 * 1024)
    require(rec["computed_git_blob"] == SPEC_GIT
            and spec["schema"] == "p196-original302-diagnostic-transport-spec-v1"
            and spec["repository"] == REPOSITORY, "Wrong exact transport specification")
    return spec, raw


def source_preflight(spec, raw):
    workspace = root_directory(os.environ["GITHUB_WORKSPACE"])
    tmp = root_directory(os.environ["RUNNER_TEMP"])
    w = spec["workflow"]
    require(HERE == workspace / safe_relative(w["packet_directory"]), "Wrong packet directory")
    env = current_environment(spec)
    activation, _, arec = read_json(workspace / w["activation_path"], 65536)
    required = {"schema", "state", "repository", "branch", "workflow_name", "job_key",
                "job_name", "workflow_path", "workflow_git_blob", "spec_git_blob",
                "controller_git_blob", "original302_artifact_id", "base_commit",
                "root_source_review", "fresh_room_clearance", "prior_failed_request_git",
                "prior_connector_requests", "current_direct_request_limit"}
    require(set(activation) == required
            and activation["schema"] == "p196-original302-diagnostic-activation-v1"
            and activation["state"] == "ROOT_BOUND_FOR_ONE_DIRECT302_DIAGNOSTIC_REQUEST",
            "Inactive or malformed diagnostic activation")
    for k in ("base_commit", "root_source_review", "fresh_room_clearance"):
        require(type(activation[k]) is str and re.fullmatch("[0-9a-f]{40}", activation[k]),
                "Missing Root source review, clean base, or fresh room clearance")
    values = {"repository": REPOSITORY, "branch": spec["branch"], "workflow_name": w["name"],
              "job_key": w["job_key"], "job_name": w["job_name"], "workflow_path": w["active_path"],
              "spec_git_blob": SPEC_GIT, "original302_artifact_id": spec["original"]["artifact"]["id"],
              "prior_failed_request_git": spec["lineage"]["prior_failure"]["computed_git_blob"],
              "prior_connector_requests": 1, "current_direct_request_limit": 1}
    require(all(activation[k] == v for k, v in values.items()), "Activation scope differs")
    self_rec, self_raw = file_record(HERE / "diagnostic_transport.py", 256 * 1024, True)
    require(activation["controller_git_blob"] == self_rec["computed_git_blob"], "Wrong controller pin")
    ast.parse(self_raw.decode("utf-8"), filename="diagnostic_transport.py")
    irec, inactive = file_record(workspace / w["inactive_path"], 256 * 1024, True)
    crec, active = file_record(workspace / w["active_path"], 256 * 1024, True)
    require(inactive == active and irec == crec
            and activation["workflow_git_blob"] == crec["computed_git_blob"], "Wrong active workflow")
    require(git(workspace, ["rev-list", "--parents", "-n", "1", "HEAD"]).decode().strip().split()
            == [env["source_commit"], activation["base_commit"]], "Wrong sole clean parent")
    changes = git(workspace, ["diff", "--name-status", "-z", activation["base_commit"],
                              env["source_commit"]]).decode("utf-8").split("\0")
    require(changes[-1] == "" and len(changes) == 5, "Activation must change exactly two paths")
    changed = {changes[j+1]: changes[j] for j in (0, 2)}
    require(changed == {w["active_path"]: "A", w["activation_path"]: "M"}, "Wrong activation delta")
    require(git(workspace, ["status", "--porcelain=v1", "--untracked-files=all"]) == b"",
            "Dirty checkout before any request")
    template = dict(activation)
    template.update(state="INACTIVE_SOURCE_ONLY", base_commit=None,
                    root_source_review=None, fresh_room_clearance=None)
    require(json.loads(git(workspace, ["show", activation["base_commit"] + ":" +
                                      w["activation_path"]]).decode()) == template,
            "Clean base lacks the exact inactive binding")
    for name, rec in ((w["controller_path"], self_rec), (w["spec_path"], identity(raw)),
                      (w["inactive_path"], irec)):
        before = git(workspace, ["show", activation["base_commit"] + ":" + name])
        require(identity(before) == rec, "Reviewed source changed after clean base")
    out = tmp / spec["paths"]["output_directory"]
    require(not out.exists() and not out.is_symlink(), "Owned diagnostic output already exists")
    env.update(base_commit=activation["base_commit"],
               root_source_review=activation["root_source_review"],
               fresh_room_clearance=activation["fresh_room_clearance"])
    receipt = {"schema": "p196-original302-diagnostic-source-gate-v1",
               "status": "EXACT_SOURCE_GATE_PASSED", **env, "activation_record": arec,
               "controller_record": self_rec, "spec_record": identity(raw),
               "workflow_record": crec, "changed_paths": changed,
               "prior_connector_requests": 1, "current_direct_requests_before_gate": 0,
               "native_processes": 0}
    return workspace, tmp, receipt


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, new_url):
        return None


class DiagnosticTransport:
    def __init__(self, spec, raw, workspace, tmp, source):
        self.spec, self.raw, self.workspace, self.source = spec, raw, workspace, source
        self.started = time.monotonic()
        self.out = tmp / spec["paths"]["output_directory"]
        self.out.mkdir(mode=0o700)
        for name in ("original", "metadata", "receipts", "source", spec["paths"]["materialized"]):
            (self.out / name).mkdir(mode=0o700)
        self.counts = {"current_job_metadata_requests": 0,
                       "original302_archive_endpoint_requests": 0,
                       "original302_storage_transfers": 0}
        self.event_number = 0
        self.archive_record = None
        self.original_files = {}
        self.job_id = None
        self.status = "STARTED_NO_DIAGNOSTIC_ACCEPTANCE"
        self.export_record = None
        new_json(self.out / "receipts/source-preflight.json", source, self.out)
        for key in ("controller_path", "spec_path", "inactive_path", "activation_path", "active_path"):
            path = spec["workflow"][key]
            _, body = file_record(workspace / path, 1024 * 1024, True)
            new_bytes(self.out / "source" / path.replace("/", "__"), body, self.out, readonly=True)
        self.event("READY_WITH_ZERO_CURRENT_REQUESTS")

    def remaining(self):
        left = self.spec["limits"]["transport_wall_seconds"] - (time.monotonic() - self.started)
        require(left > 0, "Diagnostic transport wall budget exhausted")
        return left

    def event(self, state):
        self.event_number += 1
        new_json(self.out / ("receipts/request-event-" + str(self.event_number).zfill(3) + ".json"),
                 {**self.source, "schema": "p196-original302-diagnostic-request-event-v1",
                  "event": self.event_number, "state": state, **self.counts,
                  "prior_connector_requests": 1,
                  "prior_failure_git": self.spec["lineage"]["prior_failure"]["computed_git_blob"],
                  "combined302_requests": 1 + self.counts["original302_archive_endpoint_requests"],
                  "old_runtime_295_291_requests": 0, "native_processes": 0}, self.out)

    def auth_headers(self, token):
        return {"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
                "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "p196-original302-diagnostic"}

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
                 {**self.source, "schema": "p196-original302-current-job-binding-v1",
                  "job_id": self.job_id, "raw_metadata_record": rec}, self.out)
        self.event("CURRENT_JOB_AUTHENTICATED")

    def response302(self, token):
        require(self.job_id is not None, "Current job must be bound before original acquisition")
        require(self.counts["original302_archive_endpoint_requests"] == 0, "Original302 already requested")
        url = "https://api.github.com/repos/" + REPOSITORY + "/actions/artifacts/" + \
              str(self.spec["original"]["artifact"]["id"]) + "/zip"
        self.counts["original302_archive_endpoint_requests"] = 1
        self.event("ORIGINAL302_DIRECT_REQUEST_STARTED")
        location = None
        try:
            response = urllib.request.build_opener(NoRedirect()).open(
                urllib.request.Request(url, headers=self.auth_headers(token)),
                timeout=min(self.spec["limits"]["http_seconds"], self.remaining()))
        except urllib.error.HTTPError as error:
            try:
                require(error.code == 302, "Original302 endpoint did not return one exact redirect")
                location = error.headers.get("Location")
            finally:
                error.close()
        else:
            response.close()
            raise RuntimeError("Original302 endpoint unexpectedly returned a direct body")
        require(type(location) is str, "Missing original302 redirect")
        parts = urllib.parse.urlsplit(location)
        require(parts.scheme == "https" and parts.hostname is not None
                and parts.username is None and parts.password is None and parts.port in (None, 443)
                and (parts.hostname.endswith(".blob.core.windows.net")
                     or parts.hostname.endswith(".githubusercontent.com")
                     or parts.hostname.endswith(".amazonaws.com")), "Unsafe storage redirect")
        self.counts["original302_storage_transfers"] = 1
        self.event("ORIGINAL302_STORAGE_TRANSFER_STARTED")
        # Neither the signed URL nor the bearer token is recorded; storage gets no bearer.
        response = urllib.request.build_opener(NoRedirect()).open(
            urllib.request.Request(location, headers={"User-Agent": "p196-original302-diagnostic"}),
            timeout=min(self.spec["limits"]["http_seconds"], self.remaining()))
        if response.status != 200:
            response.close()
            raise RuntimeError("Original302 storage transfer failed")
        return response

    def acquire(self, token):
        art = self.spec["original"]["artifact"]
        partial = self.out / self.spec["paths"]["partial"]
        final = self.out / self.spec["paths"]["archive"]
        require(not partial.exists() and not final.exists(), "Prior original302 custody exists")
        fd = os.open(partial, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        response = None
        total = 0
        digest = hashlib.sha256()
        begin = time.monotonic()
        try:
            response = self.response302(token)
            length = response.headers.get("Content-Length")
            require(length is None or (re.fullmatch("[0-9]+", length) and int(length) == art["bytes"]),
                    "Wrong original302 Content-Length")
            with os.fdopen(fd, "wb", closefd=False) as out:
                while True:
                    self.remaining()
                    require(time.monotonic() - begin < self.spec["limits"]["download_wall_seconds"],
                            "Original302 download deadline")
                    block = response.read(self.spec["limits"]["chunk_bytes"])
                    if not block:
                        break
                    total += len(block)
                    require(total <= art["bytes"], "Original302 exceeds exact bytes")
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
                and self.archive_record["sha256"] == art["sha256"], "Original302 changed after transfer")
        self.event("WHOLE_ORIGINAL302_AUTHENTICATED")
        return final

    def authenticate_archive(self, path):
        spec, p, lim = self.spec, self.spec["original"], self.spec["limits"]
        stamp = fingerprint(path.lstat())
        materialized = self.out / spec["paths"]["materialized"]
        with zipfile.ZipFile(path, "r") as archive:
            infos = archive.infolist()
            require(len(infos) <= lim["original_zip_entries"], "Too many original ZIP entries")
            members, all_names = {}, set()
            for info in infos:
                self.remaining()
                require(not info.flag_bits & 1, "Encrypted original ZIP entry")
                name = info.filename[:-1] if info.is_dir() else info.filename
                safe_relative(name)
                require(name not in all_names, "Duplicate or file/directory-colliding ZIP path")
                all_names.add(name)
                mode = stat.S_IFMT(info.external_attr >> 16)
                require(mode in ((0, stat.S_IFDIR) if info.is_dir() else (0, stat.S_IFREG)),
                        "Nonregular or symlink ZIP entry")
                if not info.is_dir():
                    require(0 <= info.file_size <= lim["original_uncompressed_bytes"], "Unbounded ZIP member")
                    members[name] = info
            require(len(members) == p["binding"]["regular_files"]
                    and p["binding"]["member"] in members, "Wrong complete original member count")
            info = members[p["binding"]["member"]]
            require(info.file_size == p["binding"]["bytes"], "Wrong original binding size")
            raw = archive.read(info)
            expected_record(identity(raw), p["binding"], "original host binding")
            binding = json.loads(raw.decode("utf-8", errors="strict"))
            require(binding["schema"] == p["binding"]["schema"]
                    and binding["status"] == "COMPLETE_CUSTODY_INVENTORY"
                    and binding["repository"] == REPOSITORY
                    and binding["source_commit"] == p["source_commit"]
                    and str(binding["run_id"]) == str(p["run_id"])
                    and str(binding["attempt"]) == "1"
                    and binding["workflow_name"] == p["workflow_name"]
                    and binding["job_name"] == p["job_name"]
                    and binding["host_spec_git_blob"] == p["host_spec_git"], "Wrong original source binding")
            require(binding["inventory_complete"] is True and binding["custody_errors"] == []
                    and binding["unverified_diagnostic_files"] == {}
                    and binding["copied_files"] == len(binding["files"]) == p["binding"]["payload_files"]
                    and set(members) == set(binding["files"]) | {p["binding"]["member"]},
                    "Original whole custody or member closure differs")
            require(binding["runtime_original_identity_verified"] is True
                    and binding["child295_original_identity_verified"] is True
                    and binding["child_directory_relocated_once"] is True
                    and binding["fallback_child_upload_required"] is False
                    and binding["observed_child_acceptance_present"] is False
                    and binding["native_acceptance_claimed_by_collector"] is False
                    and binding["original291_provider_requests"] == 0,
                    "Original failed-attempt custody boundary differs")
            require(binding["runtime_original_archive_member"] == "original/runtime17786433755.zip"
                    and binding["child295_original_archive_member"] ==
                        "child/evidence/original/original295.zip", "Wrong nested archive routes")
            new_bytes(materialized / p["binding"]["member"], raw, self.out, readonly=True)
            self.original_files[p["binding"]["member"]] = identity(raw)
            total = 0
            small_total = 0
            for name, expected in sorted(binding["files"].items()):
                self.remaining()
                info = members[name]
                require(type(expected["bytes"]) is int and info.file_size == expected["bytes"],
                        "Original member size disagrees with binding")
                total += info.file_size
                require(total <= lim["original_uncompressed_bytes"], "Original expansion bound exceeded")
                nested = name in p["nested_archives"]
                if nested:
                    fixed = p["nested_archives"][name]
                    require(expected["sha256"] == fixed["sha256"]
                            and ("bytes" not in fixed or expected["bytes"] == fixed["bytes"])
                            and expected["bytes"] <= fixed.get("max_bytes", expected["bytes"]),
                            "Retained nested original identity differs")
                else:
                    small_total += info.file_size
                    require(info.file_size <= lim["individual_nonarchive_bytes"]
                            and small_total <= lim["nonarchive_materialized_bytes"],
                            "Original diagnostic materialization bound exceeded")
                dest = None
                output = None
                if not nested:
                    dest = safe_parents(materialized / safe_relative(name), self.out, create=True)
                    output = os.fdopen(os.open(dest, os.O_WRONLY | os.O_CREAT | os.O_EXCL |
                                               os.O_NOFOLLOW, 0o600), "wb")
                sha = hashlib.sha256()
                git_hash = hashlib.sha1(("blob " + str(info.file_size) + "\0").encode("ascii"))
                count = 0
                try:
                    with archive.open(info, "r") as source:
                        while True:
                            self.remaining()
                            block = source.read(lim["chunk_bytes"])
                            if not block:
                                break
                            count += len(block)
                            require(count <= info.file_size, "Expanded member exceeded declared bytes")
                            sha.update(block)
                            git_hash.update(block)
                            if output is not None:
                                output.write(block)
                    if output is not None:
                        output.flush()
                        os.fsync(output.fileno())
                finally:
                    if output is not None:
                        output.close()
                actual = {"bytes": count, "sha256": sha.hexdigest(),
                          "computed_git_blob": git_hash.hexdigest()}
                expected_record(actual, expected, name)
                if dest is not None:
                    dest.chmod(0o444)
                self.original_files[name] = actual
            require(fingerprint(path.lstat()) == stamp, "Whole original ZIP changed during validation")
        self.binding = binding
        new_json(self.out / "receipts/original302-member-validation.json", {
            "schema": "p196-original302-raw-member-validation-v1",
            "status": "ALL204_ORIGINAL_FILES_AUTHENTICATED", "original": p["artifact"],
            "whole_zip_record": self.archive_record, "binding_record": identity(raw),
            "all_original_files": self.original_files, "regular_files": len(self.original_files),
            "materialized_files": len(self.original_files) - len(p["nested_archives"]),
            "nested_archives_retained_without_duplicate_copy": p["nested_archives"],
            "every_original_byte_retained_in_whole_zip": True, "native_acceptance": False}, self.out)

    def original_json(self, name):
        require(name in self.original_files, "Missing authenticated original JSON: " + name)
        path = self.out / self.spec["paths"]["materialized"] / safe_relative(name)
        data, _, rec = read_json(path, self.spec["limits"]["small_json_bytes"])
        expected_record(rec, self.original_files[name], name)
        return data

    @staticmethod
    def byte_pin(rec):
        return {"bytes": rec["bytes"], "sha256": rec["sha256"],
                "computed_git_blob": rec.get("computed_git_blob", rec.get("git_blob"))}

    def fixed_raw_members(self):
        # These routes come only from the frozen spec, before semantic receipt joins.
        p = self.spec["original"]
        required = set(self.spec["export"]["required_fixed"])
        required.update(p["context_texts"])
        required.update(p["wrapper_streams"])
        for row in p["stage_rows"]:
            name, directory = row["name"], row["process_directory"]
            required.update([row["member"], "child/evidence/stage-inputs/" + name + ".json",
                             directory + "/started.json", directory + "/process-result.json",
                             directory + "/stdout.bin", directory + "/stderr.bin"])
        for tail in ("started.json", "process-result.json", "stdout.bin", "stderr.bin"):
            required.add("child/evidence/stages/compiler-before-native/" + tail)
        return required

    def diagnostic_members(self):
        p = self.spec["original"]
        mandatory = set(self.spec["export"]["required_fixed"])
        mandatory.update(p["context_texts"])
        mandatory.update(p["wrapper_streams"])
        for name, expected in {**p["context_texts"], **p["wrapper_streams"]}.items():
            require(name in self.original_files, "Missing original source/audit/wrapper member")
            expected_record(self.original_files[name], expected, name)
        expected_record(self.original_files[p["attempt"]["member"]], p["attempt"], "original attempt")
        attempt = self.original_json(p["attempt"]["member"])
        require(attempt["schema"] == p["attempt"]["schema"] and attempt["status"] == p["attempt"]["status"]
                and attempt["last_started_stage"] == "12-compile"
                and attempt["canonical_ledger_written"] is False
                and attempt["partial_objects_are_not_acceptance"] is True
                and len(attempt["completed_stage_records"]) == 12, "Wrong exact original attempt")
        stage_summary = []
        for expected, desc in zip(p["stage_rows"], attempt["completed_stage_records"]):
            name, directory = expected["name"], expected["process_directory"]
            require(all(desc[k] == expected[k] for k in ("name", "module", "kind", "classification", "status"))
                    and self.byte_pin(desc["record"]) == expected["record"], "Wrong original stage descriptor")
            expected_record(self.original_files[expected["member"]], expected["record"], name)
            stage = self.original_json(expected["member"])
            process = self.original_json(directory + "/process-result.json")
            started = self.original_json(directory + "/started.json")
            require(stage["schema"] == "p196-original18-native-stage-v1"
                    and all(stage[k] == expected[k] for k in ("module", "kind", "classification", "status")),
                    "Wrong original native stage receipt")
            require(process["schema"] == "p196-original18-owned-stage-result-v1"
                    and process["name"] == name and process["source_commit"] == p["source_commit"]
                    and process["command"] == stage["command"]
                    and started["schema"] == "p196-original18-owned-stage-start-v1"
                    and started["status"] == "STARTED"
                    and all(process[k] == v for k, v in started.items() if k not in ("schema", "status")),
                    "Original process/start/command join differs")
            require(stage["process"] == process or
                    (name == "12-compile" and stage["status"] == "FAILED" and stage["process"] is None),
                    "Unexpected original outer process relationship")
            for stream in ("stdout", "stderr"):
                member = directory + "/" + stream + ".bin"
                require(member in self.original_files and process[stream] is not None,
                        "Missing actual original raw process stream")
                expected_record(self.original_files[member], self.byte_pin(process[stream]), member)
            mandatory.update([expected["member"], "child/evidence/stage-inputs/" + name + ".json",
                              directory + "/started.json", directory + "/process-result.json",
                              directory + "/stdout.bin", directory + "/stderr.bin"])
            stage_summary.append({"name": name, "native_status": stage["status"],
                                  "process_status": process["status"], "returncode": process["returncode"],
                                  "outer_process_is_null": stage["process"] is None,
                                  "raw_process_record": self.original_files[directory + "/process-result.json"]})
        for tail in ("started.json", "process-result.json", "stdout.bin", "stderr.bin"):
            mandatory.add("child/evidence/stages/compiler-before-native/" + tail)
        require(mandatory <= set(self.original_files), "Required diagnostic or custody original is absent")
        new_json(self.out / "receipts/diagnostic-joins.json", {
            "schema": "p196-original302-diagnostic-joins-v1",
            "status": "RAW_RECEIPT_STREAM_SOURCE_JOINS_VALIDATED",
            "stages": stage_summary, "required_members": sorted(mandatory),
            "stage12_failure_text_inferred": False, "native_processes": 0,
            "native_acceptance": False}, self.out)
        return mandatory

    def encode_member(self, name):
        record = self.original_files[name]
        require(record["bytes"] <= self.spec["limits"]["raw_file_bytes"], "Raw export file bound")
        path = self.out / self.spec["paths"]["materialized"] / safe_relative(name)
        rec, raw = file_record(path, self.spec["limits"]["raw_file_bytes"], True, self.remaining)
        expected_record(rec, record, name)
        width = self.spec["limits"]["raw_chunk_bytes"]
        parts = max(1, (len(raw) + width - 1) // width)
        output = []
        for part in range(parts):
            self.remaining()
            offset = part * width
            block = raw[offset:offset + width]
            row = {"schema": "p196-original302-diagnostic-raw-chunk-v1", "member": name,
                   "part": part + 1, "parts": parts, "offset": offset,
                   "whole_record": record, "chunk_record": identity(block),
                   "base64": base64.b64encode(block).decode("ascii")}
            output.append(("ORIGINAL302_RAW_CHUNK " +
                           json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n").encode("ascii"))
        return b"".join(output), parts

    def export(self, mandatory):
        budget = self.spec["limits"]["raw_ndjson_bytes"]
        pieces, rows = [], []
        total = 0
        # Failure streams first; every mandatory complete file is budgeted before any console output.
        missing = sorted(mandatory - set(self.original_files))
        order = sorted(mandatory & set(self.original_files),
                       key=lambda n: (0 if "12-compile" in n else 1, n))
        for name in order:
            encoded, parts = self.encode_member(name)
            require(total + len(encoded) <= budget, "Complete mandatory diagnostics exceed the console bound")
            rows.append({"member": name, "record": self.original_files[name], "required": True,
                         "parts": parts, "console_offset": total, "console_bytes": len(encoded)})
            pieces.append(encoded)
            total += len(encoded)
        optional = sorted(n for n in self.original_files if n not in mandatory
                          and n not in self.spec["original"]["nested_archives"]
                          and (n.endswith((".json", ".py", ".yml", ".lean", ".bin"))))
        skipped = []
        for name in optional:
            self.remaining()
            size = self.original_files[name]["bytes"]
            if size > self.spec["limits"]["raw_file_bytes"] or 4 * ((size + 2) // 3) > budget - total:
                skipped.append(name)
                continue
            encoded, parts = self.encode_member(name)
            if total + len(encoded) > budget:
                skipped.append(name)
                continue
            rows.append({"member": name, "record": self.original_files[name], "required": False,
                         "parts": parts, "console_offset": total, "console_bytes": len(encoded)})
            pieces.append(encoded)
            total += len(encoded)
        raw = b"".join(pieces)
        require(len(raw) == total <= budget < self.spec["limits"]["controlled_console_bytes"] - 65536,
                "Exact controlled-console budget differs")
        self.export_record = new_bytes(self.out / self.spec["paths"]["export_file"], raw, self.out, readonly=True)
        new_json(self.out / self.spec["paths"]["export_index"], {
            "schema": "p196-original302-diagnostic-export-index-v1", "files": rows,
            "mandatory_files": len(mandatory), "all_mandatory_complete": not missing,
            "missing_required_original_paths": missing, "semantic_joins_performed": False,
            "scope": "AUTHENTICATED_RAW_BYTE_TRANSPORT_ONLY",
            "console_ndjson_record": self.export_record, "console_bytes": total,
            "optional_original_metadata_not_console_exported": skipped,
            "all_original_files_retained_in_whole_zip": True, "raw_json_reserialized": False,
            "maximum_controlled_console_bytes": self.spec["limits"]["controlled_console_bytes"],
            "native_acceptance": False}, self.out)
        self.event("COMPLETE_RAW_EXPORT_PRESERVED_BEFORE_CONSOLE")
        sys.stdout.buffer.write(raw)
        sys.stdout.buffer.flush()
        self.remaining()
        self.event("COMPLETE_RAW_EXPORT_EMITTED")
        self.status = "AUTHENTICATED_RAW_BYTES_EXPORTED_SEMANTIC_JOINS_PENDING"

    def run(self):
        token = os.environ.get("GH_TOKEN", "")
        require(token, "Authorized read-only requests need a token")
        self.current_job(token)
        archive = self.acquire(token)
        self.authenticate_archive(archive)
        self.export(self.fixed_raw_members())
        self.diagnostic_members()
        self.remaining()
        self.status = "ORIGINAL302_COMPLETE_DIAGNOSTIC_TRANSPORT"

    def close(self, failure):
        new_json(self.out / "receipts/transport-result.json", {
            "schema": "p196-original302-diagnostic-transport-result-v1",
            "status": self.status if failure is None else "FAILED_OR_PARTIAL_DIAGNOSTIC_TRANSPORT",
            **{k: self.source[k] for k in ("source_commit", "base_commit", "run_id", "attempt")},
            "job_id": self.job_id, "failure": failure, "current_request_counts": self.counts,
            "prior_connector_requests": 1,
            "combined302_requests": 1 + self.counts["original302_archive_endpoint_requests"],
            "whole_original_record": self.archive_record, "raw_export_record": self.export_record,
            "all_originals_remain_in_output": True, "native_processes": 0, "native_acceptance": False,
            "elapsed_seconds": time.monotonic() - self.started}, self.out)


def collect(spec):
    started = time.monotonic()
    tmp = root_directory(os.environ["RUNNER_TEMP"])
    out = tmp / spec["paths"]["output_directory"]
    if not out.exists():
        require(not out.is_symlink(), "Redirected diagnostic collection")
        out.mkdir(mode=0o700)
    root_directory(str(out))
    binding_path = out / spec["paths"]["binding"]
    require(not binding_path.exists() and not binding_path.is_symlink(), "Collection is single-use")
    records, errors, unverified = {}, [], {}
    counts = None

    def remaining():
        require(time.monotonic() - started < spec["limits"]["collection_wall_seconds"],
                "Diagnostic collection deadline")

    # Read the actual small request observation before any large archive hashing.
    try:
        events = sorted((out / "receipts").glob("request-event-*.json"))
        require(len(events) <= 64, "Too many request events")
        if events:
            observed, _, _ = read_json(events[-1], 65536)
            require(observed["schema"] == "p196-original302-diagnostic-request-event-v1"
                    and observed["source_commit"] == os.environ.get("GITHUB_SHA")
                    and str(observed["run_id"]) == os.environ.get("GITHUB_RUN_ID")
                    and observed["attempt"] == 1, "Wrong current request observation")
            keys = ("current_job_metadata_requests", "original302_archive_endpoint_requests",
                    "original302_storage_transfers")
            require(all(type(observed[k]) is int and observed[k] in (0, 1) for k in keys)
                    and observed["original302_storage_transfers"] <=
                        observed["original302_archive_endpoint_requests"], "Invalid measured request count")
            counts = {k: observed[k] for k in keys}
    except BaseException as error:
        errors.append({"phase": "request-observation", **failure_record(error)})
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
                        and len(records) + len(unverified) < spec["limits"]["collection_file_limit"],
                        "Diagnostic collection file limit")
                maximum = spec["original"]["artifact"]["bytes"] if member in (
                    spec["paths"]["archive"], spec["paths"]["partial"]) else spec["limits"]["nonarchive_materialized_bytes"]
                try:
                    record = file_record(path, maximum, tick=remaining)
                    total += record["bytes"]
                    require(total <= spec["limits"]["collection_total_bytes"], "Collection byte bound exceeded")
                    records[member] = record
                except BaseException as error:
                    unverified[member] = {"observed_bytes": path.lstat().st_size,
                                          "classification": "UNVERIFIED_DIAGNOSTIC_BYTES",
                                          "retained_in_output": True, "reason": failure_record(error)}
    except BaseException as error:
        errors.append({"phase": "whole-output-inventory", **failure_record(error)})
    complete_zip = False
    if spec["paths"]["archive"] in records:
        r = records[spec["paths"]["archive"]]
        art = spec["original"]["artifact"]
        complete_zip = r["bytes"] == art["bytes"] and r["sha256"] == art["sha256"]
        if not complete_zip or spec["paths"]["partial"] in records:
            errors.append({"phase": "archive-identity", "message": "Invalid complete/partial archive relationship"})
    result = {
        "schema": "p196-original302-diagnostic-custody-v1",
        "status": "COMPLETE_OUTPUT_INVENTORY" if not errors and not unverified else "PARTIAL_OUTPUT_INVENTORY",
        "source_commit": os.environ.get("GITHUB_SHA"), "run_id": os.environ.get("GITHUB_RUN_ID"),
        "attempt": os.environ.get("GITHUB_RUN_ATTEMPT"), "current_request_counts": counts,
        "current_request_counts_known": counts is not None, "prior_connector_requests": 1,
        "prior_failed_request": spec["lineage"]["prior_failure"],
        "combined302_requests": None if counts is None else 1 + counts["original302_archive_endpoint_requests"],
        "whole_original302_member": spec["paths"]["archive"] if complete_zip else None,
        "whole_original302_verified": complete_zip,
        "unverified_partial_member": spec["paths"]["partial"] if
            spec["paths"]["partial"] in set(records) | set(unverified) else None,
        "files": records, "file_count": len(records), "unverified_diagnostic_files": unverified,
        "custody_errors": errors, "original_acquisitions_by_collector": 0, "native_processes": 0,
        "original_r95_295_291_requests": 0, "native_acceptance": False,
        "every_original_member_remains_in_complete_original_zip": complete_zip}
    rec = new_json(binding_path, result, out)
    print("ORIGINAL302_DIAGNOSTIC_CUSTODY " + json.dumps({
        "status": result["status"], "binding_record": rec, "files": len(records),
        "unverified": len(unverified), "custody_errors": len(errors),
        "current_request_counts": counts, "prior_connector_requests": 1,
        "whole_original302_verified": complete_zip, "native_acceptance": False},
        sort_keys=True, separators=(",", ":")), flush=True)
    if errors or unverified:
        raise SystemExit(1)


def main():
    require(len(sys.argv) == 2 and sys.argv[1] in ("preflight", "run", "collect"),
            "Use only a reviewed diagnostic entry")
    spec, raw = load_spec()
    if sys.argv[1] == "collect":
        collect(spec)
        return
    workspace, tmp, source = source_preflight(spec, raw)
    if sys.argv[1] == "preflight":
        return
    transport = DiagnosticTransport(spec, raw, workspace, tmp, source)
    failure = None
    try:
        transport.run()
    except BaseException as error:
        failure = failure_record(error)
    finally:
        transport.close(failure)
    if failure is not None:
        print("ORIGINAL302_DIAGNOSTIC_FAILURE " + json.dumps(failure, sort_keys=True), flush=True)
        raise SystemExit(1)


if __name__ == "__main__":
    main()

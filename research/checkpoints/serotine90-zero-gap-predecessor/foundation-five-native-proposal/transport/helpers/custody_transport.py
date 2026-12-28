#!/usr/bin/env python3
"""Inactive retained314 transport for unchanged remaining-four native control."""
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
SPEC_GIT = "6d47eab85ce419b9deb1276663e1b27b66cbde16"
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
            and spec["schema"] == "p196-original18-retained314-remaining4-host-spec-v1"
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
    require(spec["state"] == "ROOT_BOUND_FOR_RETAINED314_TRANSPORT_REMAINING4",
            "Inactive: exact314 transport and reviewed stage15 source selection remain unbound")
    p = spec["parent"]
    for key in ("source_commit", "base_commit", "root_diagnostic_review", "root_partial_admission"):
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
    q, recovery = spec["original311"], spec["upload_recovery"]
    require(p["regular_files"] == 29 and p["payload_files"] == 28
            and p["artifact"]["id"] != q["artifact"]["id"]
            and p["retained_original311_member"] == "original/original311.zip"
            and p["inherited_native_authority"] == "SCOPED311_ACCEPTANCE_ONLY_NO314_NATIVE_ACCEPTANCE"
            and p["root_partial_admission"] == q["root_partial_admission"]
            and p["root_diagnostic_review"] == q["root_diagnostic_review"]
            and p["native_processes"] == 0 and p["new_native_acceptance"] is False,
            "Wrong314 transport versus retained311 native authority")
    for key in ("transport_terminal_observation", "transport_custody_summary", "raw_log"):
        pin_shape(p[key])
    require(q["regular_files"] == 407 and q["payload_files"] == 406
            and type(q["independent_native_peer"]) is str
            and re.fullmatch("[0-9a-f]{40}", q["independent_native_peer"]),
            "Missing unchanged scoped native311 authority")
    require(q["native_binding_record"] is None
            and q["native_binding_identity_mode"] == "PINNED_PARENT_BINDING",
            "Do not invent an unexported native binding pin")
    require(len(q["raw_export_members"]) == 31
            and q["historical_295_payload_read_again"] is False,
            "Wrong genuine311 raw scope or historical295 boundary")
    for rec in q["raw_export_members"].values():
        pin_shape(rec)
    for key in ("scope_record", "attempt_record", "compiler_record", "accepted_donor_object"):
        pin_shape(q[key])
    require(recovery["mode"] == "FIXED_UPLOAD_ROOTS_AND_ONE_AUTHENTICATED_VISIBLE_TWIN_RESTORATION"
            and recovery["outer314_prefix"] == "p196-original18-remaining4-host-evidence/"
            and recovery["inner311_prefix"] == "p196-original18-remaining5-host-evidence/"
            and recovery["outer314_zip_regular_files"] == 29
            and recovery["inner311_zip_regular_files"] == 406
            and recovery["inner311_logical_regular_files"] == 407
            and recovery["omitted_member"] ==
                "original302-files/host-source/.github__workflows__serotine90-original18-r95-child295.yml"
            and recovery["visible_twin_member"] ==
                "original302-files/host-source/research__checkpoints__serotine90-zero-gap-predecessor__original18-r95-child295-actions-host__workflow.inactive.yml"
            and recovery["omitted_historical_source_claimed_as_archive_member"] is False
            and recovery["historical_binding_bytes_unchanged"] is True
            and recovery["every_other_missing_or_extra_member_is_fatal"] is True
            and recovery["nested311_materialized_zip_copies"] == 0
            and recovery["new_upload_include_hidden_files"] is True,
            "Wrong exact upload-root or single historical source restoration")
    pin_shape(recovery["exact_identity"])
    choice, selected = spec["source_decision"], spec["effective_scope"]
    require(type(choice) is dict and type(selected) is dict,
            "The genuine stage12 source decision has not been supplied")
    require(choice["full_public_statements_and_audits_unchanged"] is True
            and choice["module"] == spec["original311"]["failed_stage"]["module"],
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
        "fresh_modules": 4, "fresh_endpoints": 5, "fresh_arguments": 69, "native_stages": 12,
        "first_stage": 15, "last_stage": 26, "retained_accepted_dependencies": 15,
        "retained_infrastructure": 4, "retained_row_identification": 1,
        "retained311_donor": 1, "retained_objects": 21,
        "final_objects": 25, "current_retained_prefix_compiles": 0,
        "current_retained_prefix_replays": 0, "current_retained_prefix_audit_runs": 0,
        "new_parent_endpoint_requests": 1, "old306_requests": 0, "old302_requests": 0, "oldR95_requests": 0,
        "old295_requests": 0, "old291_requests": 0, "ledger_entries_added": 0,
        "old311_requests": 0},
        "Wrong fixed remaining-four scope")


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
            and activation["schema"] == "p196-original18-retained314-remaining4-activation-v1"
            and activation["state"] == "ROOT_BOUND_FOR_ONE_RETAINED314_CARRIER_AND_REMAINING4",
            "Inactive or malformed host activation")
    for key in ("base_commit", "root_host_review", "fresh_carrier_clearance"):
        require(type(activation[key]) is str and re.fullmatch("[0-9a-f]{40}", activation[key]),
                "Missing actual clean base, host review, or exclusive carrier clearance")
    expected = {"repository": REPOSITORY, "branch": spec["branch"], "workflow_name": w["name"],
                "job_key": w["job_key"], "job_name": w["job_name"], "workflow_path": w["active_path"],
                "spec_git_blob": SPEC_GIT, "parent_artifact_id": spec["parent"]["artifact"]["id"]}
    require(all(activation[k] == v for k, v in expected.items()), "Activation scope differs")
    self_rec, self_raw = file_record(HERE / "remaining4_host.py", 256 * 1024, True)
    require(activation["controller_git_blob"] == self_rec["computed_git_blob"], "Wrong host pin")
    ast.parse(self_raw.decode("utf-8"), filename="remaining4_host.py")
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
    receipt = {"schema": "p196-original18-retained314-remaining4-source-gate-v1",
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


class RemainingFourHost:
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
        require(left > 0, "Remaining-four host preparation deadline exhausted")
        return left

    def event(self, state, **extra):
        self.event_number += 1
        return new_json(self.out / ("receipts/request-event-" + str(self.event_number).zfill(3) + ".json"),
                        {**self.source, "schema": "p196-original18-retained314-remaining4-request-event-v1",
                         "event": self.event_number, "state": state, **self.counts,
                         "old302_R95_295_291_endpoint_requests": 0,
                         "old311_endpoint_requests": 0, **extra}, self.out)

    def auth_headers(self, token):
        return {"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
                "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "p196-original18-remaining5"}

    def load_modules_and_scope(self):
        files = self.spec["frozen"]
        def imported(key):
            rec = files[key]
            return exact_module(self.workspace / safe_relative(rec["path"]), rec, "remaining4_" + key)
        self.g = imported("standalone")
        self.c = imported("continuation")
        self.prefix = imported("prefix_continuation")
        self.exporter = imported("exporter")
        self.runtime_helper = imported("runtime_helper")
        old, old_raw = self.g.load_scope()
        expected_record(identity(old_raw), projected(files["scope"]), "frozen scope")
        pin = self.spec["effective_scope"]
        selected, selected_raw, actual = read_json(self.workspace / safe_relative(pin["path"]), 1024 * 1024)
        expected_record(actual, projected(pin), "selected effective scope")
        decision = self.spec["source_decision"]
        base_pin = files["baseline_scope"]
        baseline, baseline_raw, baseline_rec = read_json(
            self.workspace / safe_relative(base_pin["path"]), 1024 * 1024)
        expected_record(baseline_rec, projected(base_pin), "exact actual311 selected scope")
        expected = copy.deepcopy(baseline)
        target = expected["targets"][2]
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
                and continuation["original311"] == self.spec["original311"]
                and selected["limits"] == self.spec["native_limits"],
                "Historical302 identity or finite native limits changed")
        continuation["state"] = "ROOT_BOUND_FOR_VALIDATED311_CONTINUATION"
        continuation["continuation"]["remaining_modules"][0]["source"] = copy.deepcopy(new_pin)
        continuation["unresolved"]["root_original302_validation_record"] = self.spec["parent"]["root_diagnostic_review"]
        continuation["unresolved"]["stage15_diagnostic_review"] = decision["diagnostic_review"]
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
                 {**self.source, "schema": "p196-original18-retained314-remaining4-current-job-binding-v1",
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

    def normalized_upload_members(self, archive, prefix, regular_files, label):
        """Only the two pinned uploader roots are accepted; no basename or suffix fallback."""
        lim = self.spec["limits"]
        require(prefix.endswith("/") and str(safe_relative(prefix[:-1])).replace(os.sep, "/") ==
                prefix[:-1], "Invalid fixed upload root")
        physical = self.zip_members(archive, lim["parent_zip_entries"], lim["parent_uncompressed_bytes"])
        outside = [info.filename for info in archive.infolist()
                   if not (info.filename.startswith(prefix)
                           or (info.is_dir() and info.filename.rstrip("/") == prefix[:-1]))]
        new_json(self.out / ("receipts/" + label + "-upload-root.json"), {
            "schema": "p196-original18-fixed-upload-root-observation-v1",
            "expected_prefix": prefix, "expected_regular_files": regular_files,
            "actual_regular_files": len(physical), "outside_fixed_root": outside,
            "physical_member_names": sorted(physical),
            "native_acceptance": False}, self.out)
        require(not outside and len(physical) == regular_files,
                "Fixed " + label + " upload root or regular-file count differs")
        members = {}
        for name, info in physical.items():
            require(name.startswith(prefix), "Regular member is outside fixed upload root")
            logical = name[len(prefix):]
            safe_relative(logical)
            require(logical not in members, "Duplicate normalized member")
            members[logical] = info
        return members

    def authenticate_parent_and_original(self, path):
        p, q, recovery, lim = (self.spec["parent"], self.spec["original311"],
                               self.spec["upload_recovery"], self.spec["limits"])
        whole_before = fingerprint(path.lstat())
        view = self.out / self.spec["paths"]["transport_directory"]
        counts = {"current_job_metadata_requests": 1,
                  "parent_archive_endpoint_requests": 1, "parent_storage_transfers": 1}
        with zipfile.ZipFile(path, "r") as archive:
            members = self.normalized_upload_members(
                archive, recovery["outer314_prefix"], p["regular_files"], "outer314")
            require(p["binding"]["member"] in members, "Missing exact314 binding")
            binding, raw = self.read_member(archive, members[p["binding"]["member"]], p["binding"])
            expected_names = set(binding["files"]) | {p["binding"]["member"]}
            new_json(self.out / "receipts/outer314-upload-inventory.json", {
                "schema": "p196-original18-exact-upload-inventory-v1",
                "actual_regular_files": len(members), "expected_regular_files": len(expected_names),
                "missing": sorted(expected_names - set(members)),
                "extra": sorted(set(members) - expected_names), "native_acceptance": False}, self.out)
            require(binding["schema"] == "p196-original18-retained311-remaining4-custody-v1"
                    and binding["status"] == "COMPLETE_OUTPUT_INVENTORY"
                    and binding["source_commit"] == p["source_commit"]
                    and str(binding["run_id"]) == str(p["run_id"]) and str(binding["attempt"]) == "1"
                    and binding["copied_files"] == p["payload_files"] == len(binding["files"])
                    and set(members) == expected_names
                    and binding["custody_errors"] == [] and binding["unverified_diagnostic_files"] == {}
                    and binding["request_counts_known"] is True and binding["request_counts"] == counts
                    and binding["whole_current_carrier_member"] == p["retained_original311_member"]
                    and binding["whole_current_carrier_verified"] is True
                    and binding["whole_parent_artifact"] == q["artifact"]
                    and binding["child_directory_relocated_once"] is False
                    and binding["fallback_child_upload_required"] is False
                    and binding["observed_continuation_acceptance_record"] is None
                    and binding["native_acceptance_claimed_by_collector"] is False,
                    "Wrong complete314 custody, failed-run boundary, or retained311 identity")
            require(p["retained_original311_member"] in members,
                    "Exact nested311 archive is absent from314")
            records = {p["binding"]["member"]: identity(raw)}
            new_bytes(view / p["binding"]["member"], raw, self.out, readonly=True)
            total_small = 0
            nested_record = None
            for name, info in sorted(members.items(), key=lambda item: item[1].header_offset):
                if name == p["binding"]["member"]:
                    continue
                expected = binding["files"][name]
                if name == p["retained_original311_member"]:
                    require(expected["bytes"] == q["artifact"]["bytes"]
                            and expected["sha256"] == q["artifact"]["sha256"],
                            "Nested311 differs from its original immutable archive")
                    destination = None
                else:
                    total_small += expected["bytes"]
                    require(expected["bytes"] <= lim["individual_nonarchive_bytes"]
                            and total_small <= lim["nonarchive_bytes"], "Outer314 metadata exceeds its bound")
                    destination = view / safe_relative(name)
                record = self.stream_member(archive, info, expected, destination)
                records[name] = record
                if name == p["retained_original311_member"]:
                    nested_record = record
            require(len(records) == p["regular_files"] and nested_record is not None,
                    "Incomplete live314 member authentication")

            def held_json(member):
                require(member in records, "Unbound actual314 raw record")
                value, _, rec = read_json(view / safe_relative(member), lim["small_json_bytes"])
                expected_record(rec, projected(records[member]), "actual314 " + member)
                return value

            failed = held_json(p["failure_member"])
            require(failed["schema"] == "p196-original18-retained311-remaining4-host-result-v1"
                    and failed["status"] == "FAILED_NO_COMPLETE_REMAINING4_ACCEPTANCE"
                    and all(failed[k] == p[k] for k in
                            ("source_commit", "base_commit", "run_id", "job_id", "attempt"))
                    and failed["failure"] == p["failure"]
                    and failed["native_started"] is False and failed["native_failure"] is None
                    and failed["canonical_ledger_written"] is False
                    and failed["request_counts"] == counts
                    and failed["fixed_current_scope"] == p["native_scope"],
                    "Actual314 must be the exact inventory failure before any new native process")
            expected_record(projected(failed["whole_current_carrier_record"]),
                            projected(nested_record), "actual314 observed whole311 archive")
            source = held_json(p["source_gate_member"])
            require(source["schema"] == "p196-original18-retained311-remaining4-source-gate-v1"
                    and source["status"] == "EXACT_SOURCE_GATE_PASSED"
                    and all(source[k] == p[k] for k in ("source_commit", "base_commit", "run_id", "attempt"))
                    and source["repository"] == self.spec["repository"]
                    and source["branch"] == self.spec["branch"]
                    and source["workflow_name"] == p["workflow"]["name"]
                    and source["job_key"] == p["workflow"]["job_key"]
                    and source["job_name"] == p["workflow"]["job_name"]
                    and source["workflow_path"] == p["workflow"]["active_path"]
                    and source["source_records"] == p["reviewed_source_records"]
                    and source["changed_paths"] == {p["workflow"]["active_path"]: "A",
                                                   p["workflow"]["activation_path"]: "M"}
                    and source["new_parent_requests_before_gate"] == 0 and source["old_original_requests"] == 0,
                    "Actual314 source gate or immutable source set differs")
            job_binding = held_json(p["current_job_member"])
            jobs = held_json(p["current_jobs_metadata_member"])
            require(job_binding["schema"] == "p196-original18-retained311-remaining4-current-job-binding-v1"
                    and all(job_binding[k] == p[k] for k in
                            ("source_commit", "base_commit", "run_id", "job_id", "attempt"))
                    and jobs["total_count"] == 1 and len(jobs["jobs"]) == 1,
                    "Wrong actual314 numeric job binding")
            expected_record(projected(job_binding["raw_metadata_record"]),
                            projected(records[p["current_jobs_metadata_member"]]),
                            "actual314 raw current-job observation")
            job = jobs["jobs"][0]
            require(job["id"] == p["job_id"] and job["run_id"] == p["run_id"]
                    and job["head_sha"] == p["source_commit"] and job["head_branch"] == self.spec["branch"]
                    and job["workflow_name"] == p["workflow"]["name"] and job["name"] == p["workflow"]["job_name"]
                    and job["status"] == "in_progress"
                    and job["url"] == "https://api.github.com/repos/" + self.spec["repository"] +
                        "/actions/jobs/" + str(p["job_id"]),
                    "Actual314 saved current-job metadata differs")
            self.transport314_binding = binding
            self.transport314_files = records
            self.retained311_archive_record = nested_record
            new_json(self.out / "receipts/retained314-byte-authentication.json", {
                "schema": "p196-original18-retained314-byte-authentication-v1",
                "status": "WHOLE314_ALL29_MEMBERS_AND_PRE_NATIVE_FAILURE_AUTHENTICATED",
                "source_commit": p["source_commit"], "run_id": p["run_id"], "job_id": p["job_id"],
                "whole_current314_carrier": self.archive_record,
                "binding_record": records[p["binding"]["member"]],
                "retained311_member": p["retained_original311_member"],
                "retained311_archive_record": nested_record,
                "retained311_artifact": q["artifact"],
                "native_authority": q["root_partial_admission"],
                "current314_native_processes": 0, "current314_native_acceptance": False,
                "source_gate_record": records[p["source_gate_member"]],
                "failure_record": records[p["failure_member"]],
                "nested311_materialized_zip_copies": 0}, self.out)
            with archive.open(members[p["retained_original311_member"]], "r") as nested_stream:
                reader = TimedSeekReader(nested_stream, q["artifact"]["bytes"], self.remaining)
                with zipfile.ZipFile(reader, "r") as retained:
                    retained_members = self.normalized_upload_members(
                        retained, recovery["inner311_prefix"], recovery["inner311_zip_regular_files"], "inner311")
                    self.authenticate_retained311(retained, retained_members, nested_record)
        require(fingerprint(path.lstat()) == whole_before, "Whole314 changed during nested authentication")
        self.remaining()
        self.event("WHOLE314_AND_EXACT_RETAINED311_VIEW_AUTHENTICATED")


    def authenticate_retained311(self, archive, members, inner_record):
        p, original, lim = self.spec["original311"], self.spec["original302"], self.spec["limits"]
        view = self.out / self.spec["paths"]["diagnostic_directory"]
        require(p["binding"]["member"] in members, "Exact retained311 binding is absent")
        binding, raw = self.read_member(archive, members[p["binding"]["member"]], p["binding"])
        recovery = self.spec["upload_recovery"]
        omitted, twin = recovery["omitted_member"], recovery["visible_twin_member"]
        expected_names = set(binding["files"]) | {p["binding"]["member"]}
        new_json(self.out / "receipts/retained311-upload-inventory.json", {
            "schema": "p196-original18-exact-upload-inventory-v1",
            "expected_logical_regular_files": p["regular_files"],
            "actual_archive_regular_files": len(members),
            "missing": sorted(expected_names - set(members)),
            "extra": sorted(set(members) - expected_names),
            "only_permitted_missing_member": omitted, "native_acceptance": False}, self.out)
        require(omitted in binding["files"] and twin in binding["files"]
                and omitted not in members and twin in members
                and set(members) == expected_names - {omitted}
                and len(members) == recovery["inner311_zip_regular_files"],
                "Retained311 differs beyond the single pinned hidden historical snapshot")
        for name in (omitted, twin):
            expected_record(projected(binding["files"][name]),
                            projected(recovery["exact_identity"]), "pinned historical workflow twin " + name)
        require(binding["schema"] == "p196-original18-remaining5-diagnostic-child-custody-v1"
                and binding["status"] == "COMPLETE_OUTPUT_INVENTORY"
                and binding["source_commit"] == p["source_commit"]
                and str(binding["run_id"]) == str(p["run_id"]) and str(binding["attempt"]) == "1"
                and binding["custody_errors"] == [] and binding["unverified_diagnostic_files"] == {}
                and binding["copied_files"] == p["payload_files"] == len(binding["files"])
                and set(members) == (set(binding["files"]) | {p["binding"]["member"]}) - {omitted}
                and binding["whole_current_carrier_member"] == p["retained_original306_member"]
                and binding["whole_current_carrier_verified"] is True
                and binding["whole_parent_artifact"] == p["historical306_artifact"]
                and binding["request_counts_known"] is True
                and binding["request_counts"] == {"current_job_metadata_requests": 1,
                    "parent_archive_endpoint_requests": 1, "parent_storage_transfers": 1}
                and binding["child_directory_relocated_once"] is True
                and binding["fallback_child_upload_required"] is False,
                "Retained311 source, custody, or request accounting differs")
        require(binding["observed_continuation_acceptance_record"] is None
                and "child/evidence/continuation-acceptance.json" not in binding["files"],
                "Do not substitute full remaining5 acceptance for failed311")
        self.parent_binding = binding
        self.parent_files = {p["binding"]["member"]: identity(raw)}
        new_bytes(view / p["binding"]["member"], raw, self.out, readonly=True)
        small_total = 0
        runtime_record = None
        old_whole_record = None
        original_prefix = p["historical_original302_prefix"]
        require(original_prefix == "original302-files/", "Wrong exact original302 view")
        for name, info in sorted(members.items(), key=lambda item: item[1].header_offset):
            if name == p["binding"]["member"]:
                continue
            expected = binding["files"][name]
            if name == p["retained_original306_member"]:
                require(expected["bytes"] == p["historical306_artifact"]["bytes"]
                        and expected["sha256"] == p["historical306_artifact"]["sha256"],
                        "Retained311 lost the exact whole306 carrier")
                destination = None
            elif name == p["retained_runtime_member"]:
                require(expected["sha256"] == self.spec["runtime"]["zip_sha256"]
                        and expected["bytes"] <= self.spec["runtime"]["zip_max_bytes"],
                        "Wrong carried exact R95 archive")
                destination = self.original_runtime_zip
            else:
                small_total += expected["bytes"]
                require(expected["bytes"] <= lim["individual_nonarchive_bytes"]
                        and small_total <= lim["nonarchive_bytes"],
                        "Retained311 nonarchive bound exceeded")
                if name.startswith(original_prefix):
                    relative = name[len(original_prefix):]
                    safe_relative(relative)
                    destination = self.original_root / relative
                else:
                    destination = view / safe_relative(name)
            rec = self.stream_member(archive, info, expected, destination)
            self.parent_files[name] = rec
            if name == p["retained_original306_member"]:
                old_whole_record = rec
            elif name == p["retained_runtime_member"]:
                runtime_record = rec
        require(omitted.startswith(original_prefix) and twin.startswith(original_prefix),
                "Restoration is outside the exact historical302 source view")
        small_total += recovery["exact_identity"]["bytes"]
        require(small_total <= lim["nonarchive_bytes"], "Restored source exceeds the metadata bound")
        twin_path = self.original_root / safe_relative(twin[len(original_prefix):])
        twin_record, twin_raw = file_record(twin_path, recovery["exact_identity"]["bytes"],
                                             True, tick=self.remaining)
        expected_record(twin_record, projected(recovery["exact_identity"]), "live carried visible workflow twin")
        restored_record = new_bytes(
            self.original_root / safe_relative(omitted[len(original_prefix):]),
            twin_raw, self.out, readonly=True)
        expected_record(restored_record, projected(binding["files"][omitted]), "exact restored historical snapshot")
        self.parent_files[omitted] = restored_record
        require(len(self.parent_files) == p["regular_files"]
                and old_whole_record is not None and runtime_record is not None,
                "Retained311 logical member authentication is incomplete")
        native_pin = self.parent_files[p["native_binding_member"]]
        native, _, native_record = read_json(view / p["native_binding_member"], native_pin["bytes"])
        expected_record(native_record, projected(native_pin), "genuine311 native binding")
        require(all(native[key] == p[key] for key in
                    ("source_commit", "base_commit", "run_id", "job_id", "attempt"))
                and native["supplier_mode"] == "RETAIN_VALIDATED_ORIGINAL302_PREFIX",
                "Retained311 native binding differs")
        inherited = native["continuation302"]["nested_archives_verified_from_live_bytes"]
        virtual = {original["retained_runtime_zip"], original["retained_original295_zip"]}
        require(set(inherited) == virtual, "Wrong historical302 virtual archive record set")
        old_binding, old_raw, old_record = read_json(
            self.original_root / original["host_binding"]["member"], original["host_binding"]["bytes"])
        expected_record(old_record, projected(original["host_binding"]), "exact original302 binding")
        mapped_originals = {n[len(p["historical_original302_prefix"]):]: rec
                           for n, rec in self.parent_files.items()
                           if n.startswith(p["historical_original302_prefix"])}
        require(set(mapped_originals) ==
                (set(old_binding["files"]) | {original["host_binding"]["member"]}) - virtual
                and len(mapped_originals) == 202, "Retained311 original302 physical view differs")
        for name, rec in mapped_originals.items():
            pin = original["host_binding"] if name == original["host_binding"]["member"] else old_binding["files"][name]
            expected_record(rec, projected(pin), "retained exact original302 member " + name)
        for name in virtual:
            expected_record(projected(inherited[name]), projected(old_binding["files"][name]),
                            "historical302 nested-byte identity " + name)
        expected_record(runtime_record, projected(inherited[original["retained_runtime_zip"]]),
                        "live carried R95 archive versus original302")
        old295 = inherited[original["retained_original295_zip"]]
        require(old295["bytes"] == original["original295_zip"]["bytes"]
                and old295["sha256"] == original["original295_zip"]["sha256"],
                "Wrong historical whole295 byte identity")
        self.original_archive_records = inherited
        self.original_files = {**mapped_originals, **inherited}
        self.hidden_restoration_record = new_json(self.out / "receipts/historical-source-restoration.json", {
            "schema": "p196-original18-visible-twin-historical-source-restoration-v1",
            "status": "EXACT_SOURCE_RESTORED_FROM_AUTHENTICATED_CARRIED_VISIBLE_TWIN",
            "outer314_artifact": self.spec["parent"]["artifact"],
            "outer314_binding_record": self.transport314_files[self.spec["parent"]["binding"]["member"]],
            "outer314_upload_prefix": recovery["outer314_prefix"],
            "retained311_archive_record": inner_record,
            "retained311_upload_prefix": recovery["inner311_prefix"],
            "retained311_binding_record": self.parent_files[p["binding"]["member"]],
            "original302_binding_record": old_record,
            "omitted_archive_member": omitted, "visible_carried_twin_member": twin,
            "restored_record": restored_record, "visible_twin_record": twin_record,
            "restored_bytes_claimed_as_original311_zip_member": False,
            "historical_binding_bytes_modified": False,
            "other_missing_members_allowed": [], "native_acceptance": False}, self.out)
        self.resolved_parent_receipt_records = {
            "native_binding": native_record,
            "retained_original306": old_whole_record,
            "runtime_archive": runtime_record}
        new_json(self.out / "receipts/retained311-byte-authentication.json", {
            "schema": "p196-original18-retained311-byte-authentication-v1",
            "status": "ALL407_LOGICAL_MEMBERS_AUTHENTICATED_WITH_ONE_EXACT_VISIBLE_TWIN_RESTORATION",
            "archive_regular_members": len(members), "logical_regular_members": len(self.parent_files),
            "source_commit": p["source_commit"], "run_id": p["run_id"], "job_id": p["job_id"],
            "binding_record": self.parent_files[p["binding"]["member"]],
            "retained_whole311_archive_record": inner_record,
            "whole_current314_carrier_record": self.archive_record,
            "historical_source_restoration_record": self.hidden_restoration_record,
            "retained_whole306_record": old_whole_record,
            "original302_physical_members": 202,
            "historical302_virtual_archive_records": inherited,
            "historical295_payload_read_again": False,
            "historical295_authority": "ROOT_REVIEWED_ACTUAL311_LIVE302_VALIDATION_RETAINED_WITH_WHOLE306",
            "root_partial_admission": p["root_partial_admission"],
            "runtime_archive_live_bytes_verified": True,
            "current_acceptance_claimed": False}, self.out)
        self.remaining()
        self.event("COMPLETE311_LOGICAL_VIEW_AUTHENTICATED_WITH_EXPLICIT_SOURCE_RESTORATION")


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
            if node["module"] == self.spec["source_decision"]["module"]:
                raw = self.selected_source_raw
            elif node["module"] == self.spec["original311"]["accepted_donor_module"]:
                parent_root = self.out / self.spec["paths"]["diagnostic_directory"]
                member = self.spec["original311"]["child_context_prefix"] + node["context_path"]
                rec, raw = g.file_record(g.regular_path(parent_root, member), pin["bytes"], True)
                g.require_identity(rec, pin, "retained311 accepted donor source")
            else:
                raw = read_original(p["child_context_prefix"] + node["context_path"], pin)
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
            "schema": "p196-original18-retained314-remaining4-selected-inputs-v1",
            "status": "EXACT58_INPUTS_FROM_AUTHENTICATED311_302_AND_REVIEWED_STAGE15_SOURCE",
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
                             "record_git_blob": self.spec["parent"]["root_partial_admission"]},
            "whole_current_carrier_custody": {
                "root": str(self.out), "relative_path": self.spec["paths"]["archive"],
                "artifact_id": art["id"], "bytes": art["bytes"], "sha256": art["sha256"]},
            "historical_compatibility_record": None,
            "continuation302": {
                "historical_original302_artifact_id": self.spec["original302"]["artifact"]["id"],
                "original_root": str(self.original_root), "current_jobs_metadata_path": str(jobs),
                "current_jobs_metadata_record": jobs_record,
                "original302_inside_current_carrier": None,
                "historical306_member": self.spec["original311"]["retained_original306_member"],
                "original302_inside_historical306": "original/original302.zip",
                "nested_archives_verified_from_live_bytes": self.original_archive_records},
            "continuation311": {
                "parent_root": str(self.out / self.spec["paths"]["diagnostic_directory"]),
                "source_commit": self.spec["original311"]["source_commit"],
                "root_partial_admission": self.spec["original311"]["root_partial_admission"],
                "historical295_record_is_not_a_new_payload_read": True},
            "continuation314": {
                "transport_source_commit": self.spec["parent"]["source_commit"],
                "transport_artifact": self.spec["parent"]["artifact"],
                "transport_binding_record": self.transport314_files[self.spec["parent"]["binding"]["member"]],
                "retained311_archive_record": self.retained311_archive_record,
                "source_restoration_record": self.hidden_restoration_record,
                "native_authority_is_retained311": True,
                "new314_native_acceptance": False}}
        raw = json_bytes(binding)
        actual, job = self.c.checked_current_binding(self.g, self.continuation_spec,
                                                      self.scope, raw, self.spec)
        new_bytes(self.out / "receipts/native-run-binding.original.json", raw, self.out, readonly=True)
        return actual, raw, job

    def execute_remaining(self):
        binding, raw, job = self.actual_binding()
        self.remaining()
        Gate = self.c.make_continuation_class(self.g, self.exporter, self.continuation_spec,
                                              self.original_archive_records, self.prefix, self.parent_files)
        gate = Gate(self.scope, self.scope_raw, binding, raw, job)
        self.g.write_json(gate.evidence / "effective-continuation-spec.json", self.continuation_spec)
        self.g.write_json(gate.evidence / "outer-host-source.json", self.source)
        self.native_started = True
        self.status = "RUNNING_ONLY_REMAINING_FOUR_STAGES15_THROUGH26"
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
        require(failure is None, "Remaining-four native gate failed; exact receipts and raw streams are retained")
        self.status = "FOUR_REMAINING_MODULES_FIVE_FULL_ENDPOINTS_ACCEPTED_WITH_RETAINED311_PREFIX"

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
            "schema": "p196-original18-retained314-remaining4-host-result-v1",
            "status": self.status if failure is None else "FAILED_NO_COMPLETE_REMAINING4_ACCEPTANCE",
            **{k: self.source[k] for k in ("source_commit", "base_commit", "run_id", "attempt")},
            "job_id": self.job_id, "failure": failure, "native_failure": self.native_failure,
            "native_started": self.native_started, "request_counts": self.counts,
            "whole_current_carrier_record": self.archive_record,
            "old302_R95_295_291_endpoint_requests": 0, "old311_endpoint_requests": 0,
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
                "Remaining-four collection deadline")
    # Measure the small original counter before hashing any multi-GB file.
    try:
        events = sorted((out / "receipts").glob("request-event-*.json"))
        require(len(events) <= 64, "Unbounded request event count")
        if events:
            observed, _, _ = read_json(events[-1], 65536)
            require(observed["schema"] == "p196-original18-retained314-remaining4-request-event-v1"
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
        "schema": "p196-original18-retained314-remaining4-custody-v1",
        "status": "COMPLETE_OUTPUT_INVENTORY" if not errors and not unverified else "PARTIAL_OUTPUT_INVENTORY",
        "source_commit": os.environ.get("GITHUB_SHA"), "run_id": os.environ.get("GITHUB_RUN_ID"),
        "attempt": os.environ.get("GITHUB_RUN_ATTEMPT"), "request_counts": counts,
        "request_counts_known": counts is not None, "old302_R95_295_291_endpoint_requests": 0,
        "old311_endpoint_requests": 0,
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
    print("ORIGINAL18_REMAINING4_CUSTODY " + json.dumps({
        "status": result["status"], "binding_record": rec, "files": len(files),
        "unverified_files": len(unverified), "custody_errors": len(errors),
        "request_counts": counts, "whole_current_carrier_verified": verified,
        "fallback_child_upload_required": fallback, "native_acceptance": False},
        sort_keys=True, separators=(",", ":")), flush=True)
    if errors or unverified:
        raise SystemExit(1)


def main():
    require(len(sys.argv) == 2 and sys.argv[1] in ("plan", "preflight", "run", "collect"),
            "Use only the reviewed remaining-four entry")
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
        host = RemainingFourHost(spec, raw, workspace, tmp, source)
        host.run()
    except BaseException as error:
        failure = failure_record(error)
    finally:
        if host is not None:
            host.close(failure)
    if failure is not None:
        print("ORIGINAL18_REMAINING4_FAILURE " + json.dumps(failure, sort_keys=True), flush=True)
        raise SystemExit(1)


if __name__ == "__main__":
    main()

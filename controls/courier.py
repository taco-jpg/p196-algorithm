#!/usr/bin/env python3
"""One exact artifact recovery; no compiler, subprocess, cache, or original LOG route."""
from __future__ import annotations
import base64
import datetime
import hashlib
import io
import json
import os
from pathlib import Path
import re
import signal
import ssl
import stat
import struct
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile

HERE = Path(__file__).resolve().parent
SCHEMA = "p196.transducer-sync.tail-recovery"
SECRET_PATTERN = re.compile(rb"(?:\bgh[pousr]_[A-Za-z0-9]{20,}|\bgithub_pat_[A-Za-z0-9_]{20,}|[?&](?:sig|X-Amz-Signature)=[^&\s\"'<>]+)", re.I)
ALLOWED_DOWNLOAD_SUFFIXES = (".blob.core.windows.net", ".actions.githubusercontent.com")
CONTROL_NAMES = ("source", "input", "authority", "assembly-lease", "assembly-original", "transport-lease", "transport-original")
START = time.monotonic()
DEADLINE = START + 600
class Stop(Exception):
    pass

def interrupt(signum, frame):
    raise Stop("INTERRUPTED_" + str(signum))

def require(condition, code):
    if not condition:
        raise Stop(code)

def identity(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()}

def encode(value):
    return (json.dumps(value, sort_keys=True, indent=2, ensure_ascii=True) + "\n").encode("utf-8")

def stable(st):
    return (st.st_dev, st.st_ino, st.st_mode, st.st_uid, st.st_gid,
            st.st_size, st.st_mtime_ns, st.st_ctime_ns)

def read_regular(path, limit):
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode) and not path.is_symlink(), "READ_NOT_REGULAR")
    require(before.st_size <= limit, "READ_LIMIT")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        require(stable(os.fstat(fd)) == stable(before), "READ_OPEN_CHANGED")
        with os.fdopen(fd, "rb", closefd=False) as stream:
            data = stream.read(limit + 1)
        require(len(data) == before.st_size and len(data) <= limit, "READ_EXTENT")
        require(stable(os.fstat(fd)) == stable(before) == stable(path.lstat()), "READ_CHANGED")
        return data
    finally:
        os.close(fd)

def no_secrets(data, token):
    require(not token or token.encode("utf-8") not in data, "PRIVATE_TOKEN_DETECTED")
    require(not token or base64.b64encode(("x-access-token:" + token).encode("utf-8")) not in data, "PRIVATE_ENCODED_TOKEN_DETECTED")
    require(SECRET_PATTERN.search(data) is None, "PRIVATE_URL_OR_TOKEN_DETECTED")

def write_once(root, name, raw):
    require(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]{0,100}", name) is not None, "OUTPUT_BASENAME")
    require(root.is_dir() and not root.is_symlink(), "OUTPUT_ROOT")
    fd = os.open(root / name, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    try:
        with os.fdopen(fd, "wb", closefd=False) as f:
            require(f.write(raw) == len(raw), "OUTPUT_SHORT_WRITE")
            f.flush()
            os.fsync(fd)
    finally:
        os.close(fd)
    require(read_regular(root / name, len(raw)) == raw, "OUTPUT_READBACK")
    return identity(raw)

def remaining():
    value = DEADLINE - time.monotonic()
    require(value > 0, "TOTAL_DEADLINE")
    return value

def utc_seconds(value):
    require(isinstance(value, str), "TIME_TYPE")
    parsed = datetime.datetime.fromisoformat(value.replace("Z", "+00:00"))
    require(parsed.tzinfo is not None, "TIME_ZONE")
    return parsed.timestamp()

def exact_pin(raw, expected):
    require(isinstance(expected, dict) and set(expected) == {"bytes", "sha256", "git_blob"}, "PIN_SHAPE")
    require(identity(raw) == expected, "WHOLE_PIN_MISMATCH")

def context(fixed, env, event):
    require(env.get("GITHUB_REPOSITORY") == fixed["repository"] and env.get("GITHUB_REF") == fixed["control_ref"], "CONTEXT_REPOSITORY_REF")
    require(env.get("GITHUB_EVENT_NAME") == "push" and env.get("GITHUB_RUN_ATTEMPT") == "1"
            and re.fullmatch(r"[1-9][0-9]*", env.get("GITHUB_RUN_ID", "")), "FIRST_ATTEMPT")
    sha = env.get("GITHUB_SHA", "")
    require(re.fullmatch(r"[a-f0-9]{40}", sha) is not None and sha != fixed["expected_parent"], "CONTROLLER_SHA")
    require(event.get("before") == fixed["expected_parent"] and event.get("after") == sha
            and event.get("ref") == fixed["control_ref"] and event.get("created") is False
            and event.get("deleted") is False and event.get("forced") is False, "EXACT_UPDATE_EVENT")
    require(str(event.get("sender", {}).get("id")) == fixed["actor_id"], "ROOT_ACTOR")
    return sha

def control_decision(fixed, manifest_pin, binding, docs, now):
    subject = {"target": fixed, "source_manifest": manifest_pin}
    source, input_doc, authority = (docs[n] for n in ("source", "input", "authority"))
    require(source.get("schema") == SCHEMA + ".source-approval.v1" and source.get("status") == "APPROVED_SOURCE"
            and source.get("issuer_agent") == 301 and source.get("subject") == subject, "SOURCE_APPROVAL")
    require(input_doc.get("schema") == SCHEMA + ".input-approval.v1" and input_doc.get("status") == "APPROVED_EXACT_ARTIFACT_RECOVERY"
            and input_doc.get("issuer_agent") == 301 and input_doc.get("subject") == subject, "INPUT_APPROVAL")
    require(authority.get("schema") == SCHEMA + ".new-recovery-authority.v1"
            and authority.get("status") == "ACTIVE" and authority.get("issuer_agent") == 301
            and authority.get("subject") == subject and authority.get("scope") == fixed["scope"]
            and binding["authority"] != fixed["original_data"]["authority"], "NEW_AUTHORITY")
    require(authority.get("source_approval") == binding["source"] and authority.get("input_approval") == binding["input"], "APPROVAL_PIN_JOINS")
    issued, expires = utc_seconds(authority["issued_at"]), utc_seconds(authority["expires_at"])
    require(issued <= now < expires and 0 < expires - issued <= 3600, "AUTHORITY_WINDOW")
    require(authority.get("new_budget") == fixed["new_recovery_budget"]
            and authority.get("old_budget_reopened") is False
            and authority.get("opaque_same_repository_artifact_backup") is True, "DISTINCT_RECOVERY_BUDGET")
    for kind, fence in (("assembly", 23), ("transport", 25)):
        lease, original = docs[kind + "-lease"], docs[kind + "-original"]["task"]
        require(authority.get(kind + "_fence") == fence == fixed[kind + "_fence"]
                and authority.get(kind + "_task") == fixed[kind + "_task"], "CURRENT_FENCE")
        require(lease.get("agent_id") == 301 and lease.get("fence") == fence
                and lease.get("task") == fixed[kind + "_task"]
                and lease.get("original_evidence") == binding[kind + "-original"], "LEASE")
        require(original.get("owner") == "bowen" and original.get("agentNumber") == 301
                and original.get("fence") == fence and original.get("taskId") == fixed[kind + "_task"]
                and original.get("status") == "active", "ORIGINAL_LEASE")
        require(original["updatedAt"] / 1000 <= issued < original["expiresAt"] / 1000
                and abs(utc_seconds(lease["observed_at"]) - original["updatedAt"] / 1000) < 0.0001
                and abs(utc_seconds(lease["expires_at"]) - original["expiresAt"] / 1000) < 0.0001, "LEASE_VALID_AT_ISSUE")
    return subject

def authenticate():
    manifest_raw = read_regular(HERE / "source-manifest.json", 262144)
    expected_manifest = json.loads(os.environ["P196_MANIFEST_PIN"])
    exact_pin(manifest_raw, expected_manifest)
    manifest = json.loads(manifest_raw)
    require(set(manifest["files"]) == {"courier.py", "test_courier.py", "target.json"}, "SOURCE_DOMAIN")
    for name, pin in manifest["files"].items():
        exact_pin(read_regular(HERE / name, 262144), pin)
    fixed = json.loads(read_regular(HERE / "target.json", 262144))
    binding_raw = read_regular(HERE / "binding.json", 262144)
    exact_pin(binding_raw, json.loads(os.environ["P196_BINDING_PIN"]))
    binding = json.loads(binding_raw)
    require(binding.get("schema") == SCHEMA + ".binding.v1" and binding.get("source_manifest") == expected_manifest
            and set(binding) == set(CONTROL_NAMES) | {"schema", "source_manifest"}, "BINDING")
    docs = {}
    for name in CONTROL_NAMES:
        raw = read_regular(HERE / (name + ".json"), 262144)
        exact_pin(raw, binding[name])
        docs[name] = json.loads(raw)
    event = json.loads(read_regular(Path(os.environ["GITHUB_EVENT_PATH"]), 2097152))
    controller = context(fixed, os.environ, event)
    control_decision(fixed, expected_manifest, binding, docs, time.time())
    require(utc_seconds(docs["authority"]["expires_at"]) - time.time() >= 630, "AUTHORITY_REMAINING_MARGIN")
    expected = {HERE / n for n in manifest["files"]} | {HERE / "source-manifest.json", HERE / "binding.json"} | {HERE / (n + ".json") for n in CONTROL_NAMES}
    require(set(HERE.iterdir()) == expected, "EXACT_TWELVE_CONTROL_LEAVES")
    return fixed, binding, controller

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        return None

def zip_directory(raw, fixed):
    limits = fixed["limits"]
    require(len(raw) == fixed["artifact"]["bytes"] and hashlib.sha256(raw).hexdigest() == fixed["artifact"]["sha256"], "EXACT_COMPRESSED_ARCHIVE")
    # Check the bounded classic central directory before ZipFile allocates ZipInfo entries.
    trailer = raw[-65557:]
    at = trailer.rfind(b"PK\x05\x06")
    require(at >= 0 and len(trailer) - at >= 22, "ZIP_EOCD")
    fields = struct.unpack_from("<4s4H2LH", trailer, at)
    _, disk, cd_disk, disk_count, total_count, cd_size, cd_offset, comment = fields
    absolute = len(raw) - len(trailer) + at
    require(absolute + 22 + comment == len(raw) and disk == cd_disk == 0
            and disk_count == total_count and 0 < total_count <= limits["zip_entries"], "ZIP_SINGLE_DISK_COUNT")
    require(total_count != 65535 and cd_size != 0xffffffff and cd_offset != 0xffffffff
            and cd_size <= limits["zip_central_directory_bytes"] and cd_offset + cd_size == absolute, "ZIP_CENTRAL_BOUND_NO_ZIP64")
    # Bound and count central records before ZipFile constructs their objects.
    cursor, central_count = cd_offset, 0
    while cursor < absolute:
        require(cursor + 46 <= absolute and raw[cursor:cursor + 4] == b"PK\x01\x02", "ZIP_CENTRAL_RECORD")
        name_bytes, extra_bytes, comment_bytes = struct.unpack_from("<3H", raw, cursor + 28)
        cursor += 46 + name_bytes + extra_bytes + comment_bytes
        central_count += 1
        require(cursor <= absolute and central_count <= limits["zip_entries"], "ZIP_CENTRAL_RECORD_BOUND")
    require(cursor == absolute and central_count == total_count, "ZIP_PREPARSE_COUNT")
    rows, names, selected = [], set(), {}
    declared = 0
    with zipfile.ZipFile(io.BytesIO(raw), "r") as archive:
        infos = archive.infolist()
        require(len(infos) == total_count, "ZIP_CENTRAL_COUNT")
        for info in infos:
            name = info.orig_filename
            require(name == info.filename and "\0" not in name and "\\" not in name
                    and not name.startswith("/") and not re.match(r"^[A-Za-z]:", name)
                    and not any(ord(c) < 32 or ord(c) == 127 for c in name), "ZIP_MEMBER_NAME")
            canonical = name[:-1] if name.endswith("/") else name
            require(canonical and all(x not in ("", ".", "..") for x in canonical.split("/"))
                    and len(canonical.split("/")) <= 24 and len(name.encode("utf-8")) <= 4096
                    and canonical not in names, "ZIP_PATH_DUPLICATE")
            names.add(canonical)
            mode = (info.external_attr >> 16) & 0xffff
            kind = stat.S_IFMT(mode)
            require(not info.flag_bits & (1 | 64 | 8192) and info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED)
                    and kind in (0, stat.S_IFREG, stat.S_IFDIR), "ZIP_ENCRYPTED_SPECIAL_OR_METHOD")
            require((info.is_dir() == (kind == stat.S_IFDIR)) if kind else True, "ZIP_DIRECTORY_TYPE")
            require(0 <= info.header_offset < cd_offset and 0 <= info.compress_size <= len(raw)
                    and info.header_offset + 30 + info.compress_size <= cd_offset, "ZIP_MEMBER_EXTENT")
            declared += info.file_size
            require(declared <= limits["zip_declared_total_bytes"], "ZIP_DECLARED_TOTAL")
            if info.is_dir():
                require(info.file_size == 0 and info.CRC == 0, "ZIP_DIRECTORY_CONTENT")
            wanted = name in fixed["required_members"]
            row = {"path": name, "bytes": info.file_size, "compressed_bytes": info.compress_size,
                   "crc32_declared": info.CRC, "method": info.compress_type, "mode": oct(mode),
                   "selected": wanted, "whole_payload_verified": False}
            if wanted:
                require(not info.is_dir() and info.file_size <= limits["selected_member_bytes"], "SELECTED_MEMBER_BOUND")
                with archive.open(info, "r") as stream:
                    body = stream.read(limits["selected_member_bytes"] + 1)
                    require(len(body) == info.file_size and len(body) <= limits["selected_member_bytes"]
                            and stream.read(1) == b"", "SELECTED_MEMBER_COMPLETE")
                row.update(whole_payload_verified=True, identity=identity(body))
                selected[name] = body
            rows.append(row)
    require(set(selected) == set(fixed["required_members"])
            and sum(map(len, selected.values())) <= limits["selected_total_bytes"], "EXACT_THREE_MEMBERS")
    return selected, {"schema": SCHEMA + ".zip-directory.v1", "archive": identity(raw), "entries": rows,
                      "declared_expanded_bytes": declared, "selected_count": 3,
                      "unselected_payloads_extracted": 0, "unselected_crc_or_body_verified": False}

def zip_parts(raw, fixed):
    require(len(raw) == fixed["artifact"]["bytes"] and hashlib.sha256(raw).hexdigest() == fixed["artifact"]["sha256"], "OPAQUE_ZIP_IDENTITY")
    width = fixed["limits"]["zip_part_decoded_bytes"]
    require(width == 1048576, "OPAQUE_PART_WIDTH")
    rows, bodies, offset = [], {}, 0
    for index in range((len(raw) + width - 1) // width):
        chunk = raw[offset:offset + width]
        name = "original.zip.part-%04d.b64" % (index + 1)
        encoded = base64.b64encode(chunk) + b"\n"
        require(len(encoded) <= fixed["limits"]["published_body_bytes"]
                and base64.b64decode(encoded[:-1], validate=True) == chunk, "OPAQUE_PART_ROUNDTRIP")
        bodies[name] = encoded
        rows.append({"index": index + 1, "name": name, "offset": offset, "decoded": identity(chunk),
                     "stored": identity(encoded), "encoding": "canonical-base64-plus-one-LF"})
        offset += len(chunk)
    require(offset == len(raw) and len(rows) == fixed["limits"]["zip_part_count"], "OPAQUE_PART_COUNT_EXTENT")
    manifest = {"schema": SCHEMA + ".opaque-zip-parts.v1", "artifact": fixed["artifact"],
                "whole": identity(raw), "part_count": len(rows), "decoded_part_cap": width, "parts": rows,
                "reconstruction": "In index order, verify each stored identity; require exactly one final LF, remove it, strictly base64-decode and re-encode exactly, verify decoded identity and contiguous offset, concatenate with no separators, verify whole bytes/SHA256/Git blob.",
                "unselected_member_body_or_crc_verification": False}
    bodies["original.zip.parts.json"] = encode(manifest)
    require(len(bodies["original.zip.parts.json"]) <= 262144, "OPAQUE_MANIFEST_BOUND")
    return bodies, manifest

def validate_late(bodies, fixed):
    publication = json.loads(bodies["publication.json"])
    phase = json.loads(bodies["cache-publication-phase.json"])
    original = fixed["original_data"]
    require(publication.get("status") == "DIAGNOSTIC_DATA_CUSTODY_VERIFIED"
            and publication.get("created_commit") == original["commit"]
            and publication.get("created_tree") == original["tree"]
            and publication.get("error") is None and publication.get("interruption_signal") is None, "PUBLICATION_RESULT")
    ref = publication["actual_ref_readback"]
    require(ref["ref"] == "refs/heads/" + original["custody_branch"] and ref["object"]["sha"] == original["commit"], "PUBLICATION_REF")
    source = publication["source"]
    require(source == original["publication_source"], "EXACT_ORIGINAL_PUBLICATION_SOURCE")
    require(source.get("authority") == original["authority"] and source.get("binding") == original["binding"]
            and source.get("source_manifest") == original["source_manifest"], "PUBLICATION_SOURCE_PINS")
    context_doc = source["context"]
    require(context_doc["GITHUB_RUN_ID"] == str(fixed["producer"]["run_id"])
            and context_doc["GITHUB_RUN_ATTEMPT"] == "1"
            and context_doc["GITHUB_SHA"] == fixed["producer"]["head_sha"], "PUBLICATION_PRODUCER")
    log = bodies["cache-publication-phase.log"]
    require(phase.get("phase") == "cache-publication-phase" and phase.get("status") == "passed"
            and phase.get("runner_exit_code") == 0 and phase.get("returncode") == 0
            and phase.get("interruption_signal") is None, "PUBLICATION_PHASE")
    require(phase["log"].get("bytes") == len(log) and phase["log"].get("sha256") == identity(log)["sha256"]
            and phase["log"].get("stream_bytes") == len(log)
            and phase["log"].get("stream_sha256") == identity(log)["sha256"]
            and phase["log"].get("file_fsync_succeeded") is True
            and phase["log"].get("finalization") == "completed", "PUBLICATION_LOG_COMPLETE")
    require(phase["run"]["GITHUB_RUN_ID"] == str(fixed["producer"]["run_id"])
            and phase["run"]["GITHUB_RUN_ATTEMPT"] == "1"
            and phase["run"]["GITHUB_SHA"] == fixed["producer"]["head_sha"], "PHASE_PRODUCER")
    require(publication.get("full_native_acceptance") is False, "NO_NEW_NATIVE_CREDIT")
    return {"status": "EXACT_THREE_LATE_PAYLOADS_VALIDATED", "identities": {n: identity(b) for n, b in bodies.items()},
            "source": source, "publication_commit": original["commit"], "publication_tree": original["tree"],
            "official_replays_added": 0, "full_native_acceptance": False}

def git_tree(entries):
    pieces = []
    for row in sorted(entries, key=lambda x: x["path"].encode("utf-8")):
        require(row["mode"] == "100644" and row["type"] == "blob"
                and re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9._-]*", row["path"])
                and re.fullmatch(r"[a-f0-9]{40}", row["sha"]), "EXACT_FLAT_TREE")
        pieces.append(b"100644 " + row["path"].encode() + b"\0" + bytes.fromhex(row["sha"]))
    raw = b"".join(pieces)
    return hashlib.sha1(b"tree " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

class Courier:
    def __init__(self, fixed, binding, controller, root, token):
        require(16 <= len(token) <= 16384 and not any(c in token for c in "\n\r\0"), "TOKEN")
        self.fixed, self.binding, self.controller, self.root, self.token = fixed, binding, controller, root, token
        self.api_root = "https://api.github.com/repos/" + fixed["repository"]
        self.opener = urllib.request.build_opener(NoRedirect(), urllib.request.HTTPSHandler(context=ssl.create_default_context()))
        self.requests, self.zip_gets, self.delivery_gets = [], 0, 0
        self.claim = self.final = self.zip_identity = None
        self.known_blobs, self.known_trees, self.known_commits = set(), set(), set()
        self.metadata = {"/actions/runs/" + str(fixed["producer"]["run_id"]),
                         "/actions/jobs/" + str(fixed["producer"]["job_id"]),
                         "/actions/artifacts/" + str(fixed["artifact"]["id"])}

    def output(self, name, raw):
        total = sum(x.stat().st_size for x in self.root.rglob("*") if x.is_file())
        require(total + len(raw) <= self.fixed["limits"]["evidence_total_bytes"], "EVIDENCE_TOTAL")
        no_secrets(raw, self.token)
        return write_once(self.root, name, raw)

    def request(self, label, method, path, payload=None, allow404=False):
        remaining()
        refpath = "/git/refs/heads/" + self.fixed["custody_branch"]
        allowed = (method == "GET" and (path in self.metadata or path == "/git/ref/heads/" + self.fixed["custody_branch"]
                    or (path.startswith("/git/blobs/") and path.rsplit("/", 1)[1] in self.known_blobs)
                    or (path.startswith("/git/trees/") and path.rsplit("/", 1)[1] in self.known_trees)
                    or (path.startswith("/git/commits/") and path.rsplit("/", 1)[1] in self.known_commits)))
        allowed = allowed or (method == "POST" and path in ("/git/blobs", "/git/trees", "/git/commits", "/git/refs"))
        allowed = allowed or (method == "PATCH" and path == refpath and payload == {"sha": self.final, "force": False} and self.final is not None)
        require(allowed and len(self.requests) + self.zip_gets + self.delivery_gets < self.fixed["limits"]["http_calls"], "HTTP_SCOPE_BOUND")
        raw = None if payload is None else encode(payload)
        require(raw is None or len(raw) <= self.fixed["limits"]["http_json_bytes"], "REQUEST_BOUND")
        if path == "/git/refs":
            require(self.claim is not None and payload == {"ref": "refs/heads/" + self.fixed["custody_branch"], "sha": self.claim}, "ONLY_CLAIM_REF")
        request = urllib.request.Request(self.api_root + path, data=raw, method=method,
                    headers={"Authorization": "Bearer " + self.token, "Accept": "application/vnd.github+json",
                             "Accept-Encoding": "identity", "Content-Type": "application/json",
                             "User-Agent": "p196-sync-tail-recovery", "X-GitHub-Api-Version": "2022-11-28"})
        row = {"index": len(self.requests) + 1, "label": label, "method": method, "path": path, "request_identity": None if raw is None else identity(raw), "status": None, "error_type": None}
        self.requests.append(row)
        response = None
        try:
            try:
                response = self.opener.open(request, timeout=min(30, remaining()))
            except urllib.error.HTTPError as error:
                response = error
            row["status"] = response.code
            cap = self.fixed["limits"]["http_json_bytes"] if method == "GET" and path.startswith("/git/blobs/") else self.fixed["limits"]["http_small_json_bytes"]
            body = response.read(cap + 1)
            if len(body) > cap:
                row["response_complete"] = False
                row["response_prefix_identity"] = identity(body)
                self.output("http-%02d-%s-overflow-prefix.bin" % (row["index"], label), body)
                raise Stop("HTTP_RESPONSE_BOUND")
            row["response_complete"] = True
            row["response_identity"] = identity(body)
            self.output("http-%02d-%s.json" % (row["index"], label), body)
            if response.code == 404 and allow404:
                return None
            require(response.code == (201 if method == "POST" else 200), "HTTP_STATUS")
            value = json.loads(body)
            require(isinstance(value, dict), "HTTP_OBJECT")
            return value
        except BaseException as error:
            row["error_type"] = type(error).__name__
            raise
        finally:
            if response is not None:
                response.close()

    def fresh_metadata(self):
        p, a = self.fixed["producer"], self.fixed["artifact"]
        run = self.request("run", "GET", "/actions/runs/" + str(p["run_id"]))
        job = self.request("job", "GET", "/actions/jobs/" + str(p["job_id"]))
        artifact = self.request("artifact", "GET", "/actions/artifacts/" + str(a["id"]))
        require(run["id"] == p["run_id"] and run["run_attempt"] == 1 and run["head_sha"] == p["head_sha"]
                and run["status"] == "completed" and run["conclusion"] == "success", "RUN_METADATA")
        require(job["id"] == p["job_id"] and job["run_id"] == p["run_id"] and job["run_attempt"] == 1
                and job["head_sha"] == p["head_sha"] and job["status"] == "completed"
                and job["conclusion"] == "success" and job["name"] == "diagnostic", "JOB_METADATA")
        require([x["number"] for x in job["steps"]] == [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,29,30,31]
                and all(x["status"] == "completed" and x["conclusion"] == ("skipped" if x["number"] == 14 else "success")
                        for x in job["steps"]), "EXACT_NATIVE_STEP_METADATA")
        require(artifact["id"] == a["id"] and artifact["name"] == a["name"]
                and artifact["size_in_bytes"] == a["bytes"] and artifact["digest"] == "sha256:" + a["sha256"]
                and artifact["expired"] is False and artifact["created_at"] == a["created_at"]
                and artifact["expires_at"] == a["expires_at"]
                and artifact["workflow_run"]["id"] == p["run_id"]
                and artifact["workflow_run"]["head_sha"] == p["head_sha"], "ARTIFACT_METADATA")
        return {"run": identity(encode(run)), "job": identity(encode(job)), "artifact": identity(encode(artifact))}

    def objects(self, bodies, parents, message):
        require(1 <= len(bodies) <= self.fixed["limits"]["publication_files"], "PUBLISH_ROLE_COUNT")
        entries = []
        for i, (name, raw) in enumerate(sorted(bodies.items()), 1):
            no_secrets(raw, self.token)
            require(len(raw) <= self.fixed["limits"]["published_body_bytes"], "PUBLISHED_BODY_BOUND")
            pin = identity(raw)
            made = self.request("blob-%d" % i, "POST", "/git/blobs", {"encoding": "base64", "content": base64.b64encode(raw).decode("ascii")})
            require(made["sha"] == pin["git_blob"], "POSTED_BLOB")
            self.known_blobs.add(pin["git_blob"])
            observed = self.request("blob-read-%d" % i, "GET", "/git/blobs/" + pin["git_blob"])
            got = base64.b64decode("".join(observed["content"].split()), validate=True)
            require(observed["sha"] == pin["git_blob"] and observed["size"] == pin["bytes"] and got == raw, "FULL_BLOB_READBACK")
            entries.append({"path": name, "mode": "100644", "type": "blob", "sha": pin["git_blob"]})
        tree = git_tree(entries)
        require(self.request("tree", "POST", "/git/trees", {"tree": entries})["sha"] == tree, "POSTED_TREE")
        self.known_trees.add(tree)
        tr = self.request("tree-read", "GET", "/git/trees/" + tree)
        normal = lambda rows: sorted(({k: x[k] for k in ("path", "mode", "type", "sha")} for x in rows), key=lambda x: x["path"])
        require(tr.get("truncated") is False and git_tree(tr["tree"]) == tree and normal(tr["tree"]) == normal(entries), "FULL_TREE_READBACK")
        commit = self.request("commit", "POST", "/git/commits", {"message": message, "tree": tree, "parents": parents})["sha"]
        require(re.fullmatch(r"[a-f0-9]{40}", commit), "COMMIT_ID")
        self.known_commits.add(commit)
        obj = self.request("commit-read", "GET", "/git/commits/" + commit)
        require(obj["sha"] == commit and obj["tree"]["sha"] == tree and [x["sha"] for x in obj["parents"]] == parents, "COMMIT_READBACK")
        return commit, tree

    def durable_claim(self, bound):
        require(self.request("absent-custody", "GET", "/git/ref/heads/" + self.fixed["custody_branch"], allow404=True) is None, "CUSTODY_NOT_ABSENT")
        raw = encode({"schema": SCHEMA + ".exclusive-new-recovery-claim.v1", "bound": bound,
                      "producer": self.fixed["producer"], "artifact": self.fixed["artifact"],
                      "new_budget": self.fixed["new_recovery_budget"], "old_budget": self.fixed["old_budget"],
                      "original_request_issued_at_claim": False, "native_execution": False})
        require(len(raw) <= 262144, "CLAIM_BODY_BOUND")
        self.output("claim.json", raw)
        self.claim, tree = self.objects({"claim.json": raw}, [], "Reserve one distinct exact synchronous diagnostic artifact recovery")
        self.request("claim-ref", "POST", "/git/refs", {"ref": "refs/heads/" + self.fixed["custody_branch"], "sha": self.claim})
        got = self.request("claim-ref-read", "GET", "/git/ref/heads/" + self.fixed["custody_branch"])
        require(got["object"]["sha"] == self.claim, "DURABLE_CLAIM_READBACK")
        return tree

    def download(self):
        require(self.claim is not None and self.zip_gets == self.delivery_gets == 0, "ONE_NEW_ARTIFACT_REQUEST")
        endpoint = self.api_root + "/actions/artifacts/" + str(self.fixed["artifact"]["id"]) + "/zip"
        self.output("original-request.json", encode({"schema": SCHEMA + ".request-intent.v1",
            "new_authority": self.binding["authority"], "claim_commit": self.claim,
            "endpoint": endpoint, "maximum": 1, "automatic_retry": False, "old_LOG_budget_reopened": False}))
        require(len(self.requests) + self.zip_gets + self.delivery_gets < self.fixed["limits"]["http_calls"], "ORIGINAL_HTTP_BOUND")
        self.zip_gets = 1
        request = urllib.request.Request(endpoint, method="GET", headers={
            "Authorization": "Bearer " + self.token, "Accept": "application/vnd.github+json",
            "Accept-Encoding": "identity", "User-Agent": "p196-sync-tail-recovery",
            "X-GitHub-Api-Version": "2022-11-28"})
        try:
            response = self.opener.open(request, timeout=min(30, remaining()))
        except urllib.error.HTTPError as error:
            response = error
        try:
            self.output("original-response.json", encode({"request": 1, "status": response.code, "redirect_url_retained": False}))
            require(response.code == 302, "ORIGINAL_REDIRECT_STATUS")
            location = response.headers.get("Location")
            require(isinstance(location, str) and len(location) <= 16384, "ONE_REDIRECT")
        finally:
            response.close()
        parts = urllib.parse.urlsplit(location)
        require(parts.scheme == "https" and parts.port in (None, 443)
                and parts.username is None and parts.password is None and not parts.fragment
                and parts.hostname is not None and re.fullmatch(r"[a-z0-9.-]+", parts.hostname)
                and any(parts.hostname.endswith(suffix) for suffix in ALLOWED_DOWNLOAD_SUFFIXES)
                and not any(ord(c) < 32 or ord(c) == 127 for c in location), "SIGNED_DELIVERY_SCOPE")
        require(len(self.requests) + self.zip_gets + self.delivery_gets < self.fixed["limits"]["http_calls"], "DELIVERY_HTTP_BOUND")
        self.delivery_gets = 1
        request = urllib.request.Request(location, method="GET", headers={
            "Accept": "application/octet-stream", "Accept-Encoding": "identity", "User-Agent": "p196-sync-tail-recovery"})
        location = None
        try:
            response = self.opener.open(request, timeout=min(30, remaining()))
        except urllib.error.HTTPError as error:
            response = error
        raw_path = self.root / "original.zip.prefix"
        count, digest, started = 0, hashlib.sha256(), time.monotonic()
        try:
            self.output("delivery-response.json", encode({"request": 1, "status": response.code, "private_url_retained": False}))
            require(response.code == 200 and response.headers.get("Content-Encoding", "identity") == "identity", "DELIVERY_STATUS_ENCODING")
            require(response.headers.get("Content-Length") in (None, str(self.fixed["artifact"]["bytes"])), "DELIVERY_DECLARED_SIZE")
            fd = os.open(raw_path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
            try:
                with os.fdopen(fd, "wb", closefd=False) as f:
                    while True:
                        remaining()
                        require(time.monotonic() - started <= self.fixed["limits"]["download_seconds"], "DOWNLOAD_DEADLINE")
                        block = response.read(min(65536, self.fixed["artifact"]["bytes"] - count + 1))
                        require(time.monotonic() - started <= self.fixed["limits"]["download_seconds"], "DOWNLOAD_DEADLINE")
                        if not block:
                            break
                        require(count + len(block) <= self.fixed["artifact"]["bytes"], "COMPRESSED_BOUND")
                        require(f.write(block) == len(block), "ARCHIVE_SHORT_WRITE")
                        digest.update(block)
                        count += len(block)
                    f.flush()
                    os.fsync(fd)
            finally:
                os.close(fd)
            require(count == self.fixed["artifact"]["bytes"] and digest.hexdigest() == self.fixed["artifact"]["sha256"], "EXACT_DOWNLOAD_SIZE_HASH")
        finally:
            response.close()
        raw = read_regular(raw_path, self.fixed["artifact"]["bytes"])
        require(len(raw) == count and hashlib.sha256(raw).hexdigest() == digest.hexdigest(), "WHOLE_ARCHIVE_READBACK")
        self.zip_identity = identity(raw)
        # Preserve the exact compressed bytes; only the three selected members will be inflated.
        raw_path.rename(self.root / "original.zip")
        self.output("opaque-original.json", encode({"schema": SCHEMA + ".opaque-original.v1",
            "artifact": self.fixed["artifact"], "identity": self.zip_identity,
            "original_ZIP_requests": 1, "signed_delivery_requests": 1,
            "same_repository_authenticated_artifact_backup": True, "unselected_payloads_validated": False}))
        return raw

def prepare_delivery(courier, raw, bound):
    fixed = courier.fixed
    opaque_bodies, opaque_manifest = zip_parts(raw, fixed)
    for name, body in opaque_bodies.items():
        courier.output(name, body)
    selected, directory, outcome, error = {}, None, None, None
    try:
        selected, directory = zip_directory(raw, fixed)
        require(len(encode(directory)) <= 1048576, "PUBLISHED_DIRECTORY_BOUND")
        for body in selected.values():
            no_secrets(body, courier.token)
    except BaseException as exc:
        error = str(exc) if isinstance(exc, Stop) else type(exc).__name__
        selected, directory = {}, None
    if directory is not None:
        for name, body in selected.items():
            courier.output(name, body)
        courier.output("zip-directory.json", encode(directory))
        try:
            outcome = validate_late(selected, fixed)
        except BaseException as exc:
            error = str(exc) if isinstance(exc, Stop) else type(exc).__name__
    valid = outcome is not None and error is None
    report = {"schema": SCHEMA + ".recovery.v1",
              "status": "EXACT_LATE_DATA_BEFORE_PUBLICATION" if valid else "OPAQUE_ARCHIVE_LATE_VALIDATION_FAILED",
              "bound": bound, "artifact": fixed["artifact"], "archive": courier.zip_identity,
              "claim_commit": courier.claim, "outcome": outcome, "late_validation_error": error,
              "opaque_parts_manifest": identity(opaque_bodies["original.zip.parts.json"]),
              "original_ZIP_requests": courier.zip_gets, "signed_delivery_requests": courier.delivery_gets,
              "old_budget": fixed["old_budget"], "new_budget": fixed["new_recovery_budget"],
              "native_invocations": 0, "official_replays_added": 0,
              "future_publication": None, "future_artifact_upload": None}
    require(len(encode(report)) <= 262144, "RECOVERY_REPORT_BOUND")
    courier.output("recovery.json", encode(report))
    bodies = dict(opaque_bodies)
    bodies.update(selected)
    for name in ("recovery.json", "original-request.json", "claim.json"):
        bodies[name] = read_regular(courier.root / name, 1048576)
    if directory is not None:
        bodies["zip-directory.json"] = read_regular(courier.root / "zip-directory.json", 1048576)
    domain = fixed["durable_git_outputs"] if directory is not None else fixed["opaque_failure_git_outputs"]
    require(set(bodies) == set(domain) and len(bodies) <= fixed["limits"]["publication_files"], "EXACT_FINAL_CUSTODY_DOMAIN")
    return bodies, valid, error

def bounded_download(courier):
    signal.setitimer(signal.ITIMER_REAL, min(courier.fixed["limits"]["download_seconds"], remaining()))
    try:
        return courier.download()
    finally:
        signal.setitimer(signal.ITIMER_REAL, remaining())

def run():
    fixed, binding, controller = authenticate()
    require(os.environ.get("GITHUB_TOKEN"), "TOKEN_REQUIRED_ONLY_IN_COURIER_STEP")
    token = os.environ.pop("GITHUB_TOKEN")
    temp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    parent = temp / "p196-transducer-sync-tail-recovery"
    require(parent.is_dir() and not parent.is_symlink(), "INITIALIZED_EVIDENCE_PARENT")
    root = parent / "courier"
    require(not root.exists() and not root.is_symlink(), "NEW_EVIDENCE_DIRECTORY")
    root.mkdir(mode=0o700)
    courier = Courier(fixed, binding, controller, root, token)
    status, code, error, selected, directory = "FAILED", 1, None, None, None
    try:
        bound = {"manifest": json.loads(os.environ["P196_MANIFEST_PIN"]), "binding": identity(read_regular(HERE / "binding.json", 262144)),
                 "controller": controller, "run_id": os.environ["GITHUB_RUN_ID"], "attempt": "1"}
        courier.output("binding-observation.json", encode(bound))
        courier.fresh_metadata()
        courier.durable_claim(bound)
        raw = bounded_download(courier)
        bodies, late_valid, late_error = prepare_delivery(courier, raw, bound)
        del raw
        courier.final, tree = courier.objects(bodies, [courier.claim], "Retain exact opaque ZIP parts and three synchronous diagnostic receipts")
        before = courier.request("pre-final-ref", "GET", "/git/ref/heads/" + fixed["custody_branch"])
        require(before["object"]["sha"] == courier.claim, "CLAIM_EXPECTED_HEAD")
        updated = courier.request("final-ref", "PATCH", "/git/refs/heads/" + fixed["custody_branch"], {"sha": courier.final, "force": False})
        require(updated["object"]["sha"] == courier.final, "FINAL_REF_RESULT")
        observed = courier.request("final-ref-read", "GET", "/git/ref/heads/" + fixed["custody_branch"])
        require(observed["object"]["sha"] == courier.final and observed["ref"] == "refs/heads/" + fixed["custody_branch"], "FINAL_REF_READBACK")
        if late_valid:
            status, code = "EXACT_THREE_LATE_PAYLOADS_GIT_CUSTODY_VERIFIED", 0
        else:
            status, code, error = "OPAQUE_ARCHIVE_CUSTODY_VERIFIED_LATE_RECEIPTS_FAILED", 1, late_error
    except BaseException as exc:
        error = str(exc) if isinstance(exc, Stop) else type(exc).__name__
    finally:
        summary = {"schema": SCHEMA + ".terminal.v1", "status": status, "error": error,
                   "claim_commit": courier.claim, "final_commit": courier.final,
                   "artifact_id": fixed["artifact"]["id"], "original_ZIP_requests": courier.zip_gets,
                   "signed_delivery_requests": courier.delivery_gets,
                   "original_LOG_requests": 0, "automatic_retries": 0,
                   "native_invocations": 0, "official_replays_added": 0, "returncode": code,
                   "opaque_original_verified": courier.zip_identity is not None}
        try:
            courier.output("network-journal.json", encode(courier.requests))
            courier.output("terminal.json", encode(summary))
            small = json.dumps(summary, sort_keys=True, separators=(",", ":"))
            require(len(("P196_SYNC_TAIL_RECOVERY_V1 " + small + "\n").encode()) <= fixed["limits"]["summary_bytes"], "SMALL_TERMINAL_BOUND")
            no_secrets(small.encode(), token)
            print("P196_SYNC_TAIL_RECOVERY_V1 " + small, flush=True)
        except BaseException:
            code = 1
        token = ""
    return code

def main():
    require(len(sys.argv) == 2 and sys.argv[1] in ("check", "run"), "ONE_MODE")
    if sys.argv[1] == "check":
        fixed, binding, controller = authenticate()
        print(json.dumps({"status": "SOURCE_CONTROLS_AUTHENTICATED", "controller": controller,
                          "original_requests": 0, "native_invocations": 0}, sort_keys=True))
        return 0
    for signum in (signal.SIGTERM, signal.SIGINT, signal.SIGALRM):
        signal.signal(signum, interrupt)
    signal.setitimer(signal.ITIMER_REAL, remaining())
    return run()

if __name__ == "__main__":
    raise SystemExit(main())

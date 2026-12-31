#!/usr/bin/env python3
"""Read one fixed diagnostic artifact once and preserve complete original bytes."""
import base64
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import resource
import signal
import stat
import urllib.error
import urllib.parse
import urllib.request
import zipfile

ARTIFACT = 18306548997
RUN = 52909749273
HEAD = "f344d82c5fd1af2d92c62a31133c7db412bcb365"
NAME = "p196-synthetic-fixtures-52909749273-1"
EXPECTED_BYTES = 13231
EXPECTED_SHA256 = "0620aa2e55258df34cd0fba8bd9b8a600fa89d3e97c25cae95ca2f713fb7c7fa"
API = "https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/" + str(ARTIFACT)
OUT = Path(os.environ["RUNNER_TEMP"]) / "p196-synthetic-original-recovery"
OUT.mkdir(mode=0o700, exist_ok=False)

for kind, value in ((resource.RLIMIT_AS, 536870912), (resource.RLIMIT_CPU, 90),
                    (resource.RLIMIT_FSIZE, 4194304), (resource.RLIMIT_CORE, 0)):
    resource.setrlimit(kind, (value, value))
signal.alarm(120)

def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def emit(kind, value):
    print("P196_ORIGINAL_" + kind + " " + json.dumps(value, separators=(",", ":")), flush=True)

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

opener = urllib.request.build_opener(NoRedirect)
headers = {"Authorization": "Bearer " + os.environ["P196_GITHUB_TOKEN"],
           "Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28",
           "User-Agent": "p196-fixed-diagnostic-artifact-reader"}
state = {"schema": "p196.organization.synthetic-original-recovery.v1", "status": "FAILED",
         "artifact_id": ARTIFACT, "run_id": RUN, "head_sha": HEAD,
         "metadata_requests": 0, "original_archive_requests": 0, "storage_requests": 0,
         "native_execution": False, "production_authority": None, "ref_writes": 0}
try:
    state["metadata_requests"] += 1
    with opener.open(urllib.request.Request(API, headers=headers), timeout=30) as response:
        metadata_raw = response.read(65537)
    if len(metadata_raw) > 65536:
        raise ValueError("metadata size bound")
    metadata = json.loads(metadata_raw)
    if not (metadata["id"] == ARTIFACT and metadata["name"] == NAME
            and metadata["size_in_bytes"] == EXPECTED_BYTES and metadata["expired"] is False
            and metadata["digest"] == "sha256:" + EXPECTED_SHA256
            and metadata["workflow_run"]["id"] == RUN
            and metadata["workflow_run"]["head_sha"] == HEAD):
        raise ValueError("original artifact metadata mismatch")
    emit("METADATA", {"identity": pin(metadata_raw), "base64": base64.b64encode(metadata_raw).decode()})
    state["original_archive_requests"] += 1
    try:
        response = opener.open(urllib.request.Request(API + "/zip", headers=headers), timeout=30)
    except urllib.error.HTTPError as redirect:
        if redirect.code not in (301, 302, 303, 307, 308):
            raise
        location = redirect.headers.get("Location", "")
        target = urllib.parse.urlsplit(location)
        host = target.hostname or ""
        if (target.scheme != "https" or target.username or target.password or target.port not in (None, 443)
                or not (host.endswith(".blob.core.windows.net") or host.endswith(".githubusercontent.com")
                        or host.endswith(".actions.githubusercontent.com"))):
            raise ValueError("unexpected artifact storage host")
        state["storage_requests"] += 1
        response = opener.open(urllib.request.Request(location, headers={"User-Agent": headers["User-Agent"]}), timeout=30)
    with response:
        raw = response.read(EXPECTED_BYTES + 1)
    if len(raw) != EXPECTED_BYTES or hashlib.sha256(raw).hexdigest() != EXPECTED_SHA256:
        raise ValueError("complete original ZIP identity mismatch")
    (OUT / "original.zip").write_bytes(raw)
    emit("ZIP", {"identity": pin(raw), "base64": base64.b64encode(raw).decode()})
    rows = []
    total = 0
    seen = set()
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        entries = archive.infolist()
        if len(entries) > 64:
            raise ValueError("archive member count bound")
        for entry in entries:
            path = PurePosixPath(entry.filename)
            if (entry.filename in seen or not entry.filename or path.is_absolute()
                    or ".." in path.parts or "\\" in entry.filename or entry.flag_bits & 1):
                raise ValueError("invalid archive member")
            seen.add(entry.filename)
            mode = entry.external_attr >> 16
            if stat.S_ISLNK(mode):
                raise ValueError("archive symlink")
            if entry.is_dir():
                continue
            total += entry.file_size
            if entry.file_size > 1048576 or total > 2097152:
                raise ValueError("uncompressed original bound")
            member = archive.read(entry)
            if len(member) != entry.file_size:
                raise ValueError("complete member length")
            row = {"path": entry.filename, "identity": pin(member), "crc32": entry.CRC,
                   "base64": base64.b64encode(member).decode()}
            rows.append(row)
            emit("MEMBER", row)
    state.update(status="RECOVERED_COMPLETE_ORIGINAL", archive=pin(raw),
                 members=len(rows), uncompressed_bytes=total,
                 member_identities=[{"path": row["path"], "identity": row["identity"], "crc32": row["crc32"]} for row in rows])
except BaseException as exc:
    state["failure"] = {"type": type(exc).__name__, "message": str(exc)}
finally:
    (OUT / "receipt.json").write_text(json.dumps(state, indent=2) + "\n")
    emit("RECEIPT", state)
signal.alarm(0)
raise SystemExit(0 if state["status"] == "RECOVERED_COMPLETE_ORIGINAL" else 1)

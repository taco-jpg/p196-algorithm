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

ARTIFACT = 18312040674
RUN = 52882675665
HEAD = "57663e160bcb5b699ee6a0e520456dfc02141c2d"
NAME = "final-integrated-migration-52882675665-1"
EXPECTED_BYTES = 1794420
EXPECTED_SHA256 = "e35cf0c6a1ba421f20cd00d844ad66c896248ede5f998efd92c4994685df0b61"
API = "https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/" + str(ARTIFACT)
OUT = Path(os.environ["RUNNER_TEMP"]) / "p196-native-original-data-recovery"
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

CHUNK_BYTES = 30720
SELECTED_MEMBER_LIMIT = 2097152
SELECTED_TOTAL_LIMIT = 4194304
SELECTED_NAMES = {
    "canonical-verification.json", "native-build-capture.json",
    "native-build.stdout", "native-build.stderr",
    "durable-progress-preflight.json", "durable-progress-capture.json",
    "durable-progress-capture-phase.json", "durable-progress-capture-phase.log",
    "cache-save-guard.json", "cache-save-phase.json", "cache-save-phase.log",
    "job-outcomes.json", "final-verification.json", "final-report-binding.json",
    "compiler-policy-tests.json", "current-full-tests.json", "durable-progress-tests.json",
}

def emit_payload(role, raw):
    identity = pin(raw)
    parts = (len(raw) + CHUNK_BYTES - 1) // CHUNK_BYTES
    emit("PAYLOAD_BEGIN", {"role": role, "identity": identity, "parts": parts,
                           "chunk_bytes": CHUNK_BYTES})
    for index in range(parts):
        offset = index * CHUNK_BYTES
        chunk = raw[offset:offset + CHUNK_BYTES]
        emit("PAYLOAD_PART", {"role": role, "index": index, "offset": offset,
                              "identity": pin(chunk),
                              "base64": base64.b64encode(chunk).decode()})
    emit("PAYLOAD_END", {"role": role, "identity": identity, "parts": parts})

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

opener = urllib.request.build_opener(NoRedirect)
headers = {"Authorization": "Bearer " + os.environ["P196_GITHUB_TOKEN"],
           "Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28",
           "User-Agent": "p196-fixed-diagnostic-artifact-reader"}
state = {"schema": "p196.organization.native-original-data-recovery.v1", "status": "FAILED",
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
    emit_payload("original-zip", raw)
    rows = []
    total = 0
    selected_bytes = 0
    selected_payloads = []
    archive_only_selected = []
    seen = set()
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        entries = archive.infolist()
        if len(entries) > 128:
            raise ValueError("archive member count bound")
        for entry in entries:
            path = PurePosixPath(entry.filename)
            if (entry.filename in seen or not entry.filename or path.is_absolute()
                    or ".." in path.parts or "\\" in entry.filename or entry.flag_bits & 1):
                raise ValueError("invalid archive member")
            seen.add(entry.filename)
            mode = entry.external_attr >> 16
            if stat.S_ISLNK(mode) or (stat.S_IFMT(mode) not in (0, stat.S_IFREG, stat.S_IFDIR)):
                raise ValueError("archive special file")
            total += entry.file_size
            if entry.file_size > 67108864 or total > 268435456:
                raise ValueError("uncompressed original bound")
            member = archive.read(entry)
            if len(member) != entry.file_size:
                raise ValueError("complete member length")
            row = {"path": entry.filename, "identity": pin(member), "crc32": entry.CRC,
                   "compressed_bytes": entry.compress_size, "compression": entry.compress_type,
                   "header_offset": entry.header_offset, "mode": mode, "directory": entry.is_dir()}
            rows.append(row)
            emit("MEMBER_DESCRIPTOR", row)
            if not entry.is_dir() and path.name in SELECTED_NAMES:
                if len(member) <= SELECTED_MEMBER_LIMIT and selected_bytes + len(member) <= SELECTED_TOTAL_LIMIT:
                    emit_payload("member:" + entry.filename, member)
                    selected_payloads.append({"path": entry.filename, "identity": pin(member)})
                    selected_bytes += len(member)
                else:
                    archive_only_selected.append({"path": entry.filename, "identity": pin(member),
                                                  "reason": "Whole payload retained in the complete original archive; bounded diagnostic export omitted."})
    state.update(status="RECOVERED_COMPLETE_ORIGINAL_DATA_ONLY", archive=pin(raw),
                 whole_archive_emitted=True, complete_member_CRC_reads=len(rows),
                 selected_payloads=selected_payloads, selected_payload_bytes=selected_bytes,
                 selected_members_only_in_archive=archive_only_selected,
                 native_acceptance=False, original_attempt_status="FAILED",
                 members=len(rows), uncompressed_bytes=total,
                 member_identities=[{"path": row["path"], "identity": row["identity"], "crc32": row["crc32"], "directory": row["directory"]} for row in rows])
except BaseException as exc:
    state["failure"] = {"type": type(exc).__name__, "message": str(exc)}
finally:
    (OUT / "receipt.json").write_text(json.dumps(state, indent=2) + "\n")
    emit("RECEIPT", state)
signal.alarm(0)
raise SystemExit(0 if state["status"] == "RECOVERED_COMPLETE_ORIGINAL_DATA_ONLY" else 1)

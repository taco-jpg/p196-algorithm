#!/usr/bin/env python3
"""Read one fixed failed FULL artifact as inert data; never execute archive members."""
import argparse
import base64
import datetime
import hashlib
import io
import json
import math
import os
from pathlib import Path
import re
import resource
import shutil
import signal
import stat
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile
import zlib

EXPECTED_INPUT_TEXT = "{\n  \"schema\": \"p196.full-failure-log-custody.input.v1\",\n  \"repository\": \"taco-jpg/p196-algorithm\",\n  \"repository_id\": 1417407400,\n  \"branch\": \"maintenance/subject-migration-final-full301-f23-f25-r1\",\n  \"workflow_path\": \".github/workflows/subject-migration-final.yml\",\n  \"control_parent\": \"3a7e04886ae988a51a3f3a8ed32e81fb836f179f\",\n  \"producer\": {\n    \"run_id\": 52593138768,\n    \"attempt\": 1,\n    \"job_id\": 162739530587,\n    \"job_name\": \"native\",\n    \"head\": \"772a923d3164cf2282b31a2e232bd77743b14d4b\",\n    \"tree\": \"06221435a0eb6553e4815dbc5bbb0c72d5781fea\",\n    \"run_conclusion\": \"failure\",\n    \"job_conclusion\": \"failure\",\n    \"expected_steps\": [\n      {\n        \"number\": 1,\n        \"name\": \"Set up job\",\n        \"status\": \"completed\",\n        \"conclusion\": \"success\"\n      },\n      {\n        \"number\": 2,\n        \"name\": \"Initialize original evidence and job-local runtime\",\n        \"status\": \"completed\",\n        \"conclusion\": \"success\"\n      },\n      {\n        \"number\": 3,\n        \"name\": \"Check out immutable control source\",\n        \"status\": \"completed\",\n        \"conclusion\": \"success\"\n      },\n      {\n        \"number\": 4,\n        \"name\": \"Authenticate controller before execution\",\n        \"status\": \"completed\",\n        \"conclusion\": \"success\"\n      },\n      {\n        \"number\": 5,\n        \"name\": \"Run finite synthetic compiler-policy boundary tests\",\n        \"status\": \"completed\",\n        \"conclusion\": \"success\"\n      },\n      {\n        \"number\": 6,\n        \"name\": \"Check out the exact final integrated candidate\",\n        \"status\": \"completed\",\n        \"conclusion\": \"success\"\n      },\n      {\n        \"number\": 7,\n        \"name\": \"Restore only the exact original same-policy build cache\",\n        \"status\": \"completed\",\n        \"conclusion\": \"success\"\n      },\n      {\n        \"number\": 8,\n        \"name\": \"Authenticate complete source and restored build progress\",\n        \"status\": \"completed\",\n        \"conclusion\": \"success\"\n      },\n      {\n        \"number\": 9,\n        \"name\": \"Install elan for the job-local pinned toolchain\",\n        \"status\": \"completed\",\n        \"conclusion\": \"success\"\n      },\n      {\n        \"number\": 10,\n        \"name\": \"Prepare official compiler and bounded kernel checker\",\n        \"status\": \"completed\",\n        \"conclusion\": \"success\"\n      },\n      {\n        \"number\": 11,\n        \"name\": \"Recheck exact source and runtime before the full phase\",\n        \"status\": \"completed\",\n        \"conclusion\": \"success\"\n      },\n      {\n        \"number\": 12,\n        \"name\": \"Run the actual complete final verifier\",\n        \"status\": \"completed\",\n        \"conclusion\": \"failure\"\n      },\n      {\n        \"number\": 13,\n        \"name\": \"Check all five complete literal type and axiom audits freshly\",\n        \"status\": \"completed\",\n        \"conclusion\": \"skipped\"\n      },\n      {\n        \"number\": 14,\n        \"name\": \"Bind original full report to unchanged final source\",\n        \"status\": \"completed\",\n        \"conclusion\": \"skipped\"\n      },\n      {\n        \"number\": 15,\n        \"name\": \"Guard progress preservation after success or failure\",\n        \"status\": \"completed\",\n        \"conclusion\": \"success\"\n      },\n      {\n        \"number\": 16,\n        \"name\": \"Save exact current source-bound progress after the attempted FULL\",\n        \"status\": \"completed\",\n        \"conclusion\": \"success\"\n      },\n      {\n        \"number\": 17,\n        \"name\": \"Preserve actual step outcomes\",\n        \"status\": \"completed\",\n        \"conclusion\": \"success\"\n      },\n      {\n        \"number\": 18,\n        \"name\": \"Preserve original report, receipts and raw logs\",\n        \"status\": \"completed\",\n        \"conclusion\": \"success\"\n      },\n      {\n        \"number\": 35,\n        \"name\": \"Post Check out the exact final integrated candidate\",\n        \"status\": \"completed\",\n        \"conclusion\": \"success\"\n      },\n      {\n        \"number\": 36,\n        \"name\": \"Post Check out immutable control source\",\n        \"status\": \"completed\",\n        \"conclusion\": \"success\"\n      },\n      {\n        \"number\": 37,\n        \"name\": \"Complete job\",\n        \"status\": \"completed\",\n        \"conclusion\": \"success\"\n      }\n    ]\n  },\n  \"artifact\": {\n    \"id\": 18178959629,\n    \"name\": \"final-integrated-migration-52593138768-1\",\n    \"bytes\": 6646032,\n    \"sha256\": \"201554815d5b4a4815cb087cb654bdeb3cc03f0d6277fb4e3ec9ab92206555a9\",\n    \"created_at\": \"2026-12-29T20:26:01Z\",\n    \"expires_at\": \"2027-01-28T20:26:00Z\"\n  },\n  \"historical_original_log\": {\n    \"git_blob\": \"316b89d77c5c3033cc6fdceb028d40424d814996\",\n    \"bytes\": 606981,\n    \"sha256\": \"2c2d62bb1b76e4af3bb2a901f142f66f595a995e604542214c7e117c444eafa9\"\n  },\n  \"original_budget\": {\n    \"prior_zip\": 0,\n    \"new_zip_max\": 1,\n    \"prior_log\": 1,\n    \"new_log_max\": 0,\n    \"cumulative_zip_max\": 1,\n    \"cumulative_log_max\": 1,\n    \"retries\": 0\n  },\n  \"diagnostic_roles\": {\n    \"required\": [\n      \"canonical-verification.json\",\n      \"canonical-verification.log\"\n    ],\n    \"optional\": [\n      \"final-verification.json\",\n      \"job-outcomes.json\"\n    ],\n    \"stdout_stderr\": \"Original run_phase.py merged stderr into its complete .log; no separate stderr is invented.\"\n  },\n  \"limits\": {\n    \"archive_bytes\": 8388608,\n    \"entries\": 128,\n    \"member_bytes\": 16777216,\n    \"expanded_bytes\": 67108864,\n    \"diagnostics_bytes\": 16777216,\n    \"metadata_response_bytes\": 1048576,\n    \"metadata_gets\": 8,\n    \"original_zip_gets\": 1,\n    \"signed_delivery_gets\": 1,\n    \"http_timeout_seconds\": 30,\n    \"delivery_seconds\": 90,\n    \"work_seconds\": 480,\n    \"total_seconds\": 540,\n    \"CPU_seconds\": 180,\n    \"address_space_bytes\": 1073741824,\n    \"stack_bytes\": 67108864,\n    \"output_file_bytes\": 33554432,\n    \"application_log_bytes\": 32505856,\n    \"job_log_bytes\": 33554432,\n    \"raw_chunk_bytes\": 24576,\n    \"minimum_free_bytes\": 268435456,\n    \"metadata_total_bytes\": 262144,\n    \"inventory_bytes\": 262144,\n    \"receipt_bytes\": 65536,\n    \"max_carrier_files\": 10,\n    \"max_local_output_files\": 12\n  },\n  \"native_acceptance\": false,\n  \"current_root_source_review\": null,\n  \"current_independent_source_review\": null,\n  \"authority\": null\n}\n"
INPUT = json.loads(EXPECTED_INPUT_TEXT)
INPUT_PIN = {"bytes":6105,"sha256":"5f0bb67bdfd767a011a10c0088f06bf655c3e9ed2f945de0574e3ea4455abed8","git_blob":"c5dc1ed2c1370aa476322b68c9541b26b3526e32"}
REPOSITORY = INPUT["repository"]
API = "https://api.github.com/repos/" + REPOSITORY
MARKER = "P196-FULL-CUSTODY-V1 "
SECRET_PATTERN = re.compile(rb"(?:\bgh[pousr]_[A-Za-z0-9]{20,}|\bgithub_pat_[A-Za-z0-9_]{20,}|[?&](?:sig|X-Amz-Signature)=[^&\s\"'<>]+)", re.I)
ALLOWED_DOWNLOAD_SUFFIXES = (".blob.core.windows.net", ".actions.githubusercontent.com")

class Stop(Exception):
    pass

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

def parents_under(root, path):
    require(path.is_relative_to(root) and path != root, "OUTPUT_OUTSIDE_ROOT")
    current = root
    for part in path.relative_to(root).parts[:-1]:
        require(part not in ("", ".", ".."), "OUTPUT_COMPONENT")
        current = current / part
        try:
            current.mkdir(mode=0o700)
        except FileExistsError:
            pass
        observed = current.lstat()
        require(stat.S_ISDIR(observed.st_mode) and not current.is_symlink()
                and observed.st_uid == os.getuid(), "OUTPUT_PARENT_UNSAFE")

def write_new(root, path, data, mode=0o644):
    parents_under(root, path)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, mode)
    try:
        with os.fdopen(fd, "wb", closefd=False) as stream:
            stream.write(data)
            stream.flush()
            os.fsync(fd)
        os.fchmod(fd, mode)
    finally:
        os.close(fd)
    require(read_regular(path, len(data)) == data, "NEW_FILE_READBACK")
    return {"path": str(path), "mode": format(mode, "04o"), **identity(data)}

def write_json(root, path, value):
    return write_new(root, path, encode(value))

def no_secrets(data, token):
    require(not token or token.encode("utf-8") not in data, "PRIVATE_TOKEN_DETECTED")
    require(not token or base64.b64encode(("x-access-token:" + token).encode("utf-8")) not in data, "PRIVATE_ENCODED_TOKEN_DETECTED")
    require(SECRET_PATTERN.search(data) is None, "PRIVATE_URL_OR_TOKEN_DETECTED")

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        return None

def safe_error(error):
    if isinstance(error, Stop) and re.fullmatch("[A-Z0-9_]+", str(error)):
        return str(error)
    return type(error).__name__

def signal_stop(number, frame):
    raise Stop("SIGNAL_" + str(number))


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("ascii")

def parse_json(data):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "JSON_DUPLICATE_KEY")
            result[key] = value
        return result
    def constant(value):
        raise Stop("JSON_NONFINITE")
    return json.loads(data.decode("utf-8"), object_pairs_hook=pairs, parse_constant=constant)

def timestamp(value):
    require(isinstance(value, str) and re.fullmatch(r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ", value), "UTC_TIMESTAMP")
    return datetime.datetime.strptime(value, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=datetime.timezone.utc).timestamp()

def pin_shape(value):
    return (isinstance(value, dict) and set(value) == {"git_blob", "bytes", "sha256"}
            and type(value["bytes"]) is int and 0 < value["bytes"] <= 16 * 1024**2
            and isinstance(value["git_blob"], str) and re.fullmatch("[0-9a-f]{40}", value["git_blob"])
            and isinstance(value["sha256"], str) and re.fullmatch("[0-9a-f]{64}", value["sha256"]))

def validate_grant(grant, now, helper_pin):
    require(set(grant) == {"schema", "enabled", "authorizer", "action", "repository", "branch",
        "control_parent", "input", "helper", "source_packet", "Root_source_review",
        "independent_source_review", "Root_INPUT", "ownership", "issued_at", "expires_at",
        "nonce", "original_budget", "one_activation_only", "one_run_attempt_only",
        "repository_writes", "native_commands", "downloaded_member_execution", "reset_old_grants",
        "actual_controller", "actual_run"}, "GRANT_FIELDS")
    require(grant["schema"] == "p196.full-failure-log-custody.grant.v1"
            and grant["enabled"] is True and grant["authorizer"] == "/root"
            and grant["action"] == "COLLECT_ONE_FIXED_FAILED_FULL_ARTIFACT_DATA_ONLY", "GRANT_DISABLED_OR_SCOPE")
    for key in ("repository", "branch", "control_parent", "original_budget"):
        require(grant[key] == INPUT[key], "GRANT_FIXED_SCOPE")
    require(grant["input"] == INPUT_PIN and grant["helper"] == helper_pin, "GRANT_SOURCE_PINS")
    for key in ("source_packet", "Root_source_review", "independent_source_review", "Root_INPUT"):
        require(pin_shape(grant[key]), "GENUINE_SOURCE_SELECTION_UNBOUND")
    owner = grant["ownership"]
    require(isinstance(owner, dict) and set(owner) == {"executor", "assembly_fence", "transport_fence",
            "organization_fence", "complete_current_receipts"} and owner["executor"] == "879",
            "OWNER_SCOPE")
    require(all(type(owner[key]) is int and owner[key] > 0 for key in
            ("assembly_fence", "transport_fence", "organization_fence"))
            and pin_shape(owner["complete_current_receipts"]), "OWNERSHIP_UNBOUND")
    issued, expires = timestamp(grant["issued_at"]), timestamp(grant["expires_at"])
    require(0 < expires - issued <= 1800 and issued <= now and 720 <= expires - now,
            "GRANT_TIME_WINDOW")
    require(isinstance(grant["nonce"], str) and re.fullmatch("[A-Za-z0-9_-]{20,96}", grant["nonce"]), "GRANT_NONCE")
    require(grant["one_activation_only"] is True and grant["one_run_attempt_only"] is True
            and grant["repository_writes"] == 0 and type(grant["repository_writes"]) is int
            and grant["native_commands"] == 0 and type(grant["native_commands"]) is int
            and grant["downloaded_member_execution"] is False and grant["reset_old_grants"] is False,
            "GRANT_NO_EXTRA_CAPABILITY")
    require(grant["actual_controller"] is None and grant["actual_run"] is None,
            "NO_CIRCULAR_OR_INVENTED_ACTUAL")
    return expires

def context(event, env):
    head = env.get("GITHUB_SHA", "")
    require(re.fullmatch("[0-9a-f]{40}", head) and head != INPUT["control_parent"], "CURRENT_CONTROLLER")
    require(env.get("GITHUB_REPOSITORY") == REPOSITORY
            and env.get("GITHUB_EVENT_NAME") == "push"
            and env.get("GITHUB_REF") == "refs/heads/" + INPUT["branch"]
            and env.get("GITHUB_RUN_ATTEMPT") == "1"
            and env.get("GITHUB_JOB") == "collect", "WORKFLOW_CONTEXT")
    require(env.get("GITHUB_WORKFLOW_REF") == REPOSITORY + "/" + INPUT["workflow_path"]
            + "@refs/heads/" + INPUT["branch"], "WORKFLOW_PATH")
    require(re.fullmatch("[1-9][0-9]{0,19}", env.get("GITHUB_RUN_ID", "")), "CURRENT_RUN_ID")
    require(event.get("created") is False and event.get("deleted") is False
            and event.get("forced") is False and event.get("before") == INPUT["control_parent"]
            and event.get("after") == head and event.get("ref") == env["GITHUB_REF"]
            and event.get("repository", {}).get("full_name") == REPOSITORY
            and event.get("repository", {}).get("id") == INPUT["repository_id"],
            "EXACT_SINGLE_PARENT_UPDATE_EVENT")
    return head, int(env["GITHUB_RUN_ID"])

def delivery_url(url):
    require(isinstance(url, str) and len(url) <= 16384, "DELIVERY_LOCATION_LENGTH")
    parsed = urllib.parse.urlsplit(url)
    require(parsed.scheme == "https" and parsed.port in (None, 443)
            and parsed.username is None and parsed.password is None and not parsed.fragment
            and parsed.hostname is not None and re.fullmatch("[a-z0-9.-]+", parsed.hostname)
            and any(parsed.hostname.endswith(suffix) for suffix in ALLOWED_DOWNLOAD_SUFFIXES)
            and not any(ord(c) < 32 or ord(c) == 127 for c in url), "DELIVERY_URL_SCOPE")
    return url

def zip_rows(raw, token, checkpoint):
    require(len(raw) <= INPUT["limits"]["archive_bytes"], "ARCHIVE_LIMIT")
    members, rows, names, files = {}, [], set(), set()
    total = 0
    with zipfile.ZipFile(io.BytesIO(raw), "r") as archive:
        infos = archive.infolist()
        require(0 < len(infos) <= INPUT["limits"]["entries"], "ENTRY_LIMIT")
        for info in infos:
            checkpoint()
            name = info.orig_filename
            require(name == info.filename and "\0" not in name and "\\" not in name
                    and not name.startswith("/") and not re.match("^[A-Za-z]:", name)
                    and not any(ord(c) < 32 or ord(c) == 127 for c in name), "MEMBER_NAME")
            clean = name[:-1] if name.endswith("/") else name
            pieces = clean.split("/")
            require(clean and all(part not in ("", ".", "..") for part in pieces)
                    and len(pieces) <= 24 and len(name.encode("utf-8")) <= 4096 and clean not in names,
                    "MEMBER_PATH_OR_DUPLICATE")
            names.add(clean)
            mode = (info.external_attr >> 16) & 0xffff
            kind = stat.S_IFMT(mode)
            require(not info.flag_bits & 1 and info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                    "ENCRYPTION_OR_COMPRESSION")
            require(kind in (0, stat.S_IFREG, stat.S_IFDIR), "MEMBER_SPECIAL_OR_SYMLINK")
            require(info.is_dir() == (kind == stat.S_IFDIR) if kind else True, "DIRECTORY_TYPE")
            require(0 <= info.file_size <= INPUT["limits"]["member_bytes"]
                    and 0 <= info.compress_size <= len(raw) and 0 <= info.header_offset < len(raw), "MEMBER_BOUND")
            require(not info.is_dir() or (info.file_size == 0 and info.CRC == 0), "DIRECTORY_CONTENT")
            if not info.is_dir():
                files.add(clean)
            total += info.file_size
            require(total <= INPUT["limits"]["expanded_bytes"], "EXPANDED_LIMIT")
            rows.append({"path": name, "canonical_path": clean, "directory": info.is_dir(),
                "declared_bytes": info.file_size, "compressed_bytes": info.compress_size,
                "crc32": "%08x" % info.CRC, "external_attr": info.external_attr,
                "mode_metadata": format(mode, "06o"), "create_system": info.create_system,
                "date_time": list(info.date_time), "compression": info.compress_type,
                "header_offset": info.header_offset, "flags": info.flag_bits,
                "extra_base64": base64.b64encode(info.extra).decode("ascii"),
                "comment_base64": base64.b64encode(info.comment).decode("ascii")})
        require(0 < len(files) <= INPUT["limits"]["entries"], "REGULAR_MEMBER_COUNT")
        for path in names:
            parts = path.split("/")
            require(not any("/".join(parts[:i]) in files for i in range(1, len(parts))), "FILE_PARENT_COLLISION")
        for info, row in zip(infos, rows):
            checkpoint()
            if info.is_dir():
                row["status"] = "EMPTY_DIRECTORY_METADATA"
                continue
            data, crc = bytearray(), 0
            with archive.open(info, "r") as stream:
                while True:
                    checkpoint()
                    chunk = stream.read(min(65536, info.file_size - len(data) + 1))
                    if not chunk:
                        break
                    require(len(data) + len(chunk) <= info.file_size, "ACTUAL_MEMBER_LIMIT")
                    data.extend(chunk)
                    crc = zlib.crc32(chunk, crc)
            value = bytes(data)
            require(len(value) == info.file_size and crc & 0xffffffff == info.CRC, "MEMBER_SIZE_OR_CRC")
            no_secrets(value, token)
            row.update(status="COMPLETE_SIZE_CRC_SHA256_GIT_HASH", identity=identity(value))
            members[row["canonical_path"]] = value
        no_secrets(raw, token)
        inventory = {"schema": "p196.full-failure-log-custody.inventory.v1",
            "zip": identity(raw), "entries": rows, "regular_members": len(files),
            "expanded_bytes": total, "archive_comment_base64": base64.b64encode(archive.comment).decode("ascii"),
            "all_observed_members_read": True, "member_content_executed": False, "native_acceptance": False}
        require(len(encode(inventory)) <= INPUT["limits"]["inventory_bytes"], "INVENTORY_LOG_BOUND")
        return inventory, members

def phase_diagnostics(members):
    chosen, missing = {}, []
    for path in INPUT["diagnostic_roles"]["required"]:
        if path in members:
            chosen[path] = members[path]
        else:
            missing.append(path)
    optional_absent = []
    for path in INPUT["diagnostic_roles"]["optional"]:
        if path in members:
            chosen[path] = members[path]
        else:
            optional_absent.append(path)
    require(sum(len(v) for v in chosen.values()) <= INPUT["limits"]["diagnostics_bytes"], "DIAGNOSTIC_TOTAL_BOUND")
    joins = {"required_members_present": not missing, "receipt_json_valid": False,
        "phase_exact": False, "original_run_exact": False, "log_identity_exact": False,
        "original_failure_preserved": False}
    receipt = None
    if "canonical-verification.json" in chosen:
        try:
            receipt = parse_json(chosen["canonical-verification.json"])
            joins["receipt_json_valid"] = isinstance(receipt, dict)
            if isinstance(receipt, dict):
                joins["phase_exact"] = receipt.get("phase") == "canonical-verification"
                run = receipt.get("run", {})
                joins["original_run_exact"] = (run.get("GITHUB_RUN_ID") == str(INPUT["producer"]["run_id"])
                    and run.get("GITHUB_RUN_ATTEMPT") == "1"
                    and run.get("GITHUB_SHA") == INPUT["producer"]["head"])
                log = receipt.get("log", {})
                value = chosen.get("canonical-verification.log")
                joins["log_identity_exact"] = (isinstance(value, bytes)
                    and log.get("path") == "canonical-verification.log"
                    and type(log.get("bytes")) is int and log["bytes"] == len(value)
                    and log.get("sha256") == hashlib.sha256(value).hexdigest())
                joins["original_failure_preserved"] = (type(receipt.get("runner_exit_code")) is int
                    and receipt["runner_exit_code"] != 0 and receipt.get("status") not in ("passed", "running"))
        except (ValueError, TypeError, Stop, KeyError):
            pass
    summary = {"schema": "p196.full-failure-log-custody.phase-joins.v1",
        "joins": joins, "missing_required": missing, "optional_absent": optional_absent,
        "complete_selected_members": [{"path": k, "identity": identity(v)} for k, v in chosen.items()],
        "stream_model": INPUT["diagnostic_roles"]["stdout_stderr"],
        "cause": "UNINTERPRETED_ORIGINAL_FAILURE", "forwarding_is_not_log_completeness": True,
        "native_acceptance": False}
    return chosen, summary, all(joins.values())

def frame_lines(files, context_record):
    require(0 < len(files) <= INPUT["limits"]["max_carrier_files"], "OUTPUT_FILE_COUNT")
    identifiers, lines, manifests = set(), [], []
    def append(value):
        line = MARKER.encode("ascii") + canonical(value) + b"\n"
        require(len(line) <= 40000, "FRAME_LINE_BOUND")
        lines.append(line)
    append({"type": "BEGIN", "schema": "p196.full-failure-log-custody.frames.v1",
            "context": context_record, "files": len(files), "chunk_bytes": INPUT["limits"]["raw_chunk_bytes"]})
    for file_id, role, path, data in files:
        require(file_id not in identifiers and re.fullmatch("[a-z0-9-]{1,40}", file_id), "FILE_ID")
        identifiers.add(file_id)
        descriptor = {"id": file_id, "role": role, "path": path, "identity": identity(data),
                      "chunks": math.ceil(len(data) / INPUT["limits"]["raw_chunk_bytes"])}
        manifests.append(descriptor)
        append({"type": "FILE", **descriptor})
        for index, offset in enumerate(range(0, len(data), INPUT["limits"]["raw_chunk_bytes"])):
            part = data[offset:offset + INPUT["limits"]["raw_chunk_bytes"]]
            append({"type": "CHUNK", "id": file_id, "index": index, "offset": offset,
                    "bytes": len(part), "sha256": hashlib.sha256(part).hexdigest(),
                    "base64": base64.b64encode(part).decode("ascii")})
        append({"type": "FILE_END", "id": file_id, "identity": identity(data), "chunks": descriptor["chunks"]})
    prior = b"".join(lines)
    append({"type": "END", "files": manifests, "prior_frames": len(lines),
            "prior_bytes": len(prior), "prior_sha256": hashlib.sha256(prior).hexdigest(),
            "complete": True, "native_acceptance": False})
    require(sum(map(len, lines)) <= INPUT["limits"]["application_log_bytes"] - 8192, "TOTAL_FRAMED_LOG_BOUND")
    return lines

def http_response_evidence(response, label, authenticated):
    request_id = response.headers.get("X-GitHub-Request-Id")
    if not isinstance(request_id, str) or re.fullmatch("[A-Za-z0-9:.-]{1,128}", request_id) is None:
        request_id = None
    encoding = response.headers.get("Content-Encoding")
    kind = ("absent" if encoding is None else
            encoding if encoding in ("identity", "gzip", "deflate", "br") else
            "empty" if encoding == "" else "other")
    return {"label": label, "status": response.code, "request_id": request_id,
            "authenticated_to_api_github_only": authenticated, "signed_url_retained": False,
            "content_encoding": {"kind": kind,
                "utf8_identity": identity(encoding.encode("utf-8")) if isinstance(encoding, str) else None}}

def metadata_rejection_evidence(response, remaining_bytes):
    # Rejected bytes are never metadata admission and are never echoed.
    rates = {}
    for header, key in (("X-RateLimit-Limit", "limit"),
                        ("X-RateLimit-Remaining", "remaining"),
                        ("X-RateLimit-Used", "used"),
                        ("X-RateLimit-Reset", "reset"),
                        ("Retry-After", "retry_after")):
        value = response.headers.get(header)
        rates[key] = (int(value) if isinstance(value, str)
                      and re.fullmatch("[0-9]{1,16}", value)
                      and int(value) <= 9007199254740991 else None)
    read_limit = min(4097, max(0, remaining_bytes))
    body = {"read_limit": read_limit, "identity": None, "complete": False,
            "classification": "TOTAL_BUDGET_EXHAUSTED"}
    if read_limit:
        try:
            raw = response.read(read_limit)
        except Exception:
            body["classification"] = "READ_FAILED"
        else:
            if type(raw) is not bytes or len(raw) > read_limit:
                body["classification"] = "INVALID_READ_RESULT"
            else:
                body["identity"] = identity(raw)
                body["complete"] = len(raw) < read_limit
                if not body["complete"] or len(raw) > 4096:
                    body["classification"] = "BOUNDED_PREFIX_ONLY"
                elif response.headers.get("Content-Encoding", "identity") != "identity":
                    body["classification"] = "ENCODED_BODY_NOT_PARSED"
                else:
                    try:
                        value = parse_json(raw)
                    except (Stop, ValueError, UnicodeError, RecursionError):
                        body["classification"] = "INVALID_JSON"
                    else:
                        message = value.get("message") if isinstance(value, dict) else None
                        body["classification"] = "JSON_WITHOUT_MESSAGE"
                        if isinstance(message, str):
                            message = message.lower()
                            body["classification"] = "OTHER_JSON_MESSAGE"
                            if message.startswith("api rate limit exceeded"):
                                body["classification"] = "PRIMARY_RATE_LIMIT_MESSAGE"
                            elif message.startswith("you have exceeded a secondary rate limit"):
                                body["classification"] = "SECONDARY_RATE_LIMIT_MESSAGE"
                            elif message == "resource not accessible by integration":
                                body["classification"] = "INTEGRATION_ACCESS_MESSAGE"
                            elif message == "resource not accessible by personal access token":
                                body["classification"] = "TOKEN_ACCESS_MESSAGE"
                            elif message == "bad credentials":
                                body["classification"] = "CREDENTIALS_REJECTED_MESSAGE"
                            elif message == "requires authentication":
                                body["classification"] = "AUTHENTICATION_REQUIRED_MESSAGE"
                            elif message == "not found":
                                body["classification"] = "NOT_FOUND_MESSAGE"
    return {"schema": "p196.full-failure-log-custody.metadata-rejection.v1",
            "rate_limits": rates, "body": body}

class Reader:
    def __init__(self, root, grant_raw, helper_raw, env):
        self.root, self.env = root, env
        self.grant_raw, self.grant = grant_raw, parse_json(grant_raw)
        self.helper_pin = identity(helper_raw)
        self.start = time.monotonic()
        self.expires = validate_grant(self.grant, time.time(), self.helper_pin)
        self.event = parse_json(read_regular(Path(env["GITHUB_EVENT_PATH"]), INPUT["limits"]["metadata_response_bytes"]))
        self.head, self.run_id = context(self.event, env)
        self.token = os.environ.pop("GITHUB_TOKEN", "")
        require(20 <= len(self.token) <= 4096, "MISSING_JOB_TOKEN")
        require(shutil.disk_usage(root).free >= INPUT["limits"]["minimum_free_bytes"], "DISK_HEADROOM")
        self.opener = urllib.request.build_opener(NoRedirect())
        self.metadata_count = self.metadata_bytes = self.original_count = self.delivery_count = 0
        self.metadata, self.http = [], []
        self.metadata_error = None
        branch = urllib.parse.quote(INPUT["branch"], safe="/")
        self.ref_url = API + "/git/ref/heads/" + branch
        self.urls = [
            API + "/git/commits/" + self.head,
            self.ref_url,
            API + "/actions/runs?head_sha=" + self.head + "&event=push&per_page=100",
            API + "/git/commits/" + INPUT["producer"]["head"],
            API + "/actions/runs/" + str(INPUT["producer"]["run_id"]),
            API + "/actions/jobs/" + str(INPUT["producer"]["job_id"]),
            API + "/actions/artifacts/" + str(INPUT["artifact"]["id"])]
        self.zip_url = self.urls[-1] + "/zip"
        self.zip_pin = None
        self.emitted_bytes = 0
        self.carriers = []
        self.original_log_emitted = False
        self.phase_summary = None
        write_json(root, root / "request-intent.json", {"schema": "p196.full-failure-log-custody.intent.v1",
            "input": INPUT_PIN, "grant": identity(grant_raw), "helper": self.helper_pin,
            "current_controller": self.head, "collector_run_id": self.run_id, "collector_attempt": 1,
            "original_zip_requests": 0, "original_log_requests": 0,
            "maximum_original_zip": 1, "repository_writes": 0, "automatic_retry": False})

    def remaining(self):
        elapsed = time.monotonic() - self.start
        require(elapsed < INPUT["limits"]["work_seconds"] and time.time() < self.expires, "FINITE_DEADLINE")
        return min(INPUT["limits"]["work_seconds"] - elapsed, self.expires - time.time())

    def once(self, url, authenticated, label):
        self.remaining()
        headers = {"Accept": "application/vnd.github+json" if authenticated else "application/octet-stream",
            "Accept-Encoding": "identity", "User-Agent": "p196-failed-full-data-custody"}
        if authenticated:
            require(url in self.urls or url == self.ref_url or url == self.zip_url, "AUTHENTICATED_ENDPOINT_SCOPE")
            headers["Authorization"] = "Bearer " + self.token
            headers["X-GitHub-Api-Version"] = "2026-03-10"
        else:
            delivery_url(url)
        request = urllib.request.Request(url, headers=headers, method="GET")
        try:
            response = self.opener.open(request, timeout=min(30, self.remaining()))
        except urllib.error.HTTPError as error:
            response = error
        self.http.append(http_response_evidence(response, label, authenticated))
        return response

    def metadata_get(self, url, label):
        require(self.metadata_count < INPUT["limits"]["metadata_gets"], "METADATA_REQUEST_BOUND")
        self.metadata_count += 1
        response = self.once(url, True, label)
        try:
            if response.code != 200:
                self.metadata_error = metadata_rejection_evidence(response,
                    INPUT["limits"]["metadata_total_bytes"] - self.metadata_bytes)
                observed = self.metadata_error["body"]["identity"]
                self.metadata_bytes += observed["bytes"] if observed is not None else 0
            require(response.code == 200, "METADATA_HTTP_STATUS")
            require(response.headers.get("Content-Encoding", "identity") == "identity",
                    "METADATA_CONTENT_ENCODING")
            raw = response.read(INPUT["limits"]["metadata_response_bytes"] + 1)
            require(len(raw) <= INPUT["limits"]["metadata_response_bytes"], "METADATA_BODY_BOUND")
        finally:
            response.close()
        self.metadata_bytes += len(raw)
        require(self.metadata_bytes <= INPUT["limits"]["metadata_total_bytes"], "METADATA_TOTAL_BOUND")
        no_secrets(raw, self.token)
        self.metadata.append({"label": label, "identity": identity(raw), "complete_base64": base64.b64encode(raw).decode("ascii")})
        return parse_json(raw)

    def authenticate(self):
        values = [self.metadata_get(url, "metadata-" + str(i)) for i, url in enumerate(self.urls)]
        controller, ref, runs, producer, run, job, artifact = values
        require(controller.get("sha") == self.head and [x.get("sha") for x in controller.get("parents", [])]
                == [INPUT["control_parent"]], "CURRENT_SINGLE_PARENT_CONTROLLER")
        require(ref.get("ref") == "refs/heads/" + INPUT["branch"]
                and ref.get("object", {}).get("type") == "commit"
                and ref.get("object", {}).get("sha") == self.head, "CURRENT_BRANCH_HEAD")
        require(runs.get("total_count") == 1 and len(runs.get("workflow_runs", [])) == 1,
                "ONLY_ONE_CURRENT_PUSH_RUN")
        current = runs["workflow_runs"][0]
        require(current.get("id") == self.run_id and current.get("head_sha") == self.head
                and current.get("run_attempt") == 1 and current.get("event") == "push"
                and current.get("head_branch") == INPUT["branch"], "CURRENT_RUN_EXCLUSIVE_SUBJECT")
        require(producer.get("sha") == INPUT["producer"]["head"]
                and producer.get("tree", {}).get("sha") == INPUT["producer"]["tree"], "ORIGINAL_PRODUCER_TREE")
        subject = INPUT["producer"]
        require(run.get("id") == subject["run_id"] and run.get("run_attempt") == 1
                and run.get("head_sha") == subject["head"] and run.get("head_branch") == INPUT["branch"]
                and run.get("event") == "push" and run.get("status") == "completed"
                and run.get("conclusion") == "failure"
                and run.get("repository", {}).get("full_name") == REPOSITORY, "ORIGINAL_RUN")
        require(job.get("id") == subject["job_id"] and job.get("run_id") == subject["run_id"]
                and job.get("head_sha") == subject["head"] and job.get("name") == subject["job_name"]
                and job.get("status") == "completed" and job.get("conclusion") == "failure", "ORIGINAL_JOB")
        steps = job.get("steps")
        require(isinstance(steps, list) and len(steps) == len(subject["expected_steps"]), "ORIGINAL_STEP_COUNT")
        require([{k: step.get(k) for k in ("number", "name", "status", "conclusion")} for step in steps]
                == subject["expected_steps"], "ORIGINAL_COMPLETE_STEPS")
        target = INPUT["artifact"]
        require(artifact.get("id") == target["id"] and artifact.get("name") == target["name"]
                and artifact.get("size_in_bytes") == target["bytes"] <= INPUT["limits"]["archive_bytes"]
                and artifact.get("digest") == "sha256:" + target["sha256"]
                and artifact.get("created_at") == target["created_at"]
                and artifact.get("expires_at") == target["expires_at"]
                and artifact.get("expired") is False, "ORIGINAL_ARTIFACT")
        link = artifact.get("workflow_run", {})
        require(link.get("id") == subject["run_id"] and link.get("head_sha") == subject["head"]
                and link.get("head_branch") == INPUT["branch"]
                and link.get("repository_id") == INPUT["repository_id"]
                and link.get("head_repository_id") == INPUT["repository_id"], "ARTIFACT_RUN_LINK")
        current_ref = self.metadata_get(self.ref_url, "pre-original-current-ref")
        require(current_ref.get("object", {}).get("sha") == self.head
                and current_ref.get("ref") == "refs/heads/" + INPUT["branch"], "PRE_ORIGINAL_EXACT_HEAD")

    def emit_files(self, carrier, files, final=False):
        frames = frame_lines(files, {"carrier": carrier, "input": INPUT_PIN, "helper": self.helper_pin,
            "grant": identity(self.grant_raw), "controller": self.head, "collector_run_id": self.run_id,
            "original_run_id": INPUT["producer"]["run_id"], "artifact_id": INPUT["artifact"]["id"],
            "original_zip_sha256": INPUT["artifact"]["sha256"], "native_acceptance": False})
        extent = sum(map(len, frames))
        reserve = 0 if carrier == "terminal" else 8192
        require(self.emitted_bytes + extent <= INPUT["limits"]["application_log_bytes"] - reserve,
                "CUMULATIVE_LOG_BOUND")
        before = self.emitted_bytes
        for line in frames:
            offset = 0
            while offset < len(line):
                if final:
                    require(time.monotonic() - self.start < INPUT["limits"]["total_seconds"],
                            "FINALIZATION_DEADLINE")
                else:
                    self.remaining()
                count = sys.stdout.buffer.write(line[offset:])
                require(type(count) is int and 0 < count <= len(line) - offset, "LOG_WRITE_PROGRESS")
                offset += count
                self.emitted_bytes += count
            sys.stdout.buffer.flush()
        self.carriers.append({"carrier": carrier, "bytes": self.emitted_bytes - before,
                              "file_count": len(files), "complete": True})

    def download(self):
        require(self.original_count == 0 and self.delivery_count == 0, "ONE_ORIGINAL_REQUEST")
        self.remaining()
        self.original_count = 1
        write_json(self.root, self.root / "original-request-intent.json",
            {"original_zip_request_initiations": 1, "original_log_requests": 0,
             "artifact": INPUT["artifact"], "grant": identity(self.grant_raw), "automatic_retry": False})
        response = self.once(self.zip_url, True, "original-zip-1")
        try:
            require(response.code == 302, "ORIGINAL_ZIP_STATUS")
            location = delivery_url(response.headers.get("Location"))
        finally:
            response.close()
        self.delivery_count = 1
        response = self.once(location, False, "signed-delivery-1")
        location = None
        raw, digest, started = bytearray(), hashlib.sha256(), time.monotonic()
        try:
            require(response.code == 200 and response.headers.get("Content-Encoding", "identity") == "identity",
                    "SIGNED_DELIVERY_STATUS_OR_ENCODING")
            require(response.headers.get("Content-Length") in (None, str(INPUT["artifact"]["bytes"])),
                    "SIGNED_DELIVERY_CONTENT_LENGTH")
            while True:
                self.remaining()
                require(time.monotonic() - started <= INPUT["limits"]["delivery_seconds"], "DELIVERY_DEADLINE")
                piece = response.read(min(65536, INPUT["artifact"]["bytes"] - len(raw) + 1))
                if not piece:
                    break
                require(len(raw) + len(piece) <= INPUT["artifact"]["bytes"], "ZIP_EXTENT_LIMIT")
                raw.extend(piece)
                digest.update(piece)
        finally:
            response.close()
        require(len(raw) == INPUT["artifact"]["bytes"] and digest.hexdigest() == INPUT["artifact"]["sha256"],
                "WHOLE_ORIGINAL_ZIP_HASH")
        raw = bytes(raw)
        write_new(self.root, self.root / "original.zip", raw, 0o600)
        self.zip_pin = identity(raw)
        # The exact Root-authorized original archive is its own complete carrier.
        # It is retained before every expanded-member or diagnostic-fit operation.
        require(self.token.encode("utf-8") not in raw
                and base64.b64encode(("x-access-token:" + self.token).encode("utf-8")) not in raw,
                "CURRENT_JOB_TOKEN_IN_ARCHIVE")
        self.emit_files("original-zip", [("original-zip", "whole-original-zip", "original.zip", raw)])
        self.original_log_emitted = True
        return raw

    def collect(self):
        self.authenticate()
        raw = self.download()
        inventory, members = zip_rows(raw, self.token, self.remaining)
        chosen, joins, phase_ok = phase_diagnostics(members)
        self.phase_summary = joins
        metadata_raw = encode({"schema": "p196.full-failure-log-custody.metadata.v1",
            "records": self.metadata, "http": self.http})
        inventory_raw = encode(inventory)
        require(len(metadata_raw) <= INPUT["limits"]["metadata_total_bytes"], "METADATA_EXPORT_BOUND")
        receipt = {"schema": "p196.full-failure-log-custody.result.v1",
            "status": "COMPLETE_DATA_ONLY_NATIVE_FAILURE_PRESERVED" if phase_ok else "COMPLETE_ORIGINALS_PHASE_JOIN_FAILED",
            "input": INPUT_PIN, "helper": self.helper_pin, "grant": identity(self.grant_raw),
            "collector_controller": self.head, "collector_run_id": self.run_id, "collector_attempt": 1,
            "original": INPUT["producer"], "artifact": INPUT["artifact"], "zip": self.zip_pin,
            "metadata_gets": self.metadata_count, "original_zip_gets": self.original_count,
            "signed_delivery_gets": self.delivery_count, "original_log_gets": 0, "repository_writes": 0,
            "phase_diagnostics": joins, "all_archive_members_CRC_and_hash_verified": True,
            "original_prior_log_acquisitions": 1, "cumulative_zip_requests": 1, "cumulative_log_requests": 1,
            "native_acceptance": False, "downloaded_content_executed": False,
            "same_access_opaque_upload": "Separate upload step outcome remains to be observed.",
            "elapsed_seconds": round(time.monotonic() - self.start, 6)}
        receipt_raw = encode(receipt)
        require(len(receipt_raw) <= INPUT["limits"]["receipt_bytes"], "RECEIPT_BOUND")
        write_new(self.root, self.root / "member-inventory.json", inventory_raw)
        write_new(self.root, self.root / "metadata.json", metadata_raw)
        write_new(self.root, self.root / "result.json", receipt_raw)
        files = [("inventory", "complete-member-inventory", "member-inventory.json", inventory_raw),
                 ("metadata", "complete-runtime-metadata", "metadata.json", metadata_raw)]
        for index, (path, data) in enumerate(chosen.items()):
            write_new(self.root, self.root / ("diagnostic-%02d.body" % index), data, 0o600)
            files.append(("diagnostic-%02d" % index, "complete-original-diagnostic", path, data))
        files.append(("result", "collector-result", "result.json", receipt_raw))
        self.emit_files("diagnostics", files)
        return 0 if phase_ok else 1

def configure_resources(for_tests=False):
    limits = INPUT["limits"]
    cpu_seconds = 45 if for_tests else limits["CPU_seconds"]
    resource.setrlimit(resource.RLIMIT_CPU, (cpu_seconds, cpu_seconds + 1))
    resource.setrlimit(resource.RLIMIT_AS, (limits["address_space_bytes"], limits["address_space_bytes"]))
    resource.setrlimit(resource.RLIMIT_STACK, (limits["stack_bytes"], limits["stack_bytes"]))
    resource.setrlimit(resource.RLIMIT_FSIZE, (limits["output_file_bytes"], limits["output_file_bytes"]))
    resource.setrlimit(resource.RLIMIT_NOFILE, (64, 64))
    signal.signal(signal.SIGTERM, signal_stop)
    signal.signal(signal.SIGALRM, signal_stop)
    signal.signal(signal.SIGXCPU, signal_stop)
    signal.alarm(45 if for_tests else limits["total_seconds"])

def synthetic_tests():
    # Data-only production boundaries; no socket, process, original or ref calls.
    results = []
    def ok(name, action):
        action()
        results.append({"name": name, "pass": True})
    def reject(action):
        try:
            action()
        except (Stop, ValueError, zipfile.BadZipFile):
            return
        raise AssertionError("Expected rejection")
    def archive(entries):
        buffer = io.BytesIO()
        with zipfile.ZipFile(buffer, "w", zipfile.ZIP_DEFLATED) as z:
            for name, data in entries:
                z.writestr(name, data)
        return buffer.getvalue()
    no_time = lambda: None
    ok("safe_archive_complete_crc_hash", lambda: require(zip_rows(archive([("a.txt", b"one")]), "", no_time)[1] == {"a.txt": b"one"}, "TEST"))
    for label, path in [("parent", "../a"), ("absolute", "/a"), ("backslash", "a\\b"), ("drive", "C:a"), ("empty_component", "a//b")]:
        ok("reject_path_" + label, lambda path=path: reject(lambda: zip_rows(archive([(path, b"x")]), "", no_time)))
    ok("reject_file_parent_collision", lambda: reject(lambda: zip_rows(archive([("a", b"x"), ("a/b", b"y")]), "", no_time)))
    ok("reject_duplicate_json_keys", lambda: reject(lambda: parse_json(b'{"x":1,"x":2}')))
    ok("reject_nonfinite_json", lambda: reject(lambda: parse_json(b'{"x":NaN}')))
    ok("reject_private_token", lambda: reject(lambda: no_secrets(b"owned-secret-token", "owned-secret-token")))
    ok("reject_unsigned_delivery_host", lambda: reject(lambda: delivery_url("https://example.com/file")))
    ok("reject_authenticated_delivery_url", lambda: reject(lambda: delivery_url("https://name:pw@x.blob.core.windows.net/file")))
    ok("reject_plaintext_delivery", lambda: reject(lambda: delivery_url("http://x.blob.core.windows.net/file")))
    ok("safe_delivery_scope", lambda: require(delivery_url("https://x.blob.core.windows.net/file?sig=synthetic") is not None, "TEST"))
    phase = {"phase": "canonical-verification", "status": "failed", "runner_exit_code": 1,
        "run": {"GITHUB_RUN_ID": str(INPUT["producer"]["run_id"]), "GITHUB_RUN_ATTEMPT": "1", "GITHUB_SHA": INPUT["producer"]["head"]},
        "log": {"path": "canonical-verification.log", "bytes": 3, "sha256": hashlib.sha256(b"bad").hexdigest()}}
    originals = {"canonical-verification.json": encode(phase), "canonical-verification.log": b"bad"}
    ok("phase_exact_merged_log_failure", lambda: require(phase_diagnostics(originals)[2] is True, "TEST"))
    damaged = dict(originals); damaged["canonical-verification.log"] = b"BAD"
    ok("phase_wrong_hash_fails_preserves_original", lambda: require(phase_diagnostics(damaged)[2] is False and phase_diagnostics(damaged)[0]["canonical-verification.log"] == b"BAD", "TEST"))
    ok("missing_report_is_explicit_optional", lambda: require("final-verification.json" in phase_diagnostics(originals)[1]["optional_absent"], "TEST"))
    ok("missing_required_receipt_fails", lambda: require(phase_diagnostics({"canonical-verification.log": b"bad"})[2] is False, "TEST"))
    small = b"x" * (INPUT["limits"]["raw_chunk_bytes"] + 1)
    frames = frame_lines([("fixture", "synthetic", "fixture.body", small)], {"synthetic": True})
    decoded = [parse_json(line[len(MARKER):-1]) for line in frames]
    pieces = [v for v in decoded if v["type"] == "CHUNK"]
    ok("two_chunk_order_length_and_hash", lambda: require(len(pieces) == 2 and [x["index"] for x in pieces] == [0,1]
        and [x["offset"] for x in pieces] == [0, INPUT["limits"]["raw_chunk_bytes"]]
        and b"".join(base64.b64decode(x["base64"], validate=True) for x in pieces) == small, "TEST"))
    ok("whole_frame_transcript_hash", lambda: require(decoded[-1]["prior_sha256"] == hashlib.sha256(b"".join(frames[:-1])).hexdigest(), "TEST"))
    ok("reject_duplicate_file_identifier", lambda: reject(lambda: frame_lines([("same","x","x",b"a"),("same","x","y",b"b")], {})))
    ok("reject_unbound_grant", lambda: reject(lambda: validate_grant({}, time.time(), identity(b"synthetic"))))
    class MetadataResponse:
        def __init__(self, code, encoding):
            self.code, self.body, self.reads, self.closed = code, b'{"synthetic":true}', 0, False
            self.headers = {"X-GitHub-Request-Id": "OWNED:DIAGNOSTIC.1"}
            if encoding is not None:
                self.headers["Content-Encoding"] = encoding
        def read(self, maximum):
            require(maximum == INPUT["limits"]["metadata_response_bytes"] + 1
                    or 1 <= maximum <= 4097, "TEST_METADATA_READ_BOUND")
            self.reads += 1
            return self.body[:maximum]
        def close(self):
            self.closed = True
    class MetadataOpener:
        def __init__(self, response, url, token):
            self.response, self.url, self.token, self.calls = response, url, token, 0
        def open(self, request, timeout):
            require(request.full_url == self.url and request.get_method() == "GET"
                    and request.get_header("Authorization") == "Bearer " + self.token
                    and 0 < timeout <= 30, "TEST_METADATA_REQUEST")
            self.calls += 1
            return self.response
    def metadata_case(code, encoding, expected_error):
        reader = object.__new__(Reader)
        reader.start, reader.expires = time.monotonic(), time.time() + 900
        reader.token = "owned-diagnostic-synthetic-token"
        reader.urls = [API + "/git/commits/" + "1" * 40]
        reader.ref_url, reader.zip_url = reader.urls[0], reader.urls[0] + "/unused"
        reader.http, reader.metadata = [], []
        reader.metadata_count = reader.metadata_bytes = reader.original_count = reader.delivery_count = 0
        response = MetadataResponse(code, encoding)
        reader.opener = MetadataOpener(response, reader.urls[0], reader.token)
        result, failure = None, None
        try:
            result = reader.metadata_get(reader.urls[0], "metadata-0")
        except Stop as error:
            failure = str(error)
        require(failure == expected_error and reader.metadata_count == 1
                and reader.opener.calls == 1 and response.closed
                and reader.original_count == 0 and reader.delivery_count == 0, "TEST_METADATA_ONE_CALL")
        require(reader.http == [http_response_evidence(response, "metadata-0", True)], "TEST_METADATA_EVIDENCE")
        if expected_error is None:
            require(result == {"synthetic": True} and response.reads == 1
                    and len(reader.metadata) == 1
                    and reader.metadata[0]["identity"] == identity(response.body), "TEST_METADATA_SUCCESS")
        else:
            require(result is None and response.reads == (1 if code != 200 else 0)
                    and reader.metadata == [], "TEST_METADATA_REJECTION")
        return reader.http[0]
    def metadata_status_failure():
        evidence = metadata_case(403, "identity", "METADATA_HTTP_STATUS")
        require(evidence["status"] == 403 and evidence["request_id"] == "OWNED:DIAGNOSTIC.1"
                and evidence["content_encoding"]["kind"] == "identity", "TEST_METADATA_STATUS")
    def metadata_encoding_failure():
        evidence = metadata_case(200, "gzip", "METADATA_CONTENT_ENCODING")
        require(evidence["status"] == 200 and evidence["content_encoding"]["kind"] == "gzip"
                and evidence["content_encoding"]["utf8_identity"] == identity(b"gzip"), "TEST_METADATA_ENCODING")
    def metadata_identity_success():
        require(metadata_case(200, "identity", None)["content_encoding"]["kind"] == "identity", "TEST_IDENTITY")
        require(metadata_case(200, None, None)["content_encoding"] == {"kind": "absent", "utf8_identity": None},
                "TEST_ABSENT_IDENTITY")
    def metadata_unknown_encoding_redaction():
        value = "Bearer owned-diagnostic-synthetic-token"
        evidence = metadata_case(200, value, "METADATA_CONTENT_ENCODING")
        require(evidence["content_encoding"] == {"kind": "other", "utf8_identity": identity(value.encode("utf-8"))}
                and value.encode("utf-8") not in encode(evidence)
                and len(encode(evidence)) < 1024, "TEST_ENCODING_REDACTION_AND_BOUND")
    ok("metadata_http_failure_keeps_evidence", metadata_status_failure)
    ok("metadata_encoding_failure_keeps_evidence", metadata_encoding_failure)
    ok("metadata_identity_and_absent_success", metadata_identity_success)
    ok("metadata_unknown_encoding_is_not_echoed", metadata_unknown_encoding_redaction)
    def rejection_case(body, headers=None, remaining=None, read_failure=False, encoding=None):
        reader = object.__new__(Reader)
        reader.start, reader.expires = time.monotonic(), time.time() + 900
        reader.token = "owned-diagnostic-synthetic-token"
        reader.urls = [API + "/git/commits/" + "1" * 40]
        reader.ref_url, reader.zip_url = reader.urls[0], reader.urls[0] + "/unused"
        reader.http, reader.metadata, reader.metadata_error = [], [], None
        reader.metadata_count = reader.original_count = reader.delivery_count = 0
        available = INPUT["limits"]["metadata_total_bytes"] if remaining is None else remaining
        reader.metadata_bytes = INPUT["limits"]["metadata_total_bytes"] - available
        class RejectedResponse(MetadataResponse):
            def read(self, maximum):
                if read_failure:
                    self.reads += 1
                    raise OSError("owned-diagnostic-synthetic-token https://private.invalid/")
                return super().read(maximum)
        response = RejectedResponse(403, encoding)
        response.body = body
        response.headers.update(headers or {})
        reader.opener = MetadataOpener(response, reader.urls[0], reader.token)
        downloads = []
        def forbidden_download():
            downloads.append(True)
            raise AssertionError("ORIGINAL_BEFORE_AUTHENTICATION")
        reader.download = forbidden_download
        failure = None
        try:
            reader.collect()
        except Stop as error:
            failure = str(error)
        require(failure == "METADATA_HTTP_STATUS" and response.closed
                and reader.metadata_count == 1 and reader.opener.calls == 1
                and reader.metadata == [] and not downloads
                and reader.original_count == 0 and reader.delivery_count == 0,
                "TEST_REJECTED_METADATA_NO_ORIGINAL")
        require(response.reads == (1 if available > 0 else 0)
                and reader.metadata_bytes <= INPUT["limits"]["metadata_total_bytes"]
                and reader.metadata_error["body"]["read_limit"] == min(4097, available)
                and len(encode(reader.metadata_error)) <= 1536, "TEST_REJECTION_DIAGNOSTIC_BOUND")
        return reader, response

    def rejection_primary_and_rates():
        raw = b'{"message":"API rate limit exceeded for an unretained address.","documentation_url":"https://private.invalid/token","status":"403"}'
        reader, response = rejection_case(raw, {"X-RateLimit-Limit": "5000",
            "X-RateLimit-Remaining": "0", "X-RateLimit-Used": "5000",
            "X-RateLimit-Reset": "1234567890", "Retry-After": "60"})
        evidence = reader.metadata_error
        require(evidence["rate_limits"] == {"limit": 5000, "remaining": 0, "used": 5000,
                "reset": 1234567890, "retry_after": 60}
                and evidence["body"]["identity"] == identity(raw)
                and evidence["body"]["complete"] is True
                and evidence["body"]["classification"] == "PRIMARY_RATE_LIMIT_MESSAGE"
                and b"private.invalid" not in encode(evidence), "TEST_PRIMARY_DIAGNOSTIC")

    def rejection_classes_and_privacy():
        messages = [
            ("You have exceeded a secondary rate limit. Do not echo details.", "SECONDARY_RATE_LIMIT_MESSAGE"),
            ("Resource not accessible by integration", "INTEGRATION_ACCESS_MESSAGE"),
            ("Resource not accessible by personal access token", "TOKEN_ACCESS_MESSAGE"),
            ("Bad credentials", "CREDENTIALS_REJECTED_MESSAGE"),
            ("Requires authentication", "AUTHENTICATION_REQUIRED_MESSAGE"),
            ("Not Found", "NOT_FOUND_MESSAGE"),
            ("Bearer owned-diagnostic-synthetic-token https://private.invalid/", "OTHER_JSON_MESSAGE")]
        for message, expected in messages:
            raw = encode({"message": message, "secret": "owned-diagnostic-synthetic-token",
                          "documentation_url": "https://private.invalid/"})
            reader, response = rejection_case(raw)
            rendered = encode(reader.metadata_error)
            require(reader.metadata_error["body"]["classification"] == expected
                    and reader.metadata_error["body"]["identity"] == identity(raw)
                    and b"owned-diagnostic-synthetic-token" not in rendered
                    and b"private.invalid" not in rendered and b"Bearer" not in rendered,
                    "TEST_FIXED_CLASS_NO_PRIVATE_TEXT")

    def rejection_numeric_bounds():
        headers = {"X-RateLimit-Limit": "-1", "X-RateLimit-Remaining": "1.0",
            "X-RateLimit-Used": "1, 2", "X-RateLimit-Reset": "9007199254740992",
            "Retry-After": "Bearer owned-diagnostic-synthetic-token",
            "X-Unreviewed": "https://private.invalid/"}
        reader, response = rejection_case(b"{}", headers)
        require(all(value is None for value in reader.metadata_error["rate_limits"].values())
                and len(reader.metadata_error["rate_limits"]) == 5
                and b"owned-diagnostic-synthetic-token" not in encode(reader.metadata_error)
                and b"private.invalid" not in encode(reader.metadata_error), "TEST_NUMERIC_ONLY")
        reader, response = rejection_case(b"{}", {"X-RateLimit-Limit": "9007199254740991",
            "X-RateLimit-Remaining": "0000", "Retry-After": "1" * 17})
        require(reader.metadata_error["rate_limits"]["limit"] == 9007199254740991
                and reader.metadata_error["rate_limits"]["remaining"] == 0
                and reader.metadata_error["rate_limits"]["retry_after"] is None, "TEST_NUMERIC_FINITE")

    def rejection_prefix_bound():
        raw = b'{"message":"API rate limit exceeded"}' + b" " * 5000
        reader, response = rejection_case(raw)
        require(reader.metadata_error["body"]["identity"] == identity(raw[:4097])
                and reader.metadata_error["body"]["complete"] is False
                and reader.metadata_error["body"]["classification"] == "BOUNDED_PREFIX_ONLY",
                "TEST_PREFIX_NEVER_COMPLETE_OR_CLASSIFIED")

    def rejection_encoded_invalid_json():
        raw = b'{"message":"Bad credentials"}'
        reader, response = rejection_case(raw, encoding="gzip")
        require(reader.metadata_error["body"]["identity"] == identity(raw)
                and reader.metadata_error["body"]["classification"] == "ENCODED_BODY_NOT_PARSED",
                "TEST_NO_DECOMPRESSION")
        for raw in [b'{"message":', b'{"message":"one","message":"two"}', b"\xff", b'{"message":NaN}']:
            reader, response = rejection_case(raw)
            require(reader.metadata_error["body"]["classification"] == "INVALID_JSON",
                    "TEST_INVALID_JSON_NOT_INTERPRETED")
        reader, response = rejection_case(b'{"synthetic":true}')
        require(reader.metadata_error["body"]["classification"] == "JSON_WITHOUT_MESSAGE",
                "TEST_JSON_WITHOUT_MESSAGE")

    def rejection_read_failure_closes():
        reader, response = rejection_case(b"unused", read_failure=True)
        require(reader.metadata_error["body"]["classification"] == "READ_FAILED"
                and reader.metadata_error["body"]["identity"] is None
                and reader.metadata_error["body"]["complete"] is False
                and b"owned-diagnostic-synthetic-token" not in encode(reader.metadata_error)
                and b"private.invalid" not in encode(reader.metadata_error), "TEST_READ_FAILURE_REDACTED")

    def rejection_total_budget():
        raw = b'{"message":"Bad credentials"}'
        reader, response = rejection_case(raw, remaining=3)
        require(reader.metadata_error["body"]["identity"] == identity(raw[:3])
                and reader.metadata_error["body"]["classification"] == "BOUNDED_PREFIX_ONLY"
                and reader.metadata_bytes == INPUT["limits"]["metadata_total_bytes"],
                "TEST_SHARED_METADATA_BUDGET")
        reader, response = rejection_case(raw, remaining=0)
        require(reader.metadata_error["body"]["identity"] is None
                and reader.metadata_error["body"]["classification"] == "TOTAL_BUDGET_EXHAUSTED",
                "TEST_ZERO_BUDGET_NO_BODY_READ")

    ok("rejection_rate_fields_and_primary", rejection_primary_and_rates)
    ok("rejection_json_classes_and_privacy", rejection_classes_and_privacy)
    ok("rejection_numeric_header_bounds", rejection_numeric_bounds)
    ok("rejection_body_prefix_bound", rejection_prefix_bound)
    ok("rejection_encoded_or_invalid_json", rejection_encoded_invalid_json)
    ok("rejection_read_failure_closes", rejection_read_failure_closes)
    ok("rejection_total_budget_and_no_original", rejection_total_budget)
    print("P196-FULL-CUSTODY-TESTS " + json.dumps({"schema": "p196.full-failure-log-custody.synthetic-tests.v1",
        "helper": identity(read_regular(Path(__file__).resolve(strict=True), 256 * 1024)), "input": INPUT_PIN,
        "tests": results, "count": len(results), "failed": 0, "original_requests": 0,
        "repository_writes": 0, "native_commands": 0}, sort_keys=True))
    return 0

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--input")
    parser.add_argument("--grant")
    parser.add_argument("--output")
    args = parser.parse_args()
    configure_resources(for_tests=args.self_test)
    if args.self_test:
        def audit(event, arguments):
            if event.startswith(("socket.", "subprocess.", "os.system", "os.exec", "os.spawn")):
                raise Stop("SYNTHETIC_PROCESS_OR_NETWORK_FORBIDDEN")
        sys.addaudithook(audit)
        return synthetic_tests()
    require(args.input and args.grant and args.output, "EXACT_ARGUMENTS")
    source = Path(__file__).resolve(strict=True)
    helper_raw = read_regular(source, 256 * 1024)
    input_raw = read_regular(Path(args.input), 64 * 1024)
    grant_raw = read_regular(Path(args.grant), 64 * 1024)
    require(input_raw == EXPECTED_INPUT_TEXT.encode("utf-8") and identity(input_raw) == INPUT_PIN, "INPUT_COMPLETE_PIN")
    output = Path(args.output)
    require(output.is_absolute() and output.name == "output" and not output.exists(), "OWNED_FRESH_OUTPUT")
    require(output.parent.resolve(strict=True) == output.parent and output.parent.is_dir()
            and not output.parent.is_symlink() and output.parent.stat().st_uid == os.getuid(), "OWNED_PARENT")
    output.mkdir(mode=0o700)
    collector, code, error_code = None, 1, None
    try:
        collector = Reader(output, grant_raw, helper_raw, dict(os.environ))
        code = collector.collect()
    except Exception as error:
        error_code = safe_error(error)
    terminal = {"schema": "p196.full-failure-log-custody.terminal.v1",
        "status": "COLLECTOR_COMPLETE_DATA_ONLY" if code == 0 else "FAILED_CLOSED_NO_RETRY",
        "exit_code": code, "error_code": error_code,
        "input": INPUT_PIN, "helper": identity(helper_raw), "grant": identity(grant_raw),
        "collector_controller": collector.head if collector else None,
        "collector_run_id": collector.run_id if collector else None,
        "original_zip_gets": collector.original_count if collector else 0,
        "signed_delivery_gets": collector.delivery_count if collector else 0,
        "metadata_gets": collector.metadata_count if collector else 0,
        "original_log_gets": 0, "repository_writes": 0, "native_commands": 0,
        "whole_zip_preserved": collector.zip_pin if collector else None,
        "original_zip_log_complete": collector.original_log_emitted if collector else False,
        "completed_carriers_before_terminal": collector.carriers if collector else [],
        "phase_diagnostics": collector.phase_summary if collector else None,
        "partial_log_is_not_complete": True, "native_acceptance": False}
    if collector is not None and error_code in ("METADATA_HTTP_STATUS", "METADATA_CONTENT_ENCODING"):
        terminal["last_metadata_response"] = collector.http[-1] if collector.http else None
        if error_code == "METADATA_HTTP_STATUS":
            terminal["rejected_metadata_diagnostics"] = collector.metadata_error
    try:
        terminal_raw = encode(terminal)
        require(len(terminal_raw) <= 4096, "TERMINAL_RECEIPT_BOUND")
        write_new(output, output / "terminal.json", terminal_raw)
        if collector is not None:
            collector.emit_files("terminal", [("terminal", "collector-terminal", "terminal.json", terminal_raw)], final=True)
        else:
            print("P196-FULL-CUSTODY-FAILURE " + canonical(terminal).decode("ascii"))
    except Exception as error:
        print("P196-FULL-CUSTODY-FINALIZATION-FAILURE " + safe_error(error))
        code = 1
    finally:
        if collector:
            collector.token = None
    return code

if __name__ == "__main__":
    sys.exit(main())

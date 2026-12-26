#!/usr/bin/env python3
"""Recover one fixed small metadata ZIP. Never request the original large archive or ranges."""
import argparse, base64, hashlib, io, json, os, re, resource, stat, time, urllib.error, urllib.parse, urllib.request, zipfile, zlib
from pathlib import Path, PurePosixPath

REPOSITORY = "taco-jpg/p196-algorithm"
ARTIFACT_ID = 17902872415
ARCHIVE_BYTES = 66631
ARCHIVE_SHA256 = "51698dd237b313805bbde63f65ecfd112d50daa73dca94aac1752c692dee4ce1"
ORIGINAL_RUN = 51924721012
ORIGINAL_JOB = 160539955902
ORIGINAL_HEAD = "77f8667b1e90e7a4f93de7a4c6c4576fcf9b1e58"
TEXT_LIMIT = 8 * 1024 * 1024
MEMBER_COUNT = 11
REPORT_MEMBER_PREFIX = "p196-algorithm/p196-algorithm/reports/research/Query12SuccessorPilotArtifactDirectory/51924721012_1_directory/"
TEMP_MEMBER_PREFIX = "_temp/d13-query12-successor-pilot-artifact-directory-directory/"
RANGE_NAME = re.compile(r"RANGE_[0-9]{2}_PART_[0-9]{2}\.json")
REPORT_FIXED = {"ARTIFACT_METADATA.json", "TRANSPORT_INTENT.json", "RANGE_LEDGER.json",
                "DIRECTORY_RECEIPT.json", "TRANSPORT_RESULT.json", "DRIVER_RESULT.json", "driver.log"}
TEMP_FIXED = {"DIRECTORY_GUARD.json", "driver.log"}
ALLOWED_KINDS = {"EOCD_METADATA", "ZIP64_LOCATOR_METADATA", "ZIP64_EOCD_METADATA", "CENTRAL_DIRECTORY_METADATA_ONLY"}

class BoundError(Exception):
    pass

def need(test, message):
    if not test:
        raise BoundError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def write_bytes(path, raw):
    need(len(raw) <= TEXT_LIMIT, "Output exceeds unchanged 8 MiB text limit")
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    return {"sha256": sha(raw), "bytes": len(raw)}

def write_json(path, value):
    return write_bytes(path, (json.dumps(value, indent=2, sort_keys=True) + "\n").encode())

def unique_object(pairs):
    out = {}
    for key, value in pairs:
        need(key not in out, "Duplicate JSON key")
        out[key] = value
    return out

def parse_json(raw):
    need(len(raw) <= TEXT_LIMIT, "JSON exceeds unchanged text bound")
    return json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object)

def headers_record(response):
    return {"status": response.getcode(), "content_length": response.headers.get("Content-Length"),
            "content_type": response.headers.get("Content-Type"),
            "content_encoding": response.headers.get("Content-Encoding", "identity"),
            "etag": response.headers.get("ETag")}

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

class Recovery:
    def __init__(self, plan, out):
        self.plan, self.out = plan, out
        self.opener = urllib.request.build_opener(NoRedirect())
        self.metadata_transfers = 0
        self.api_calls = []
        self.body_parts = []
        self.started = time.monotonic()

    def api(self, suffix, label, redirect=False):
        allowed = {"/actions/runs/51924721012", "/actions/jobs/160539955902",
                   "/actions/artifacts/17902872415", "/actions/artifacts/17902872415/zip"}
        need(suffix in allowed and suffix not in self.api_calls, "Unexpected or repeated metadata API request")
        self.api_calls.append(suffix)
        need(len(self.api_calls) <= 4, "Metadata API budget exceeded")
        token = os.environ.get("GITHUB_TOKEN")
        need(bool(token), "Missing authorized repository token")
        request = urllib.request.Request("https://api.github.com/repos/" + REPOSITORY + suffix,
            headers={"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
                     "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "p196-fixed-metadata-recovery"})
        try:
            response = self.opener.open(request, timeout=30)
        except urllib.error.HTTPError as exc:
            response = exc
        with response:
            if redirect:
                # Private redirect stays in memory only; never record Location or signed query parameters.
                info = headers_record(response)
                write_json(self.out / (label + "_HEADERS.json"), {k: v for k, v in info.items() if k != "etag"})
                need(response.getcode() == 302, "Metadata archive API did not return one redirect")
                location = response.headers.get("Location", "")
                url = urllib.parse.urlsplit(location)
                host = (url.hostname or "").lower()
                need(url.scheme == "https" and not url.username and not url.password and url.port in (None, 443) and
                     (host.endswith(".blob.core.windows.net") or host.endswith(".amazonaws.com") or
                      host.endswith(".actions.githubusercontent.com")),
                     "Unsupported metadata storage redirect")
                return location
            raw = response.read(1024 * 1024 + 1)
            write_json(self.out / (label + "_FIRST_RESPONSE.json"),
                       {"headers": headers_record(response), "encoding": "base64", "raw_bytes": len(raw),
                        "raw_sha256": sha(raw), "data": base64.b64encode(raw).decode("ascii")})
            need(response.getcode() == 200 and len(raw) <= 1024 * 1024, "Metadata API response rejected after preservation")
            return parse_json(raw)

    def bind(self):
        run = self.api("/actions/runs/51924721012", "ORIGINAL_RUN")
        need(run["id"] == ORIGINAL_RUN and run["run_attempt"] == 1 and run["head_sha"] == ORIGINAL_HEAD and
             run["status"] == "completed" and run["conclusion"] == "failure" and run["event"] == "push" and
             run["head_branch"] == "research/d13-query12-successor-pilot-artifact-directory-ci",
             "Original directory run mismatch")
        job = self.api("/actions/jobs/160539955902", "ORIGINAL_JOB")
        need(job["id"] == ORIGINAL_JOB and job["run_id"] == ORIGINAL_RUN and job["head_sha"] == ORIGINAL_HEAD and
             job["status"] == "completed" and job["conclusion"] == "failure", "Original directory job mismatch")
        steps = {row["name"]: row for row in job["steps"]}
        need(len(steps) == len(job["steps"]), "Duplicate original step name")
        for name, conclusion in (
                ("Read only original ZIP directory metadata", "success"),
                ("Publish original directory metadata and any failure", "failure"),
                ("Preserve directory metadata only", "success")):
            need(name in steps and steps[name]["status"] == "completed" and
                 steps[name]["conclusion"] == conclusion, "Original directory stage qualification mismatch")
        artifact = self.api("/actions/artifacts/17902872415", "METADATA_ARTIFACT")
        origin = artifact.get("workflow_run", {})
        need(artifact["id"] == ARTIFACT_ID and artifact["name"] == self.plan["metadata_artifact"]["name"] and
             artifact["size_in_bytes"] == ARCHIVE_BYTES and artifact["digest"] == "sha256:" + ARCHIVE_SHA256 and
             not artifact["expired"] and origin["id"] == ORIGINAL_RUN and origin["head_sha"] == ORIGINAL_HEAD,
             "Fixed metadata artifact identity mismatch")
        return self.api("/actions/artifacts/17902872415/zip", "METADATA_REDIRECT", redirect=True)

    def download(self, location):
        need(self.metadata_transfers == 0, "Only one recovery metadata transfer permitted")
        self.metadata_transfers += 1
        write_json(self.out / "METADATA_TRANSFER_ENTERED.json",
                   {"artifact_id": ARTIFACT_ID, "recovery_transfer_ordinal": 1, "total_metadata_transfer_ordinal": 2,
                    "first_saved_host_download_retained": True, "original_archive_requests": 0,
                    "original_range_requests": 0, "object_acquisitions": 0, "automatic_retries": 0})
        request = urllib.request.Request(location, headers={"Accept-Encoding": "identity"})
        try:
            response = self.opener.open(request, timeout=30)
        except urllib.error.HTTPError as exc:
            response = exc
        data = bytearray()
        with response:
            info = headers_record(response)
            write_json(self.out / "ZIP_FIRST_RESPONSE_HEADERS.json", info)
            while len(data) < ARCHIVE_BYTES + 1:
                chunk = response.read(min(16384, ARCHIVE_BYTES + 1 - len(data)))
                if not chunk:
                    break
                part = len(self.body_parts)
                name = "ZIP_FIRST_RESPONSE_PART_" + str(part).zfill(2) + ".json"
                # Each returned chunk is durable before another read or any payload validation.
                pin = write_json(self.out / name,
                    {"schema": "p196-metadata-artifact-first-response-part-v1", "part": part,
                     "offset": len(data), "raw_bytes": len(chunk), "raw_sha256": sha(chunk),
                     "encoding": "base64", "data": base64.b64encode(chunk).decode("ascii")})
                self.body_parts.append({"path": name, **pin, "raw_bytes": len(chunk), "raw_sha256": sha(chunk)})
                data.extend(chunk)
            raw = bytes(data)
            write_json(self.out / "ZIP_FIRST_RESPONSE_IDENTITY.json",
                       {"artifact_id": ARTIFACT_ID, "raw_bytes": len(raw), "raw_sha256": sha(raw),
                        "parts": self.body_parts, "preserved_before_payload_validation": True})
            need(info["status"] == 200 and info["content_encoding"] == "identity",
                 "Metadata ZIP response status/encoding mismatch")
            need(info["content_length"] in (None, str(ARCHIVE_BYTES)), "Metadata ZIP response length header mismatch")
            need(len(raw) == ARCHIVE_BYTES and sha(raw) == ARCHIVE_SHA256,
                 "Exact small metadata ZIP length/SHA256 mismatch; first response retained")
        return raw

    def decode(self, raw):
        records, members, contents = [], {}, {}
        with zipfile.ZipFile(io.BytesIO(raw), "r") as archive:
            infos = archive.infolist()
            need(len(infos) == MEMBER_COUNT and len({x.filename for x in infos}) == MEMBER_COUNT,
                 "Expected exactly eleven unique original metadata members")
            need(sum(x.file_size for x in infos) <= TEXT_LIMIT, "Expanded metadata exceeds unchanged text bound")
            for item in infos:
                name = item.filename
                path = PurePosixPath(name)
                need(name and str(path) == name and not path.is_absolute() and
                     all(p not in ("", ".", "..") for p in path.parts) and
                     "\\" not in name and not any(ord(c) < 32 for c in name),
                     "Unsafe metadata member path")
                mode = (item.external_attr >> 16) & 0xFFFF
                need(not item.is_dir() and (stat.S_IFMT(mode) in (0, stat.S_IFREG)) and
                     not item.flag_bits & (1 | 64 | 8192) and item.compress_type in (0, 8),
                     "Unsupported metadata member type or encoding")
                need(0 <= item.file_size <= TEXT_LIMIT and 0 <= item.compress_size <= ARCHIVE_BYTES and
                     0 <= item.header_offset < ARCHIVE_BYTES, "Metadata ZIP member bounds")
                if name.startswith(REPORT_MEMBER_PREFIX):
                    leaf = name[len(REPORT_MEMBER_PREFIX):]
                    need(leaf in REPORT_FIXED or RANGE_NAME.fullmatch(leaf), "Unexpected original report member")
                    target = "original/report/" + leaf
                    group = "report"
                elif name.startswith(TEMP_MEMBER_PREFIX):
                    leaf = name[len(TEMP_MEMBER_PREFIX):]
                    need(leaf in TEMP_FIXED, "Unexpected original temporary member")
                    target = "original/runner_temp/" + leaf
                    group = "runner_temp"
                else:
                    raise BoundError("ZIP member is outside the two exact original metadata prefixes")
                with archive.open(item, "r") as stream:
                    payload = stream.read(item.file_size + 1)
                need(len(payload) == item.file_size and zlib.crc32(payload) & 0xFFFFFFFF == item.CRC,
                     "Original metadata member length/CRC mismatch")
                pin = write_bytes(self.out / target, payload)
                records.append({"zip_member": name, "preserved_path": target, **pin, "crc32": item.CRC,
                                "compressed_bytes": item.compress_size})
                members.setdefault(group, {})[leaf] = pin
                contents[(group, leaf)] = payload
        write_json(self.out / "RECOVERED_MEMBERS.json",
                   {"schema": "p196-metadata-only-recovered-members-v1", "archive_sha256": sha(raw),
                    "archive_bytes": len(raw), "member_count": len(records), "records": records,
                    "original_files_unchanged": True, "original_directory_parser_invocations": 0,
                    "original_object_zip_decodes": 0})
        return members, contents, records

    def verify_metadata(self, members, contents):
        report = members.get("report", {})
        need(REPORT_FIXED <= set(report) and set(members.get("runner_temp", {})) == TEMP_FIXED,
             "Required original metadata members are missing")
        get = lambda group, name: parse_json(contents[(group, name)])
        original_plan = self.plan["original_directory_plan"]
        native = self.plan["original_native"]
        artifact = get("report", "ARTIFACT_METADATA.json")
        need(artifact["id"] == native["artifact_id"] and artifact["size_in_bytes"] == native["archive_bytes"] and
             artifact["digest"] == native["archive_digest"] and
             artifact["workflow_run"]["id"] == native["run"] and
             artifact["workflow_run"]["head_sha"] == native["head"], "Original large-archive metadata identity mismatch")
        intent = get("report", "TRANSPORT_INTENT.json")
        need(intent["phase"] == "directory" and intent["artifact_id"] == native["artifact_id"] and
             intent["original_run"] == native["run"] and intent["original_head"] == native["head"] and
             intent["plan_sha256"] == original_plan["sha256"] and
             intent["reader_sha256"] == self.plan["original_directory_reader"]["sha256"] and
             intent["old_object_acquisitions"] == 0, "Original directory intent mismatch")
        guard = get("runner_temp", "DIRECTORY_GUARD.json")
        need(guard["guard"] == "query12_successor_pilot_artifact_directory01" and guard["body_entered_once"] is True and
             guard["original_run"] == native["run"] and guard["artifact_id"] == native["artifact_id"] and
             guard["object_acquisition_budget"] == 0, "Original directory-only guard mismatch")
        receipt = get("report", "DIRECTORY_RECEIPT.json")
        need(receipt["status"] == "DIRECTORY_ONLY_NO_OBJECT_ACQUISITION" and
             receipt["artifact_id"] == native["artifact_id"] and receipt["original_run"] == native["run"] and
             receipt["original_head"] == native["head"] and receipt["archive_bytes"] == native["archive_bytes"] and
             receipt["archive_digest_authenticated_metadata_only"] == native["archive_digest"] and
             receipt["whole_archive_hashed"] is False and receipt["new_object_acquisitions"] == 0 and
             receipt["old_object_acquisitions"] == 0 and receipt["object_decodes"] == 0,
             "Original directory receipt qualification mismatch")
        expected = self.plan["original_selected_objects"]
        need(len(receipt["selected"]) == len(expected) == 9, "Original selected directory row count mismatch")
        for row, pin in zip(receipt["selected"], expected):
            need(row["module"] == pin["module"] and row["name"] == pin["member"] and
                 row["expected_object_sha256"] == pin["object_sha256"] and
                 type(row["object_bytes"]) is int and 0 < row["object_bytes"] <= 32 * 1024 * 1024 and
                 type(row["crc32"]) is int and 0 <= row["crc32"] <= 0xFFFFFFFF,
                 "Original directory row binding mismatch")
        ledger = get("report", "RANGE_LEDGER.json")
        need(len(ledger) in (2, 4) and ledger[0]["kind"] == "EOCD_METADATA" and
             ledger[-1]["kind"] == "CENTRAL_DIRECTORY_METADATA_ONLY", "Original metadata-only ledger shape")
        used = set()
        for ordinal, row in enumerate(ledger):
            need(row["ordinal"] == ordinal and row["status"] == "RETURNED" and row["kind"] in ALLOWED_KINDS and
                 type(row["start"]) is int and type(row["bytes"]) is int and 0 <= row["start"] and
                 0 < row["bytes"] <= TEXT_LIMIT and row["start"] + row["bytes"] <= native["archive_bytes"],
                 "Original metadata range ledger row mismatch")
            pieces = []
            for part, entry in enumerate(row["metadata_chunks"]):
                leaf = entry["path"]
                need(RANGE_NAME.fullmatch(leaf) and leaf not in used and leaf in report, "Original range chunk identity")
                used.add(leaf)
                raw = contents[("report", leaf)]
                need(sha(raw) == entry["sha256"] and len(raw) == entry["bytes"], "Original chunk carrier hash mismatch")
                chunk = parse_json(raw)
                need(chunk["schema"] == "p196-original-directory-first-range-chunk-v1" and
                     chunk["range_ordinal"] == ordinal and chunk["kind"] == row["kind"] and
                     chunk["part"] == part and chunk["encoding"] == "base64" and
                     chunk["archive_start"] == row["start"] + sum(len(x) for x in pieces),
                     "Original metadata chunk coordinates")
                part_raw = base64.b64decode(chunk["data"], validate=True)
                need(len(part_raw) == chunk["raw_bytes"] == entry["raw_bytes"] and
                     sha(part_raw) == chunk["raw_sha256"] == entry["raw_sha256"],
                     "Original metadata chunk raw identity")
                pieces.append(part_raw)
            returned = b"".join(pieces)
            need(len(returned) == row["bytes"] == row["returned_bytes"] and
                 sha(returned) == row["sha256"] == row["returned_sha256"],
                 "Original metadata response integrity mismatch")
            if ordinal == len(ledger) - 1:
                need(sha(returned) == receipt["central_directory_sha256"] and
                     len(returned) == receipt["central_directory_bytes"] and
                     row["start"] == receipt["central_directory_offset"] and
                     row["metadata_chunks"] == receipt["central_directory_chunks"], "Original directory raw binding mismatch")
        need(set(report) == REPORT_FIXED | used, "Unreferenced original metadata member")
        result = get("report", "TRANSPORT_RESULT.json")
        need(result["status"] == "COMPLETE" and result["phase"] == "directory" and
             result["range_requests"] == len(ledger) and result["whole_archive_hashed"] is False and
             result["new_object_acquisitions"] == result["old_object_acquisitions"] == result["new_object_zip_decodes"] == 0 and
             result["proof_execution"] is False, "Original reader success qualification mismatch")
        driver = get("report", "DRIVER_RESULT.json")
        need(driver["exit_code"] == 0 and driver["phase"] == "directory" and
             driver["original_run"] == native["run"] and driver["artifact_id"] == native["artifact_id"] and
             driver["new_object_acquisitions"] == driver["old_object_acquisitions"] == 0 and
             driver["proof_execution"] is False, "Original driver receipt mismatch")
        need(contents[("report", "driver.log")] == contents[("runner_temp", "driver.log")],
             "Two original driver-log copies differ")
        return {"original_directory_receipt": report["DIRECTORY_RECEIPT.json"],
                "original_range_ledger": report["RANGE_LEDGER.json"], "original_range_count": len(ledger),
                "selected_count": len(receipt["selected"]), "directory_metadata_verified_only": True,
                "original_directory_parser_invocations": 0, "original_range_requests": 0,
                "original_large_archive_downloads": 0, "object_acquisitions": 0, "object_decodes": 0}

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--plan", required=True)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))
    resource.setrlimit(resource.RLIMIT_AS, (8589934592, 8589934592))
    affinity = sorted(os.sched_getaffinity(0))
    need(bool(affinity), "No runner CPU affinity available")
    os.sched_setaffinity(0, {affinity[0]})
    need(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Recovery attempt must be one")
    plan = parse_json(Path(args.plan).read_bytes())
    fixed = plan["metadata_artifact"]
    need(plan["repository"] == REPOSITORY and fixed["id"] == ARTIFACT_ID and fixed["bytes"] == ARCHIVE_BYTES and
         fixed["sha256"] == ARCHIVE_SHA256 and fixed["run"] == ORIGINAL_RUN and fixed["job"] == ORIGINAL_JOB and
         fixed["head"] == ORIGINAL_HEAD and plan["recovery_metadata_transfer_budget"] == 1 and
         plan["total_metadata_transfer_ordinal"] == 2 and plan["original_archive_download_budget"] == 0 and
         plan["original_range_request_budget"] == 0 and plan["new_object_acquisition_budget"] == 0 and
         plan["old_object_acquisition_budget"] == 0 and plan["object_decode_budget"] == 0,
         "Fixed metadata-only plan mismatch")
    out = Path(args.output)
    need(not out.exists(), "Recovery report already exists; no repeat")
    out.mkdir(parents=True)
    recovery = Recovery(plan, out)
    write_json(out / "RECOVERY_INTENT.json",
               {"guard": plan["guard"], "metadata_artifact": fixed, "total_metadata_transfer_ordinal": 2,
                "first_host_custody": plan["first_host_custody"], "root_activation_only": True,
                "original_publisher_failure_preserved": True, "proof_execution": False})
    try:
        location = recovery.bind()
        raw = recovery.download(location)
        del location
        members, contents, records = recovery.decode(raw)
        qualified = recovery.verify_metadata(members, contents)
        result = {"status": "COMPLETE_METADATA_ONLY_ORIGINAL_OBJECT_CUSTODY_PENDING",
                  "metadata_artifact_sha256": sha(raw), "metadata_artifact_bytes": len(raw),
                  "recovery_metadata_transfers": recovery.metadata_transfers,
                  "total_metadata_transfer_ordinal": 2, "original_member_count": len(records),
                  "first_host_download_retained": True, "original_reader_success": True,
                  "original_publisher_failure": True, **qualified, "proof_execution": False}
        write_json(out / "RECOVERY_RESULT.json", result)
        print(json.dumps(result), flush=True)
    except BaseException as exc:
        result = {"status": "FAILED_PRESERVE_FIRST_METADATA_RESPONSE_NO_RETRY",
                  "error_type": type(exc).__name__,
                  "reason": str(exc) if isinstance(exc, BoundError) else "Recovery exception; credentials withheld",
                  "recovery_metadata_transfers": recovery.metadata_transfers,
                  "total_metadata_transfer_ordinal": 1 + recovery.metadata_transfers,
                  "preserved_body_parts": recovery.body_parts, "original_archive_requests": 0,
                  "original_range_requests": 0, "object_acquisitions": 0, "object_decodes": 0,
                  "proof_execution": False}
        write_json(out / "RECOVERY_RESULT.json", result)
        print(json.dumps(result), flush=True)
        raise SystemExit(1)

if __name__ == "__main__":
    main()

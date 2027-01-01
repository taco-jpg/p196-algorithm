#!/usr/bin/env python3
"""Recover one exact original catalog-measurement artifact without executing its contents."""
import argparse
import base64
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import resource
import signal
import stat
import struct
import sys
import urllib.error
import urllib.parse
import urllib.request
import warnings
import zipfile

ARTIFACT = 18373585201
RUN = 53066396941
HEAD = "61870a24081a940b9bb119c6ec5d038707570518"
NAME = "p196-public-catalog-size-53066396941-1"
EXPECTED_BYTES = 118695238
EXPECTED_SHA256 = "c88cf5ec49f7f9c8a53a95b14178c1aa9b581232a3622dde906a8a8f9e0ba941"
API = "https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/" + str(ARTIFACT)
TARGET = {"commit":"0d4fd0cc34071efcd228e320e540b9988a424251","tree":"2dd0c843e09bac501fdcbacff8d8b4275f1855fd"}
RESULT_PIN = {"bytes":37571,"git_blob":"00eb29b5b542f9184fca7006e7e57f25dce6b147","sha256":"acc4e45b70848996f28cfc854e1076648ee9c97ad186cac126d59803d122819f"}
CATALOG_PIN = {"bytes":114588,"sha256":"1d0d653692899fbee4f288c494eec0b4751ac6d3661252db0045254cb36497c1","git_blob":"497a3c67661447e0249086468b7595fde5771f9d"}
MAP_PIN = {"bytes":97504440,"sha256":"0a6d572eb65a0fa00f348aa56bbe8c7502f13286d037c619243c40f749461ad4","git_blob":"c424c7f830ad31479726ae582171530e1a51e6f6"}
ORDER = ("docs/catalog/files.csv", "docs/catalog/sources.json", "docs/catalog/projects.json",
         "docs/catalog/endpoints.csv", "docs/catalog/audits.json", "docs/catalog/archives.csv.gz",
         "docs/catalog/duplicates.json", "docs/catalog/summary.json", "docs/RESEARCH_INDEX.md",
         "docs/DRAFT_INDEX.md", "docs/FORMALIZATION_BACKLOG.md", "docs/FILE_INDEX.md",
         "docs/ARCHIVE_CONTENTS.md", "docs/COMPUTATION_INDEX.md")
BLOB_CAP = 100663296
PART = 16777216
MEMBER_CAP = 1048576
SELECTED_TOTAL_CAP = 4194304
LOG_CAP = 8388608
CHUNK = 30720
LOG_BYTES = 0


def need(ok, message):
    if not ok:
        raise ValueError(message)


def pin(raw):
    return {"bytes":len(raw), "sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}


def strict_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, "Duplicate JSON key")
            result[key] = value
        return result
    def reject(value):
        raise ValueError("Nonfinite JSON constant")
    return json.loads(raw.decode("utf-8", errors="strict"), object_pairs_hook=pairs, parse_constant=reject)


def json_bytes(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode("utf-8")


def emit(kind, value):
    global LOG_BYTES
    line = "P196_CATALOG_RECOVERY_" + kind + " " + json_bytes(value).decode("utf-8")
    LOG_BYTES += len(line.encode("utf-8"))
    need(LOG_BYTES <= LOG_CAP, "Complete output bound")
    print(line, end="", flush=True)


def emit_payload(role, raw):
    identity = pin(raw)
    chunks = (len(raw) + CHUNK - 1) // CHUNK
    emit("PAYLOAD_BEGIN", {"role":role, "identity":identity, "parts":chunks})
    for index in range(chunks):
        offset = index * CHUNK
        part = raw[offset:offset + CHUNK]
        emit("PAYLOAD_PART", {"role":role, "index":index, "offset":offset,
                             "identity":pin(part), "base64":base64.b64encode(part).decode("ascii")})
    emit("PAYLOAD_END", {"role":role, "identity":identity, "parts":chunks})


def inventory(archive):
    entries = archive.infolist()
    need(0 < len(entries) <= 5000, "Archive member bound")
    seen, rows, total = set(), [], 0
    for entry in entries:
        name = entry.filename
        path = PurePosixPath(name)
        parts = name[:-1].split("/") if name.endswith("/") else name.split("/")
        need(name and name not in seen and not path.is_absolute()
             and all(part not in ("", ".", "..") for part in parts)
             and "\\" not in name and "\0" not in name, "Unsafe or duplicate member path")
        need(not entry.flag_bits & 1 and entry.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
             "Unsupported encrypted or compressed member")
        mode = entry.external_attr >> 16
        need(not stat.S_ISLNK(mode) and stat.S_IFMT(mode) in (0, stat.S_IFREG, stat.S_IFDIR),
             "Archive special file")
        need(0 <= entry.file_size <= 2147483648 and 0 <= entry.compress_size <= EXPECTED_BYTES
             and 0 <= entry.header_offset < EXPECTED_BYTES, "Archive size or offset")
        total += entry.file_size
        need(total <= 2147483648, "Aggregate uncompressed bound")
        seen.add(name)
        rows.append({"path":name, "bytes":entry.file_size, "crc32":entry.CRC,
                     "compressed_bytes":entry.compress_size, "compression":entry.compress_type,
                     "header_offset":entry.header_offset, "mode":mode, "directory":entry.is_dir()})
    return rows, total


def locate(archive, rows):
    reports = [row["path"] for row in rows if not row["directory"]
               and PurePosixPath(row["path"]).name == "catalog-output-size.json"]
    need(len(reports) == 1, "Unique complete catalog measurement report")
    parent = str(PurePosixPath(reports[0]).parent)
    prefix = "" if parent == "." else parent + "/"
    names = {row["path"] for row in rows if not row["directory"]}
    phase = prefix + "phases/010-measure-exact-catalog-output-sizes/"
    wanted = [reports[0], prefix + "result.json"]
    wanted += sorted(name for name in names if name.startswith(phase)
                     and "/" not in name[len(phase):])
    need(all(name in names for name in wanted) and len(wanted) >= 4
         and phase + "stdout.log" in wanted and phase + "stderr.log" in wanted,
         "Complete report, controller result, and original phase streams")
    need(len(wanted) <= 12, "Bounded exact phase member count")
    payloads, total = {}, 0
    for name in wanted:
        entry = archive.getinfo(name)
        need(entry.file_size <= MEMBER_CAP, "Selected complete member bound")
        raw = archive.read(entry)
        need(len(raw) == entry.file_size, "Selected complete CRC-read length")
        total += len(raw)
        need(total <= SELECTED_TOTAL_CAP, "Selected complete aggregate bound")
        need(raw.decode("utf-8", errors="strict").encode("utf-8") == raw, "Exact UTF-8 inverse")
        payloads[name] = raw
    return prefix, reports[0], payloads


def validate_report(report, result_raw):
    need(pin(result_raw) == RESULT_PIN, "Exact previously logged controller result")
    result = strict_json(result_raw)
    need(report.get("schema") == "p196.public-catalog.exact-output-size-measurement.v1"
         and report.get("status") == "PASS_MEASUREMENT_ONLY" and report.get("target") == TARGET
         and report.get("catalog") == CATALOG_PIN and report.get("input_manifest") == MAP_PIN
         and report.get("blob_cap") == BLOB_CAP, "Pinned successful report")
    need(report.get("output_count") == 14 and len(report.get("outputs", [])) == 14
         and tuple(row["path"] for row in report["outputs"]) == ORDER, "Exact generated output domain and order")
    models = report.get("owned_models")
    need(type(models) is list and len(models) == 8 and all(row.get("status") == "PASS" for row in models),
         "All original inverse models passed")
    need(report.get("unchanged_catalog_and_manifest") is True
         and report.get("unchanged_generated_outputs") is True
         and report.get("generated_outputs_installed") is False
         and report.get("before_generated") == report.get("after_generated")
         and set(report.get("before_generated", {})) == set(ORDER), "Original nonmutation assertions")
    total, oversized = 0, []
    for row in report["outputs"]:
        identity = row["identity"]
        size = identity["bytes"]
        need(type(size) is int and size >= 0 and len(identity["git_blob"]) == 40
             and len(identity["sha256"]) == 64, "Exact output identity shape")
        need(row["within_unchanged_blob_cap"] is (size <= BLOB_CAP), "Literal production cap comparison")
        total += size
        if size > BLOB_CAP:
            oversized.append(row["path"])
            need(type(row.get("lossless_gzip_measurement")) is dict, "Complete original lossless measurement")
    need(total == report.get("raw_total_bytes") and total <= 2147483648
         and report.get("oversized_outputs") == oversized
         and report.get("first_oversized_in_write_order") == (oversized[0] if oversized else None),
         "All original output totals and first oversized output")
    return {"report_schema":report["schema"], "report_status":report["status"], "target":TARGET,
            "output_count":14, "owned_models":8, "raw_total_bytes":total,
            "oversized_outputs":oversized, "first_oversized_in_write_order":report["first_oversized_in_write_order"],
            "controller_result":pin(result_raw), "controller_result_keys":sorted(result),
            "native_acceptance":False, "production_format_selected":False}


def make_zip(entries):
    stream = io.BytesIO()
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", UserWarning)
        with zipfile.ZipFile(stream, "w", compression=zipfile.ZIP_STORED) as archive:
            for name, raw, mode in entries:
                info = zipfile.ZipInfo(name)
                info.external_attr = mode << 16
                archive.writestr(info, raw)
    return stream.getvalue()


def self_tests():
    regular = stat.S_IFREG | 0o644
    valid = [("e/catalog-output-size.json", b"{}", regular), ("e/result.json", b"{}", regular),
             ("e/phases/010-measure-exact-catalog-output-sizes/stdout.log", b"ok", regular),
             ("e/phases/010-measure-exact-catalog-output-sizes/stderr.log", b"", regular)]
    count = 0
    with zipfile.ZipFile(io.BytesIO(make_zip(valid))) as archive:
        rows, _ = inventory(archive)
        prefix, report, payloads = locate(archive, rows)
        need(prefix == "e/" and report == "e/catalog-output-size.json" and len(payloads) == 4,
             "Safe archive model")
        count += 1
    bad_cases = [
        valid + [("../escape", b"x", regular)],
        valid + [("/absolute", b"x", regular)],
        valid + [("e/link", b"target", stat.S_IFLNK | 0o777)],
        valid + [valid[0]],
        valid + [("other/catalog-output-size.json", b"{}", regular)],
        valid + [("e/back\\slash", b"x", regular)],
    ]
    for entries in bad_cases:
        try:
            with zipfile.ZipFile(io.BytesIO(make_zip(entries))) as archive:
                rows, _ = inventory(archive)
                locate(archive, rows)
        except (ValueError, zipfile.BadZipFile):
            count += 1
        else:
            raise ValueError("Unsafe synthetic archive accepted")
    raw = bytearray(make_zip(valid))
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        entry = archive.getinfo("e/catalog-output-size.json")
        offset = entry.header_offset
        name_size, extra_size = struct.unpack_from("<HH", raw, offset + 26)
        data_offset = offset + 30 + name_size + extra_size
    raw[data_offset] ^= 1
    try:
        with zipfile.ZipFile(io.BytesIO(raw)) as archive:
            rows, _ = inventory(archive)
            locate(archive, rows)
    except (ValueError, zipfile.BadZipFile):
        count += 1
    else:
        raise ValueError("CRC corruption accepted")
    need(count == 8, "Exact eight before-network archive checks")
    return count


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def recover(out):
    need(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Original endpoint recovery must be first run attempt")
    need(os.environ.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm", "Exact repository")
    out.mkdir(parents=True, exist_ok=False)
    resource.setrlimit(resource.RLIMIT_AS, (1073741824, 1073741824))
    resource.setrlimit(resource.RLIMIT_FSIZE, (100663296, 100663296))
    resource.setrlimit(resource.RLIMIT_CPU, (180, 180))
    resource.setrlimit(resource.RLIMIT_NOFILE, (128, 128))
    signal.signal(signal.SIGALRM, lambda *_: (_ for _ in ()).throw(TimeoutError("Recovery wall bound")))
    signal.alarm(360)
    state = {"schema":"p196.organization.catalog-measurement-first-zip-recovery.v1", "status":"FAILED",
             "artifact_id":ARTIFACT, "run_id":RUN, "head":HEAD, "target":TARGET,
             "original_LOG_requests":0, "metadata_requests":0, "original_ZIP_requests":0,
             "storage_requests":0, "ref_writes":0, "native_execution":False, "native_acceptance":False,
             "archive_contents_executed":False, "archive_parts":[], "whole_archive_retained":False}
    try:
        state["before_network_self_tests"] = self_tests()
        opener = urllib.request.build_opener(NoRedirect)
        headers = {"Authorization":"Bearer " + os.environ["P196_GITHUB_TOKEN"],
                   "Accept":"application/vnd.github+json", "X-GitHub-Api-Version":"2022-11-28",
                   "User-Agent":"p196-catalog-report-exact-original-reader"}
        state["metadata_requests"] += 1
        with opener.open(urllib.request.Request(API, headers=headers), timeout=30) as response:
            meta_raw = response.read(65537)
        need(len(meta_raw) <= 65536, "Complete bounded metadata")
        meta = strict_json(meta_raw)
        need(meta["id"] == ARTIFACT and meta["name"] == NAME and meta["size_in_bytes"] == EXPECTED_BYTES
             and meta["expired"] is False and meta["digest"] == "sha256:" + EXPECTED_SHA256
             and meta["workflow_run"]["id"] == RUN and meta["workflow_run"]["head_sha"] == HEAD
             and meta["workflow_run"]["repository_id"] == 1417407400, "Exact original artifact metadata")
        (out / "metadata.json").write_bytes(meta_raw)
        emit_payload("metadata.json", meta_raw)
        state["original_ZIP_requests"] += 1
        try:
            response = opener.open(urllib.request.Request(API + "/zip", headers=headers), timeout=30)
        except urllib.error.HTTPError as redirect:
            need(redirect.code in (301, 302, 303, 307, 308), "Original artifact redirect")
            location = redirect.headers.get("Location", "")
            parsed = urllib.parse.urlsplit(location)
            host = parsed.hostname or ""
            need(parsed.scheme == "https" and not parsed.username and not parsed.password
                 and parsed.port in (None, 443)
                 and (host.endswith(".blob.core.windows.net") or host.endswith(".githubusercontent.com")
                      or host.endswith(".actions.githubusercontent.com")), "Expected artifact storage host")
            state["storage_requests"] += 1
            response = opener.open(urllib.request.Request(location, headers={"User-Agent":headers["User-Agent"]}), timeout=60)
        with response:
            raw = response.read(EXPECTED_BYTES + 1)
        state["archive_observed"] = pin(raw)
        (out / "original-archive").mkdir()
        for index, offset in enumerate(range(0, len(raw), PART)):
            part = raw[offset:offset + PART]
            path = "original-archive/part-%03d.bin" % index
            (out / path).write_bytes(part)
            state["archive_parts"].append({"index":index, "offset":offset, "path":path, "identity":pin(part)})
        (out / "archive-parts.json").write_bytes(json_bytes(state["archive_parts"]))
        need(len(raw) == EXPECTED_BYTES and hashlib.sha256(raw).hexdigest() == EXPECTED_SHA256,
             "Complete original ZIP identity")
        state["whole_archive_retained"] = True
        emit_payload("archive-parts.json", (out / "archive-parts.json").read_bytes())
        with zipfile.ZipFile(io.BytesIO(raw)) as archive:
            rows, total = inventory(archive)
            inventory_raw = json_bytes({"schema":"p196.original-zip-member-inventory.v1",
                                        "archive":pin(raw), "member_count":len(rows),
                                        "uncompressed_bytes":total, "members":rows,
                                        "unselected_member_CRCs_not_read":True})
            need(len(inventory_raw) <= 2097152, "Complete inventory bound")
            (out / "inventory.json").write_bytes(inventory_raw)
            emit_payload("inventory.json", inventory_raw)
            prefix, report_path, payloads = locate(archive, rows)
        (out / "selected").mkdir()
        selected = []
        for index, (path, data) in enumerate(payloads.items()):
            local = "selected/%02d-%s" % (index, PurePosixPath(path).name)
            (out / local).write_bytes(data)
            selected.append({"original_path":path, "retained_path":local, "identity":pin(data),
                             "complete_CRC_read":True, "complete_UTF8_inverse":True})
            emit_payload("original-member:" + path, data)
        report = strict_json(payloads[report_path])
        validation = validate_report(report, payloads[prefix + "result.json"])
        validation_raw = json_bytes(validation)
        (out / "validation.json").write_bytes(validation_raw)
        emit_payload("validation.json", validation_raw)
        state.update(status="RECOVERED_COMPLETE_MEASUREMENT_REPORT", report=pin(payloads[report_path]),
                     controller_result=RESULT_PIN, selected=selected, validation=pin(validation_raw),
                     inventory=pin(inventory_raw), archive_member_count=len(rows),
                     selected_complete_CRC_reads=len(selected), uncompressed_bytes=total)
    except BaseException as error:
        state["failure"] = {"type":type(error).__name__, "message":str(error)[:1000]}
    finally:
        signal.alarm(0)
        raw_receipt = json_bytes(state)
        (out / "receipt.json").write_bytes(raw_receipt)
        emit_payload("receipt.json", raw_receipt)
    return 0 if state["status"] == "RECOVERED_COMPLETE_MEASUREMENT_REPORT" else 1


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--output")
    args = parser.parse_args()
    if args.self_test:
        need(args.output is None, "Self-tests have no output directory or network")
        emit("SELF_TESTS", {"status":"PASS", "count":self_tests(), "network_requests":0})
        return 0
    need(args.output is not None, "Explicit dedicated output directory")
    return recover(Path(args.output))


if __name__ == "__main__":
    raise SystemExit(main())

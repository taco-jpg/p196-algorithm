#!/usr/bin/env python3
"""Recover exact catalog evidence from its saved first-recovery wrapper; never reacquire the original."""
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

ARTIFACT = 18373941825
RUN = 53070715786
HEAD = "72a658868411c68225da3d746381586417e80bbe"
NAME = "p196-catalog-size-recovery-53070715786-1"
EXPECTED_BYTES = 119060963
EXPECTED_SHA256 = "e68e1eff1f4f47622a53efc35e9b5b173690bad4e9893a3486ff0a6e83fd637b"
ORIGINAL_ARTIFACT = 18373585201
ORIGINAL_PIN = {"bytes":118695238,"git_blob":"95a46670c5934ad7e5bf0770e3df447aefbcbf94","sha256":"c88cf5ec49f7f9c8a53a95b14178c1aa9b581232a3622dde906a8a8f9e0ba941"}
FIRST_RECEIPT_PIN = {"bytes":2676,"sha256":"f71ffb3f5e18f5c60a99047092759f5f93b8472348fd60f5efa6a7d08998d5d6","git_blob":"6b702478cfce881e07f1c9349aedacb6510fd30c"}
FIRST_INVENTORY_PIN = {"bytes":358762,"sha256":"dab85dc2ffbc66693a592e29c884b94f0151308c88e759d2b35ae278a3c95085","git_blob":"5bb163d62fd0c05d89dc641491493fc4a7e49d17"}
ORIGINAL_PARTS_INDEX_PIN = {"bytes":1828,"sha256":"61ff7b1e860eaa80e226caa7037a64fde350267611a55be6a7b3d1fea9a66f63","git_blob":"fbd0f7d012538c05adafe994e75a949bb9d3a6a7"}
ORIGINAL_PARTS = [{"identity":{"bytes":16777216,"git_blob":"5eb630a6c2f38378733bb6c7b4465d7a151b3b87","sha256":"3d776d1accb0be107cbbc4af47b0326b9565bc84ce1d419452cf8a093c8cff1b"},"index":0,"offset":0,"path":"original-archive/part-000.bin"},{"identity":{"bytes":16777216,"git_blob":"f50ea53290ecdcd60c5f45c307a52846d7d69ece","sha256":"dd968a046594b1bfd8a0fcdb5855d557423a2dbd259479751daed018f1d37358"},"index":1,"offset":16777216,"path":"original-archive/part-001.bin"},{"identity":{"bytes":16777216,"git_blob":"928e42c2cd5e6972efbf123af4aac396223bc880","sha256":"ba04613a0b94fa904f1006dc3805df5d9c3df623548ed8db6055081f9633d3e0"},"index":2,"offset":33554432,"path":"original-archive/part-002.bin"},{"identity":{"bytes":16777216,"git_blob":"5eb9ea32c32b21fcf83bf355e8cc56df216186ca","sha256":"ea58ba9f933e0cf1a72f775a084a4034abd0a822e0698b45635e1ae070189ffa"},"index":3,"offset":50331648,"path":"original-archive/part-003.bin"},{"identity":{"bytes":16777216,"git_blob":"e8e4e4881fefdbc504f7852594ba7cd8a79a35ba","sha256":"2f5c15c9fda5deb4146dd9f3a545c1d7f13e192b74bc2846e0bc061a4177c217"},"index":4,"offset":67108864,"path":"original-archive/part-004.bin"},{"identity":{"bytes":16777216,"git_blob":"a43cf2a21c0645be3bbf1d4d3c668675079f29b6","sha256":"1036f4099eae8511dd76af1a0724d4380e5406811f3fcf89b19d266558a73ac0"},"index":5,"offset":83886080,"path":"original-archive/part-005.bin"},{"identity":{"bytes":16777216,"git_blob":"96fb42fcc625c9b043de949798ca905683bad464","sha256":"5414e631c1acf8f0c9885e7df55bd34493f88dcb07cedf70a63bd55686f3d65d"},"index":6,"offset":100663296,"path":"original-archive/part-006.bin"},{"identity":{"bytes":1254726,"git_blob":"487ec573b000c4f946d6c7334e8245c631dece51","sha256":"c629bcb00c82307dbcd3e1164b70a7426e4a81a87a5dcb5fdf1bf5e21074d35f"},"index":7,"offset":117440512,"path":"original-archive/part-007.bin"}]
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


def inventory(archive, archive_bytes=EXPECTED_BYTES):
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
        need(0 <= entry.file_size <= 2147483648 and 0 <= entry.compress_size <= archive_bytes
             and 0 <= entry.header_offset < archive_bytes, "Archive size or offset")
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
    phase = prefix + "phases/010-measure-exact-catalog-output-sizes"
    wanted = [reports[0], prefix + "result.json"]
    wanted += [phase + suffix for suffix in (".result.json", ".started.json", ".stderr", ".stdout")]
    need(all(name in names for name in wanted) and len(wanted) == 6,
         "Complete report, controller result, and exact four flat original phase files")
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


def retain_part(out, path, raw):
    target = out / path
    target.parent.mkdir(parents=True, exist_ok=True)
    with target.open("xb") as stream:
        need(stream.write(raw) == len(raw), "Complete retained part write")
        stream.flush()
        os.fsync(stream.fileno())
    need(target.read_bytes() == raw, "Whole retained part readback")


def restore_parts(archive, rows, prefix, expected_parts, expected_whole, out=None):
    need(type(expected_parts) is list and len(expected_parts) == 8, "Exact eight saved original parts")
    selected = [row["path"] for row in rows if not row["directory"]
                and row["path"].startswith(prefix + "original-archive/")]
    expected_names, chunks, offset = [], [], 0
    for index, part in enumerate(expected_parts):
        need(type(part) is dict and set(part) == {"index", "offset", "path", "identity"}
             and type(part["index"]) is int and part["index"] == index
             and type(part["offset"]) is int and part["offset"] == offset
             and part["path"] == "original-archive/part-%03d.bin" % index,
             "Contiguous exact saved part selector")
        identity = part["identity"]
        need(type(identity) is dict and set(identity) == {"bytes", "sha256", "git_blob"}
             and type(identity["bytes"]) is int and 0 < identity["bytes"] <= PART,
             "Typed bounded saved part identity")
        name = prefix + part["path"]
        expected_names.append(name)
        entry = archive.getinfo(name)
        need(not entry.is_dir() and entry.file_size == identity["bytes"], "Exact saved part size")
        raw = archive.read(entry)
        need(pin(raw) == identity, "Whole saved part CRC and identity")
        if out is not None:
            retain_part(out, part["path"], raw)
        chunks.append(raw)
        offset += len(raw)
    need(set(selected) == set(expected_names) and len(selected) == 8,
         "No missing or additional saved original part")
    need(type(expected_whole["bytes"]) is int and 0 < expected_whole["bytes"] <= 134217728
         and offset == expected_whole["bytes"], "Exact reconstructed original byte count")
    raw = b"".join(chunks)
    need(pin(raw) == expected_whole, "Complete original ZIP reconstructed byte identity")
    return raw


def recover_saved(archive, rows, out):
    names = {row["path"] for row in rows if not row["directory"]}
    receipts = [name for name in names if PurePosixPath(name).name == "receipt.json"]
    need(len(receipts) == 1, "Unique saved first-recovery receipt")
    parent = str(PurePosixPath(receipts[0]).parent)
    prefix = "" if parent == "." else parent + "/"
    selected = {}
    for file, expected in (("receipt.json", FIRST_RECEIPT_PIN),
                           ("archive-parts.json", ORIGINAL_PARTS_INDEX_PIN),
                           ("inventory.json", FIRST_INVENTORY_PIN)):
        name = prefix + file
        need(name in names, "Complete saved first-recovery records")
        entry = archive.getinfo(name)
        need(entry.file_size == expected["bytes"] and entry.file_size <= 2097152,
             "Exact saved record size")
        raw = archive.read(entry)
        need(pin(raw) == expected, "Whole saved original record identity")
        selected[file] = raw
        retain_part(out, "first-recovery/" + file, raw)
        if file != "inventory.json":
            emit_payload("first-recovery:" + file, raw)
    receipt = strict_json(selected["receipt.json"])
    need(receipt["artifact_id"] == ORIGINAL_ARTIFACT and receipt["original_ZIP_requests"] == 1
         and receipt["whole_archive_retained"] is True and receipt["status"] == "FAILED"
         and receipt["archive_observed"] == ORIGINAL_PIN
         and selected["archive-parts.json"] == json_bytes(ORIGINAL_PARTS),
         "Closed original acquisition and literal eight-part record")
    original = restore_parts(archive, rows, prefix, ORIGINAL_PARTS, ORIGINAL_PIN, out)
    return original, prefix


def self_tests():
    regular = stat.S_IFREG | 0o644
    valid = [("e/catalog-output-size.json", b"{}", regular), ("e/result.json", b"{}", regular),
             ("e/phases/010-measure-exact-catalog-output-sizes.result.json", b"{}", regular),
             ("e/phases/010-measure-exact-catalog-output-sizes.started.json", b"{}", regular),
             ("e/phases/010-measure-exact-catalog-output-sizes.stdout", b"ok", regular),
             ("e/phases/010-measure-exact-catalog-output-sizes.stderr", b"", regular)]
    count = 0
    with zipfile.ZipFile(io.BytesIO(make_zip(valid))) as archive:
        rows, _ = inventory(archive)
        prefix, report, payloads = locate(archive, rows)
        need(prefix == "e/" and report == "e/catalog-output-size.json" and len(payloads) == 6,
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
    nested = valid[:2] + [
        ("e/phases/010-measure-exact-catalog-output-sizes/stdout.log", b"ok", regular),
        ("e/phases/010-measure-exact-catalog-output-sizes/stderr.log", b"", regular)]
    layouts = [nested] + [valid[:index] + valid[index + 1:] for index in range(1, 6)]
    for entries in layouts:
        try:
            with zipfile.ZipFile(io.BytesIO(make_zip(entries))) as archive:
                rows, _ = inventory(archive)
                locate(archive, rows)
        except (ValueError, zipfile.BadZipFile):
            count += 1
        else:
            raise ValueError("Incomplete or obsolete phase layout accepted")
    parts, entries, offset = [], [], 0
    original = b""
    for index in range(8):
        raw = bytes([65 + index]) * (index + 1)
        path = "original-archive/part-%03d.bin" % index
        parts.append({"index":index, "offset":offset, "path":path, "identity":pin(raw)})
        entries.append((path, raw, regular))
        original += raw
        offset += len(raw)
    def saved_model(selected, expected_parts, expected_whole):
        with zipfile.ZipFile(io.BytesIO(make_zip(selected))) as archive:
            rows, _ = inventory(archive)
            return restore_parts(archive, rows, "", expected_parts, expected_whole)
    need(saved_model(entries, parts, pin(original)) == original, "Whole eight-part byte inverse model")
    count += 1
    bad_parts = []
    bad_parts.append((entries[:-1], parts, pin(original)))
    changed = list(entries)
    changed[3] = (changed[3][0], b"z" * len(changed[3][1]), regular)
    bad_parts.append((changed, parts, pin(original)))
    for key, value in (("index", True), ("offset", 1.0), ("path", parts[0]["path"])):
        table = strict_json(json_bytes(parts))
        table[1][key] = value
        bad_parts.append((entries, table, pin(original)))
    wrong_whole = pin(original)
    wrong_whole["sha256"] = "0" * 64
    bad_parts.append((entries, parts, wrong_whole))
    bad_parts.append((entries + [("original-archive/part-008.bin", b"x", regular)], parts, pin(original)))
    unsafe = strict_json(json_bytes(parts))
    unsafe[0]["path"] = "../part-000.bin"
    bad_parts.append((entries, unsafe, pin(original)))
    for selected, table, whole in bad_parts:
        try:
            saved_model(selected, table, whole)
        except (ValueError, KeyError, zipfile.BadZipFile):
            count += 1
        else:
            raise ValueError("Invalid saved original part model accepted")
    damaged = bytearray(make_zip(entries))
    with zipfile.ZipFile(io.BytesIO(damaged)) as archive:
        entry = archive.getinfo(parts[2]["path"])
        name_size, extra_size = struct.unpack_from("<HH", damaged, entry.header_offset + 26)
        offset = entry.header_offset + 30 + name_size + extra_size
    damaged[offset] ^= 1
    try:
        with zipfile.ZipFile(io.BytesIO(damaged)) as archive:
            rows, _ = inventory(archive)
            restore_parts(archive, rows, "", parts, pin(original))
    except (ValueError, zipfile.BadZipFile):
        count += 1
    else:
        raise ValueError("Corrupt saved original part CRC accepted")
    need(count == 24, "Exact24 before-network archive and reconstruction checks")
    return count


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def recover(out):
    need(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Saved-wrapper recovery must be first run attempt")
    need(os.environ.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm", "Exact repository")
    out.mkdir(parents=True, exist_ok=False)
    resource.setrlimit(resource.RLIMIT_AS, (1073741824, 1073741824))
    resource.setrlimit(resource.RLIMIT_FSIZE, (100663296, 100663296))
    resource.setrlimit(resource.RLIMIT_CPU, (180, 180))
    resource.setrlimit(resource.RLIMIT_NOFILE, (128, 128))
    signal.signal(signal.SIGALRM, lambda *_: (_ for _ in ()).throw(TimeoutError("Recovery wall bound")))
    signal.alarm(360)
    state = {"schema":"p196.organization.catalog-measurement-saved-wrapper-recovery.v1", "status":"FAILED",
             "artifact_id":ARTIFACT, "run_id":RUN, "head":HEAD, "target":TARGET,
             "original_LOG_requests":0, "metadata_requests":0, "original_ZIP_requests":0,
             "saved_wrapper_ZIP_requests":0, "closed_original_artifact":ORIGINAL_ARTIFACT,
             "closed_original_first_receipt":FIRST_RECEIPT_PIN,
             "reconstructed_original_retained":False, "archive_scope":"saved-first-recovery-wrapper",
             "storage_requests":0, "ref_writes":0, "native_execution":False, "native_acceptance":False,
             "archive_contents_executed":False, "archive_parts":[], "whole_archive_retained":False}
    try:
        state["before_network_self_tests"] = self_tests()
        opener = urllib.request.build_opener(NoRedirect)
        headers = {"Authorization":"Bearer " + os.environ["P196_GITHUB_TOKEN"],
                   "Accept":"application/vnd.github+json", "X-GitHub-Api-Version":"2022-11-28",
                   "User-Agent":"p196-catalog-report-saved-wrapper-reader"}
        state["metadata_requests"] += 1
        with opener.open(urllib.request.Request(API, headers=headers), timeout=30) as response:
            meta_raw = response.read(65537)
        need(len(meta_raw) <= 65536, "Complete bounded metadata")
        meta = strict_json(meta_raw)
        need(meta["id"] == ARTIFACT and meta["name"] == NAME and meta["size_in_bytes"] == EXPECTED_BYTES
             and meta["expired"] is False and meta["digest"] == "sha256:" + EXPECTED_SHA256
             and meta["workflow_run"]["id"] == RUN and meta["workflow_run"]["head_sha"] == HEAD
             and meta["workflow_run"]["repository_id"] == 1417407400, "Exact saved recovery artifact metadata")
        (out / "metadata.json").write_bytes(meta_raw)
        emit_payload("metadata.json", meta_raw)
        state["saved_wrapper_ZIP_requests"] += 1
        try:
            response = opener.open(urllib.request.Request(API + "/zip", headers=headers), timeout=30)
        except urllib.error.HTTPError as redirect:
            need(redirect.code in (301, 302, 303, 307, 308), "Saved artifact redirect")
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
        for index, offset in enumerate(range(0, len(raw), PART)):
            part = raw[offset:offset + PART]
            path = "saved-wrapper-archive/part-%03d.bin" % index
            retain_part(out, path, part)
            state["archive_parts"].append({"index":index, "offset":offset, "path":path, "identity":pin(part)})
        retain_part(out, "archive-parts.json", json_bytes(state["archive_parts"]))
        need(len(raw) == EXPECTED_BYTES and hashlib.sha256(raw).hexdigest() == EXPECTED_SHA256,
             "Complete saved wrapper ZIP identity")
        state["whole_archive_retained"] = True
        emit_payload("archive-parts.json", (out / "archive-parts.json").read_bytes())
        with zipfile.ZipFile(io.BytesIO(raw)) as wrapper:
            wrapper_rows, wrapper_total = inventory(wrapper)
            wrapper_inventory = json_bytes({"schema":"p196.saved-wrapper-zip-member-inventory.v1",
                                            "archive":pin(raw), "member_count":len(wrapper_rows),
                                            "uncompressed_bytes":wrapper_total, "members":wrapper_rows,
                                            "unselected_member_CRCs_not_read":True})
            need(len(wrapper_inventory) <= 2097152, "Complete wrapper inventory bound")
            retain_part(out, "wrapper-inventory.json", wrapper_inventory)
            emit("WRAPPER_INVENTORY", {"identity":pin(wrapper_inventory), "members":len(wrapper_rows)})
            original, saved_prefix = recover_saved(wrapper, wrapper_rows, out)
        del raw
        state.update(reconstructed_original_retained=True, original_archive_observed=pin(original),
                     original_archive_parts=ORIGINAL_PARTS, saved_member_prefix=saved_prefix,
                     wrapper_inventory=pin(wrapper_inventory))
        with zipfile.ZipFile(io.BytesIO(original)) as archive:
            rows, total = inventory(archive, ORIGINAL_PIN["bytes"])
            inventory_raw = json_bytes({"schema":"p196.original-zip-member-inventory.v1",
                                        "archive":pin(original), "member_count":len(rows),
                                        "uncompressed_bytes":total, "members":rows,
                                        "unselected_member_CRCs_not_read":True})
            need(pin(inventory_raw) == FIRST_INVENTORY_PIN, "Literal complete2067-member original inventory")
            retain_part(out, "inventory.json", inventory_raw)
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

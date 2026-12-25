#!/usr/bin/env python3
"""DATA-only exact original Uniform grant diagnostic. No network, subprocess, or native work."""
import argparse, binascii, hashlib, json, os, re, stat, sys, zipfile
from pathlib import Path, PurePosixPath

CHUNK = 1048576
MAX_MEMBERS = 4096
MAX_MEMBER_BYTES = 64 * CHUNK
MAX_TOTAL_BYTES = 256 * CHUNK
MAX_SELECTED_FILE_BYTES = 8 * CHUNK
MAX_SELECTED_TOTAL_BYTES = 24 * CHUNK
CONFIG_SCHEMA = "manager181-uniform-grant-diagnostic-config-v1"
RECEIPT_SCHEMA = "manager181-uniform-grant-diagnostic-receipt-v1"
PLAN_SCHEMA = "manager181-uniform-grant-diagnostic-export-plan-v1"
SUCCESS = "COMPLETE_ORIGINAL_GRANT_DIAGNOSTIC_NOT_ACCEPTANCE"

def need(ok, message):
    if not ok:
        raise ValueError(message)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def canonical(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode("utf-8")

def no_duplicates(pairs):
    out = {}
    for key, value in pairs:
        need(key not in out, "Duplicate JSON key")
        out[key] = value
    return out

def decode_json(raw):
    return json.loads(raw.decode("utf-8"), object_pairs_hook=no_duplicates)

def absolute_no_links(value):
    p = Path(value)
    need(p.is_absolute() and ".." not in p.parts and p.resolve(strict=False) == p,
         "Exact absolute no-link path required")
    return p

def regular_open(path):
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC)
    info = os.fstat(fd)
    if not stat.S_ISREG(info.st_mode):
        os.close(fd)
        raise ValueError("Regular input required")
    return os.fdopen(fd, "rb"), info

def fingerprint(s):
    return (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns)

def bounded_read(path, limit):
    stream, before = regular_open(path)
    with stream:
        need(before.st_size <= limit, "Complete input exceeds bound")
        raw = stream.read(limit + 1)
        after = os.fstat(stream.fileno())
    need(len(raw) == before.st_size and fingerprint(before) == fingerprint(after),
         "Input changed during bounded read")
    return raw

def archive_identity(path, expected_bytes):
    stream, before = regular_open(path)
    with stream:
        need(before.st_size == expected_bytes, "Original ZIP byte count differs")
        sha, count = hashlib.sha256(), 0
        while True:
            block = stream.read(CHUNK)
            if not block:
                break
            count += len(block)
            need(count <= expected_bytes, "Original ZIP grew")
            sha.update(block)
        after = os.fstat(stream.fileno())
    need(count == expected_bytes and fingerprint(before) == fingerprint(after),
         "Original ZIP changed")
    return {"bytes": count, "sha256": sha.hexdigest()}

def safe_relative(name, directory=False):
    need(isinstance(name, str) and name and "\0" not in name and "\\" not in name,
         "Invalid ZIP or output path")
    value = name[:-1] if directory and name.endswith("/") else name
    parts = value.split("/")
    need(value and not PurePosixPath(value).is_absolute()
         and all(p not in ("", ".", "..") for p in parts), "Escaping ZIP or output path")
    return value

def write_new(path, raw):
    path = absolute_no_links(path)
    path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    need(path.parent.resolve() == path.parent, "Output parent changed")
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC, 0o600)
    try:
        view = memoryview(raw)
        while view:
            count = os.write(fd, view[:CHUNK])
            need(count > 0, "Incomplete output write")
            view = view[count:]
        os.fsync(fd)
    finally:
        os.close(fd)

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive", type=Path, required=True)
    p.add_argument("--config", type=Path, required=True)
    p.add_argument("--expected-config", required=True)
    p.add_argument("--destination", type=Path, required=True)
    p.add_argument("--receipt", type=Path, required=True)
    args = p.parse_args()
    archive, config_path = absolute_no_links(args.archive), absolute_no_links(args.config)
    destination, receipt_path = absolute_no_links(args.destination), absolute_no_links(args.receipt)
    need(re.fullmatch(r"[0-9a-f]{64}", args.expected_config) is not None, "Invalid exact config pin")
    raw_config = bounded_read(config_path, CHUNK)
    need(digest(raw_config) == args.expected_config, "Diagnostic config bytes differ")
    config = decode_json(raw_config)
    need(config["schema"] == CONFIG_SCHEMA and config["native_calls"] == 0
         and config["network_calls"] == 0 and config["proof_acceptance"] is None,
         "Wrong diagnostic config")
    need(not os.path.lexists(destination) and not os.path.lexists(receipt_path),
         "Fresh isolated destination and receipt required")
    need(archive != config_path and destination not in archive.parents
         and destination not in config_path.parents and destination not in receipt_path.parents
         and receipt_path not in destination.parents, "Input/output namespaces overlap")
    artifact = config["artifact"]
    need(artifact["id"] == 17846259114 and artifact["bytes"] == 13281027
         and artifact["sha256"] == "2f5b797d3ab43a0bc956334d5b39dcf0f85e928132ade68423378df215c8712e"
         and artifact["run_id"] == 51781431862 and artifact["run_attempt"] == 1
         and artifact["job_id"] == 160081580537
         and artifact["head_sha"] == "8cabba3d0477a6d452e96b2211797c690877e7a5",
         "Exact original failed Uniform artifact required")
    need(config["attempt_id"] == "uniformv2_gh51781431862_a1_6dc9ad3f",
         "Wrong original prepared Uniform attempt")
    selectors = config["selection"]
    need(isinstance(selectors, list) and 1 <= len(selectors) <= 32
         and len({r["path"] for r in selectors}) == len(selectors),
         "Duplicate or unbounded diagnostic selectors")
    for row in selectors:
        safe_relative(row["path"])
        need(type(row["required"]) is bool and set(row) == {"path", "required"},
             "Malformed diagnostic selector")
    expected_zip = {"bytes": artifact["bytes"], "sha256": artifact["sha256"]}
    result = {"schema": RECEIPT_SCHEMA, "status": "PREPARING_ORIGINAL_DIAGNOSTIC",
              "artifact": artifact, "attempt_id": config["attempt_id"],
              "config_sha256": args.expected_config, "archive_before": None,
              "archive_after": None, "archive_verified": False, "inventory_complete": False,
              "crc_verified_all_members": False, "missing_required": [],
              "failed_consistency_checks": [], "errors": [], "written_files": [],
              "native_calls": 0, "network_calls": 0, "subprocess_calls": 0,
              "proof_acceptance": None, "accepted_handoff_created": False,
              "original_native_call_count_inferred": None,
              "reconstructed_original_bodies": 0, "exit_code": 2}
    inventory, selected, contents, total = [], [], {}, 0
    destination.mkdir(mode=0o700)
    def emit(relative, raw):
        safe_relative(relative)
        need(len(raw) <= MAX_SELECTED_FILE_BYTES, "Complete export file exceeds8MiB")
        raw.decode("utf-8")
        need(b"\0" not in raw, "NUL byte in selected text body")
        need(sum(r["bytes"] for r in result["written_files"]) + len(raw) <= MAX_SELECTED_TOTAL_BYTES,
             "Complete selected diagnostic exceeds24MiB")
        write_new(destination / relative, raw)
        result["written_files"].append({"path": relative, "bytes": len(raw), "sha256": digest(raw)})
    try:
        result["archive_before"] = archive_identity(archive, artifact["bytes"])
        need(result["archive_before"] == expected_zip, "Original ZIP SHA256 differs")
        stream, before = regular_open(archive)
        with stream, zipfile.ZipFile(stream, "r") as z:
            members = z.infolist()
            need(len(members) <= MAX_MEMBERS, "ZIP member count exceeds4096")
            seen, file_infos = set(), {}
            for info in members:
                need(info.orig_filename == info.filename and len(info.filename) <= 1024,
                     "Truncated or oversized ZIP name")
                directory = info.is_dir()
                name = safe_relative(info.filename, directory)
                need(name not in seen, "Duplicate ZIP path")
                seen.add(name)
                mode = (info.external_attr >> 16) & 0xffff
                kind = stat.S_IFMT(mode)
                need(kind in ((0, stat.S_IFDIR) if directory else (0, stat.S_IFREG)),
                     "Link or special ZIP member forbidden")
                need(not info.flag_bits & 1 and info.compress_type in
                     (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                     "Encrypted or unsupported ZIP member")
                need(0 <= info.file_size <= MAX_MEMBER_BYTES, "ZIP member exceeds64MiB")
                total += info.file_size
                need(total <= MAX_TOTAL_BYTES, "Original ZIP expansion exceeds256MiB")
                if directory:
                    need(info.file_size == 0, "Nonempty directory member")
                else:
                    file_infos[name] = info
            required = [r["path"] for r in selectors if r["required"]]
            need("workflow/wait.full.log" in required and "workflow/wait.outer.json" in required
                 and "terminal-export/export-inventory.json" in required,
                 "Fixed complete failure/log/inventory selectors required")
            anchor = "workflow/wait.full.log"
            prefixes = {name[:-len(anchor)] for name in file_infos
                        if name == anchor or name.endswith("/" + anchor)}
            roots = [prefix for prefix in prefixes if all(prefix + name in file_infos for name in required)]
            need(len(roots) == 1, "Exact diagnostic artifact root is absent or ambiguous")
            root = roots[0]
            wanted = {root + r["path"]: r for r in selectors}
            for info in members:
                name = safe_relative(info.filename, info.is_dir())
                if info.is_dir():
                    with z.open(info, "r") as empty:
                        need(empty.read(1) == b"" and info.CRC == 0, "Directory ZIP CRC differs")
                    inventory.append({"path": info.filename, "directory": True, "bytes": 0,
                                      "sha256": digest(b""), "crc32": info.CRC,
                                      "compressed_bytes": info.compress_size})
                    continue
                sha, crc, count, pieces = hashlib.sha256(), 0, 0, []
                selected_member = name in wanted
                if selected_member:
                    need(info.file_size <= MAX_SELECTED_FILE_BYTES, "Selected original exceeds8MiB")
                with z.open(info, "r") as member:
                    while True:
                        block = member.read(CHUNK)
                        if not block:
                            break
                        count += len(block)
                        need(count <= info.file_size, "ZIP member exceeds declared exact size")
                        sha.update(block)
                        crc = binascii.crc32(block, crc)
                        if selected_member:
                            pieces.append(block)
                need(count == info.file_size and (crc & 0xffffffff) == info.CRC,
                     "Original ZIP member byte count or CRC differs")
                inventory.append({"path": name, "directory": False, "bytes": count,
                                  "sha256": sha.hexdigest(), "crc32": info.CRC,
                                  "compressed_bytes": info.compress_size})
                if selected_member:
                    contents[wanted[name]["path"]] = b"".join(pieces)
            need(fingerprint(before) == fingerprint(os.fstat(stream.fileno())),
                 "Original ZIP changed during inventory")
        result["archive_after"] = archive_identity(archive, artifact["bytes"])
        need(result["archive_after"] == result["archive_before"] == expected_zip,
             "Original ZIP changed after CRC inventory")
        result.update(archive_verified=True, inventory_complete=True, crc_verified_all_members=True,
                      member_count=len(inventory), original_uncompressed_bytes=total,
                      artifact_member_prefix=root)
        for row in selectors:
            raw = contents.get(row["path"])
            if raw is None:
                selected.append({**row, "status": "NOT_PRESENT_IN_ORIGINAL_ARCHIVE"})
                if row["required"]:
                    result["missing_required"].append(row["path"])
                continue
            target = "original/" + row["path"]
            emit(target, raw)
            selected.append({**row, "status": "COMPLETE_ORIGINAL_BYTES",
                             "original_member": root + row["path"], "output": target,
                             "bytes": len(raw), "sha256": digest(raw)})
        need(not result["missing_required"], "Required original diagnostic member missing")
        result["status"] = SUCCESS
        result["exit_code"] = 0
    except BaseException as error:
        result["status"] = "INCOMPLETE_ORIGINAL_DIAGNOSTIC_NO_ACCEPTANCE"
        result["errors"].append({"error_type": type(error).__name__, "message": str(error)[:2048]})
    try:
        emit("diagnostic/member-inventory.json", canonical({
            "schema": "manager181-original-uniform-artifact-member-inventory-v1",
            "artifact": artifact, "inventory_complete": result["inventory_complete"],
            "crc_verified_all_members": result["crc_verified_all_members"], "members": inventory}))
        emit("diagnostic/selection.json", canonical({
            "schema": "manager181-original-uniform-grant-selection-v1",
            "artifact": artifact, "attempt_id": config["attempt_id"], "selected": selected,
            "original_result_interpreted": False, "expected_error_text": None,
            "original_missing_bodies_reconstructed": False}))
    except BaseException as error:
        result["status"] = "INCOMPLETE_ORIGINAL_DIAGNOSTIC_NO_ACCEPTANCE"
        result["exit_code"] = 2
        result["errors"].append({"error_type": type(error).__name__, "message": str(error)[:2048]})
    plan = {"schema": PLAN_SCHEMA, "status": result["status"], "native_calls": 0,
            "proof_acceptance": None, "files": result["written_files"],
            "file_count": len(result["written_files"]),
            "total_bytes": sum(r["bytes"] for r in result["written_files"])}
    plan_raw = canonical(plan)
    write_new(destination / "export-plan.json", plan_raw)
    result["export_plan"] = {"path": "export-plan.json", "bytes": len(plan_raw), "sha256": digest(plan_raw)}
    write_new(receipt_path, canonical(result))
    print(json.dumps({"status": result["status"], "native_calls": 0, "exit_code": result["exit_code"],
                      "member_count": len(inventory), "selected_files": len(result["written_files"])},
                     sort_keys=True))
    return result["exit_code"]

if __name__ == "__main__":
    raise SystemExit(main())

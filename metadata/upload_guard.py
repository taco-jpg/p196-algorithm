#!/usr/bin/env python3
"""Independent, bounded artifact admission. No network, Git, native or member execution."""
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import signal
import stat
import tempfile
import time

MAX_FILES = 2048
MAX_DIRS = 4096
MAX_TOTAL = 3221225472
MAX_FILE = 536870912
MAX_PACK = 2147483648
MAX_WIRE_FILE = 16777216
MAX_WIRE_RESPONSE = 25165824
MAX_ADMISSION = 2097152
MAX_DIAGNOSTIC = 16384
DEADLINE_SECONDS = 600
CHUNK = 65536

def need(value, code):
    if not value:
        raise ValueError(code)

def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}

def encoded(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True,
                       allow_nan=False) + "\n").encode("ascii")

def same_stat(value):
    return (value.st_dev, value.st_ino, value.st_size, value.st_mode, value.st_mtime_ns, value.st_ctime_ns)

def complete_file(path, cap, deadline):
    before = path.lstat()
    need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and 0 <= before.st_size <= cap,
         "REGULAR_BOUNDED_FILE")
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
    fd = os.open(path, flags)
    try:
        need(same_stat(os.fstat(fd)) == same_stat(before), "OPENED_FILE_CHANGED")
        sha = hashlib.sha256()
        git = hashlib.sha1(b"blob " + str(before.st_size).encode("ascii") + b"\0")
        count = 0
        while True:
            need(time.monotonic() < deadline, "UPLOAD_CENSUS_DEADLINE")
            block = os.read(fd, CHUNK)
            if not block:
                break
            count += len(block); need(count <= before.st_size, "FILE_GREW_DURING_CENSUS")
            sha.update(block); git.update(block)
        need(count == before.st_size and same_stat(os.fstat(fd)) == same_stat(before)
             and same_stat(path.lstat()) == same_stat(before), "COMPLETE_STABLE_FILE")
        return {"bytes": count, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}
    finally:
        os.close(fd)

def census(root, deadline, file_cap=MAX_FILE, total_cap=MAX_TOTAL, count_cap=MAX_FILES, dir_cap=MAX_DIRS):
    rows, absent, directories = [], [], []
    total = 0
    def add(path, cap):
        nonlocal total
        relative = path.relative_to(root).as_posix()
        need(0 < len(relative.encode("utf-8")) <= 4096 and
             all(p not in ("", ".", "..", ".git") for p in relative.split("/")) and
             not any(c in relative for c in "\0\r\n\\"), "UPLOAD_PATH")
        if re.fullmatch(r"p196-ledger-integration-wire/source-get-(?:0[1-9]|[1-3][0-9]|4[0-7])\.body", relative):
            cap = min(file_cap, MAX_WIRE_RESPONSE)
        info = path.lstat()
        need(stat.S_ISREG(info.st_mode) and info.st_nlink == 1 and info.st_size <= cap,
             "REGULAR_BOUNDED_FILE")
        need(len(rows) < count_cap and total + info.st_size <= total_cap, "COMBINED_UPLOAD_BOUNDS")
        identity = complete_file(path, cap, deadline)
        total += identity["bytes"]
        rows.append({"path": relative, "identity": identity})
    def directory(path, cap):
        if not path.exists() and not path.is_symlink():
            absent.append(path.relative_to(root).as_posix()); return
        pending = [path]
        while pending:
            need(time.monotonic() < deadline and len(directories) < dir_cap, "DIRECTORY_CENSUS_BOUND")
            current = pending.pop()
            info = current.lstat()
            need(stat.S_ISDIR(info.st_mode) and not current.is_symlink(), "REGULAR_UPLOAD_DIRECTORY")
            directories.append(current.relative_to(root).as_posix())
            with os.scandir(current) as children:
                entries = []
                for entry in children:
                    need(len(entries) < count_cap + dir_cap, "DIRECTORY_ENTRY_BOUND")
                    entries.append(entry)
            for entry in sorted(entries, key=lambda v: v.name):
                p = current / entry.name
                mode = p.lstat().st_mode
                if stat.S_ISDIR(mode):
                    pending.append(p)
                else:
                    add(p, cap)
    directory(root / "p196-ledger-integration-wire", min(file_cap, MAX_WIRE_FILE))
    directory(root / "p196-ledger-integration-evidence", file_cap)
    private = root / "p196-ledger-integration-private"
    if private.exists() or private.is_symlink():
        need(private.is_dir() and not private.is_symlink(), "REGULAR_PRIVATE_DIRECTORY")
        matching, visited = [], 0
        with os.scandir(private) as children:
            for child in children:
                visited += 1
                need(visited <= count_cap + dir_cap, "PRIVATE_DIRECTORY_ENTRY_BOUND")
                if child.name.startswith("measured-pack-"):
                    matching.append(child.name)
                    need(len(matching) <= 3, "MEASURED_PACK_FILE_COUNT")
        need(len(matching) <= 3, "MEASURED_PACK_FILE_COUNT")
        for name in sorted(matching):
            need(re.fullmatch(r"measured-pack-[0-9a-f]{40}\.(?:pack|idx|rev)", name), "MEASURED_PACK_NAME")
            add(private / name, MAX_PACK if name.endswith(".pack") else file_cap)
        catalog = private / "custody-tree" / "catalog.json"
        if catalog.exists() or catalog.is_symlink():
            need(catalog.parent.is_dir() and not catalog.parent.is_symlink(), "REGULAR_CUSTODY_DIRECTORY")
            add(catalog, min(file_cap, 8388608))
        else:
            absent.append("p196-ledger-integration-private/custody-tree/catalog.json")
    else:
        absent.append("p196-ledger-integration-private")
    need(rows, "NO_RETAINABLE_EVIDENCE")
    return {"files": rows, "directories": sorted(directories), "absent": absent, "file_count": len(rows),
            "total_bytes": total, "complete_existing_selected_set": True,
            "complete_integration_or_native_acceptance": False}

def snapshot_files(root, destination, selected, deadline):
    destination.mkdir(mode=0o700, exist_ok=False)
    count, total = 0, 0
    for row in selected["files"]:
        need(time.monotonic() < deadline, "UPLOAD_SNAPSHOT_DEADLINE")
        source = root / row["path"]
        target = destination / row["path"]
        target.parent.mkdir(parents=True, exist_ok=True)
        expected = row["identity"]
        before = source.lstat()
        need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and before.st_size == expected["bytes"],
             "SNAPSHOT_SOURCE_CHANGED")
        fd = os.open(source, os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0))
        copied = 0
        try:
            need(same_stat(os.fstat(fd)) == same_stat(before), "SNAPSHOT_OPEN_CHANGED")
            with target.open("xb") as out:
                while True:
                    need(time.monotonic() < deadline, "UPLOAD_SNAPSHOT_DEADLINE")
                    block = os.read(fd, CHUNK)
                    if not block:
                        break
                    copied += len(block)
                    need(copied <= expected["bytes"], "SNAPSHOT_SOURCE_GREW")
                    out.write(block)
                out.flush(); os.fsync(out.fileno())
            need(copied == expected["bytes"] and same_stat(os.fstat(fd)) == same_stat(before)
                 and same_stat(source.lstat()) == same_stat(before), "SNAPSHOT_SOURCE_UNSTABLE")
        finally:
            os.close(fd)
        need(complete_file(target, expected["bytes"], deadline) == expected, "SNAPSHOT_WHOLE_IDENTITY")
        target.chmod(0o400)
        count += 1; total += copied
    need(count == selected["file_count"] and total == selected["total_bytes"], "SNAPSHOT_COMPLETE_SELECTION")
    return {"file_count": count, "total_bytes": total, "every_complete_identity_verified": True,
            "original_payloads_modified": False}

def owned_cases():
    results = []
    def refusal(fn):
        try:
            fn()
        except ValueError:
            return
        raise ValueError("OWNED_REJECTION_DID_NOT_OCCUR")
    with tempfile.TemporaryDirectory(prefix="p196-owned-upload-guard-") as temporary:
        root = Path(temporary); evidence = root / "p196-ledger-integration-evidence"; evidence.mkdir()
        first = evidence / "one.txt"; first.write_bytes(b"one\n")
        exact = census(root, time.monotonic() + 30)
        need(exact["file_count"] == 1 and exact["files"][0]["identity"] == pin(b"one\n"), "OWNED_VALID_CENSUS")
        copied = snapshot_files(root, root / "owned-snapshot", exact, time.monotonic() + 30)
        need(copied["file_count"] == 1 and
             (root / "owned-snapshot" / exact["files"][0]["path"]).read_bytes() == b"one\n",
             "OWNED_EXACT_SNAPSHOT")
        results.append("complete-file-identity-and-exact-snapshot")
        refusal(lambda: census(root, time.monotonic() + 30, file_cap=3))
        results.append("single-file-overflow")
        second = evidence / "two.txt"; second.write_bytes(b"two\n")
        refusal(lambda: census(root, time.monotonic() + 30, total_cap=7))
        results.append("combined-byte-overflow")
        refusal(lambda: census(root, time.monotonic() + 30, count_cap=1))
        results.append("combined-file-count-overflow")
        second.unlink(); second.symlink_to(first)
        refusal(lambda: census(root, time.monotonic() + 30))
        results.append("symlink-refusal")
        second.unlink()
        refusal(lambda: census(root, time.monotonic() + 30, dir_cap=0))
        results.append("directory-bound")
        wire = root / "p196-ledger-integration-wire"; wire.mkdir()
        for name, cap in (
            ("owned-combined-table.json", MAX_WIRE_FILE),
            ("source-get-01.body", MAX_WIRE_RESPONSE),
            ("source-get-47.body", MAX_WIRE_RESPONSE),
            ("source-get-00.body", MAX_WIRE_FILE),
            ("source-get-48.body", MAX_WIRE_FILE),
            ("nested/source-get-41.body", MAX_WIRE_FILE),
        ):
            p = wire / name; p.parent.mkdir(parents=True, exist_ok=True)
            with p.open("xb") as stream:
                stream.truncate(cap)
            rows = census(root, time.monotonic() + 30)["files"]
            need(any(r["path"] == p.relative_to(root).as_posix() and
                     r["identity"]["bytes"] == cap for r in rows), "WIRE_BOUND")
            with p.open("ab") as stream:
                stream.write(b"x")
            refusal(lambda: census(root, time.monotonic() + 30))
            p.unlink()
            results.append("wire-file-current-cap-and-overflow" if
                           name == "owned-combined-table.json" else "wire:" + name)
        need(first.read_bytes() == b"one\n", "OWNED_PAYLOAD_UNCHANGED")
    return results

def write_new(path, raw, cap):
    need(len(raw) <= cap, "PUBLICATION_RECEIPT_BOUND")
    with path.open("xb") as stream:
        stream.write(raw); stream.flush(); os.fsync(stream.fileno())
    need(path.read_bytes() == raw, "PUBLICATION_RECEIPT_READBACK")

def output(values):
    path = Path(os.environ["GITHUB_OUTPUT"])
    need(path.is_file() and not path.is_symlink(), "PROVIDER_OUTPUT_PATH")
    with path.open("a", encoding="ascii") as stream:
        for key, value in values.items():
            need(key in ("complete", "diagnostic") and value in ("true", "false"), "FINITE_ADMISSION_OUTPUT")
            stream.write(key + "=" + value + "\n")

def main():
    root = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    folder = root / "p196-ledger-integration-publication"
    folder.mkdir(mode=0o700, exist_ok=False)
    diagnostic = {"schema": "p196.post14d.upload-admission.v1", "status": "REFUSED",
                  "complete_artifact_admitted": False, "payloads_modified": False,
                  "original_requests": 0, "native_commands": 0, "owned_cases": None,
                  "selected_inventory": None, "failure": None}
    for kind, bound in ((resource.RLIMIT_CPU, 600), (resource.RLIMIT_AS, 1073741824),
                        (resource.RLIMIT_FSIZE, MAX_PACK), (resource.RLIMIT_CORE, 0)):
        soft, hard = resource.getrlimit(kind)
        value = bound if hard == resource.RLIM_INFINITY else min(bound, hard)
        resource.setrlimit(kind, (value, value))
    def expired(signum, frame):
        raise ValueError("UPLOAD_ADMISSION_DEADLINE")
    signal.signal(signal.SIGALRM, expired); signal.setitimer(signal.ITIMER_REAL, DEADLINE_SECONDS)
    complete = False
    try:
        cases = owned_cases()
        need(len(cases) == 12, "EXACT_TWELVE_UPLOAD_CASES")
        diagnostic["owned_cases"] = {"count": 12, "passed": cases, "actual": True,
                                     "scope": "Owned filesystem bounds only; no integration or native result."}
        deadline = time.monotonic() + DEADLINE_SECONDS
        result = census(root, deadline, total_cap=MAX_TOTAL - MAX_ADMISSION - MAX_DIAGNOSTIC,
                        count_cap=MAX_FILES - 2)
        snapshot = root / "p196-ledger-integration-upload"
        copied = snapshot_files(root, snapshot, result, deadline)
        admission = {"schema": "p196.post14d.upload-admission.complete.v1", "status": "BOUNDED_COMPLETE_SELECTED_SET",
                     "selection": result, "snapshot": copied, "limits": {"files": MAX_FILES, "directories": MAX_DIRS,
                     "total_bytes": MAX_TOTAL, "ordinary_file_bytes": MAX_FILE, "pack_file_bytes": MAX_PACK},
                     "self_excluded": "publication/admission.json",
                     "uploaded_root": "p196-ledger-integration-upload",
                     "metadata_reservation_in_total_and_count": True,
                     "diagnostic_extra_bytes_limit": MAX_DIAGNOSTIC, "admission_extra_bytes_limit": MAX_ADMISSION,
                     "integration_result": "Unchanged true runtime receipts; not inferred by this guard.",
                     "native_acceptance": None}
        raw = encoded(admission)
        write_new(folder / "admission.json", raw, MAX_ADMISSION)
        (snapshot / "publication").mkdir(mode=0o700)
        write_new(snapshot / "publication" / "admission.json", raw, MAX_ADMISSION)
        (snapshot / "publication" / "admission.json").chmod(0o400)
        diagnostic.update(status="ADMITTED", complete_artifact_admitted=True, selected_inventory=pin(raw))
        complete = True
    except BaseException as exc:
        diagnostic["failure"] = {"type": type(exc).__name__,
            "code": str(exc) if type(exc) is ValueError and re.fullmatch("[A-Z0-9_]{1,96}", str(exc))
                    else "UPLOAD_ADMISSION_FAILURE"}
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    raw = encoded(diagnostic)
    write_new(folder / "diagnostic.json", raw, MAX_DIAGNOSTIC)
    if complete:
        write_new(snapshot / "publication" / "diagnostic.json", raw, MAX_DIAGNOSTIC)
        (snapshot / "publication" / "diagnostic.json").chmod(0o400)
    output({"complete": "true" if complete else "false", "diagnostic": "true"})
    print("P196_UPLOAD_ADMISSION " + raw.decode("ascii").strip(), flush=True)
    return 0 if complete else 1

if __name__ == "__main__":
    raise SystemExit(main())

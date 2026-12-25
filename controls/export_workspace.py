#!/usr/bin/env python3
"""Preserve the actual isolated source preparation workspace without accepting it."""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import signal
import stat
import sys
import tarfile
import time

ROOT = Path("/workspace/library-files/.p196-review104")
MAX_FILES = 200000
MAX_BYTES = 10 * 1024**3
MAX_ARCHIVE = 4 * 1024**3
DEADLINE = 900

def need(value, message):
    if not value:
        raise RuntimeError(message)

def encode(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2, allow_nan=False) + "\n").encode()

def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def file_identity(path):
    size = path.stat().st_size
    h = hashlib.sha256()
    g = hashlib.sha1(b"blob " + str(size).encode() + b"\0")
    total = 0
    with path.open("rb") as stream:
        while chunk := stream.read(1024 * 1024):
            total += len(chunk)
            h.update(chunk)
            g.update(chunk)
    need(total == size and path.stat().st_size == size, "File size changed while hashing")
    return {"bytes": total, "sha256": h.hexdigest(), "git_blob": g.hexdigest()}

def fresh(path, raw):
    with path.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    path.chmod(0o600)
    need(path.read_bytes() == raw, "Receipt readback differs")

class ExportInterrupted(BaseException):
    pass

def changed(_signum, _frame):
    raise ExportInterrupted("Source preparation export deadline or interruption")


def process_stat(pid):
    raw = (Path("/proc") / str(pid) / "stat").read_bytes()
    close = raw.rfind(b")")
    need(close >= 0, "Malformed process identity")
    fields = raw[close + 2:].split()
    need(len(fields) >= 20 and int(raw.split(b" ", 1)[0]) == pid, "Incomplete process identity")
    return {"pid": pid, "state": fields[0].decode("ascii"), "ppid": int(fields[1]),
            "session": int(fields[3]), "start_ticks": int(fields[19])}

def same_process(left, right):
    return left["pid"] == right["pid"] and left["start_ticks"] == right["start_ticks"]

def preparation_writer_observation():
    uid = os.geteuid()
    need(uid == os.getuid() and Path("/proc").is_dir(), "Expected same-user Linux process view")
    myself = process_stat(os.getpid())
    excluded = {myself["pid"]}
    ancestors = []
    cursor = myself["ppid"]
    while cursor > 0:
        need(cursor not in excluded and len(ancestors) < 256, "Invalid exporter ancestor chain")
        first = process_stat(cursor)
        last = process_stat(cursor)
        need(same_process(first, last) and first["ppid"] == last["ppid"],
             "Exporter ancestor identity changed")
        excluded.add(cursor)
        ancestors.append(last)
        cursor = last["ppid"]
    after = process_stat(os.getpid())
    need(same_process(myself, after) and myself["ppid"] == after["ppid"],
         "Exporter parent changed during ancestry verification")
    root = os.fsencode(str(ROOT))
    blockers, unreadable = [], []
    checked = 0
    for entry in sorted(Path("/proc").iterdir(), key=lambda p: p.name):
        if not entry.name.isdecimal():
            continue
        pid = int(entry.name)
        if pid in excluded:
            continue
        first = None
        try:
            if entry.stat().st_uid != uid:
                continue
            first = process_stat(pid)
            if first["state"] in ("Z", "X"):
                continue
            checked += 1
            cwd = os.fsencode(os.readlink(entry / "cwd"))
            with (entry / "cmdline").open("rb") as stream:
                raw_argv = stream.read(4 * 1024**2 + 1)
            need(len(raw_argv) <= 4 * 1024**2, "Process argument view exceeds bound")
            last = process_stat(pid)
            if not same_process(first, last):
                unreadable.append({"pid": pid, "before_start_ticks": first["start_ticks"],
                                   "after_start_ticks": last["start_ticks"],
                                   "reason": "PROCESS_IDENTITY_CHANGED"})
                continue
            if last["state"] in ("Z", "X"):
                continue
            under_root = cwd == root or cwd.startswith(root + b"/")
            root_argument = False
            for argument in raw_argv.split(b"\0"):
                candidates = [argument]
                if b"=" in argument:
                    candidates.append(argument.split(b"=", 1)[1])
                if any(value == root or value.startswith(root + b"/") for value in candidates):
                    root_argument = True
                    break
            if under_root or root_argument:
                blockers.append({**last, "cwd_under_root": under_root,
                                 "root_argument": root_argument,
                                 "argv_sha256": hashlib.sha256(raw_argv).hexdigest()})
        except (OSError, ValueError, RuntimeError) as error:
            try:
                current = process_stat(pid)
            except (FileNotFoundError, ProcessLookupError):
                continue
            except (OSError, ValueError, RuntimeError):
                try:
                    os.kill(pid, 0)
                except ProcessLookupError:
                    continue
                except PermissionError:
                    pass
                current = {"pid": pid, "start_ticks": None, "state": "UNKNOWN"}
            if current.get("state") not in ("Z", "X"):
                unreadable.append({**current, "reason": "LIVE_PROCESS_METADATA_UNAVAILABLE",
                                   "error_type": type(error).__name__})
    return {"uid": uid, "exporter": myself, "excluded_verified_ancestors": ancestors,
            "checked_owned_processes": checked, "live_root_processes": blockers,
            "unreadable_live_processes": unreadable,
            "scope": "All observable live same-user processes, across sessions; canonical ROOT cwd or absolute ROOT argv.",
            "processes_signalled_or_killed": 0}

def main():
    need(sys.flags.optimize == 0, "Assertions must remain enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    expected = Path(os.environ["RUNNER_TEMP"]) / "p196-source-preparation-output" / "checkpoint"
    output = args.output
    need(output == expected and output.is_absolute() and output.resolve(strict=False) == output
         and output.parent.resolve(strict=True) == output.parent
         and not output.exists() and not output.is_symlink(), "Fresh exact export output required")
    need(ROOT.is_dir() and ROOT.resolve(strict=True) == ROOT and not ROOT.is_symlink(),
         "Actual owned preparation workspace missing")
    need(not output.is_relative_to(ROOT) and not ROOT.is_relative_to(output),
         "Export overlaps source workspace")
    for name, expected_value in (("GITHUB_REPOSITORY", "taco-jpg/p196-algorithm"),
                                 ("GITHUB_JOB", "final_prepare"),
                                 ("GITHUB_REF", "refs/heads/maintenance/subject-migration-final-continuation-20261225")):
        need(os.environ.get(name) == expected_value, "Unexpected export execution context")
    signal.signal(signal.SIGALRM, changed)
    signal.signal(signal.SIGINT, changed)
    signal.signal(signal.SIGTERM, changed)
    signal.setitimer(signal.ITIMER_REAL, DEADLINE)
    started = time.monotonic()
    output.mkdir(mode=0o700)
    receipt = {"schema": "p196.source-preparation-workspace-export.v1",
               "status": "STARTED", "executed": True, "source_root": str(ROOT),
               "controller_commit": os.environ.get("GITHUB_SHA"),
               "run_id": os.environ.get("GITHUB_RUN_ID"),
               "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
               "native_verification": "not-run", "final_acceptance": False,
               "canonical_applications": 0, "main_updated": False,
               "original_historical_receipts_recreated": False}
    def save():
        pending = output / "receipt.pending"
        with pending.open("wb") as stream:
            stream.write(encode(receipt))
            stream.flush()
            os.fsync(stream.fileno())
        pending.chmod(0o600)
        os.replace(pending, output / "receipt.json")
    save()
    def writer_gate(label):
        observation = preparation_writer_observation()
        receipt.setdefault("process_guards", []).append({"stage": label, **observation})
        save()
        need(not observation["live_root_processes"] and not observation["unreadable_live_processes"],
             "Workspace checkpoint blocked by live or unobservable preparation processes")
    try:
        writer_gate("before_inventory")
        records = []
        total = 0
        for path in sorted(ROOT.rglob("*"), key=lambda p: p.relative_to(ROOT).as_posix()):
            relative = path.relative_to(ROOT).as_posix()
            pure = PurePosixPath(relative)
            need(pure.as_posix() == relative and all(x not in (".", "..") for x in pure.parts)
                 and not pure.is_absolute() and "\0" not in relative and "\\" not in relative,
                 "Noncanonical workspace member")
            meta = path.lstat()
            record = {"path": relative, "mode": stat.S_IMODE(meta.st_mode),
                      "mtime_ns": meta.st_mtime_ns}
            if stat.S_ISLNK(meta.st_mode):
                target = os.readlink(path)
                resolved = path.resolve(strict=False)
                need(resolved.is_relative_to(ROOT), "Workspace link escapes archive root")
                record.update(kind="symlink", target=target,
                              identity=identity(target.encode("utf-8")))
            elif stat.S_ISDIR(meta.st_mode):
                record["kind"] = "directory"
            elif stat.S_ISREG(meta.st_mode):
                need(meta.st_nlink == 1, "Workspace contains unaccounted hardlink")
                record.update(kind="file", identity=file_identity(path))
                total += record["identity"]["bytes"]
                need(total <= MAX_BYTES, "Workspace byte bound exceeded")
            else:
                raise RuntimeError("Workspace contains a special file")
            records.append(record)
            need(len(records) <= MAX_FILES, "Workspace member bound exceeded")
        manifest = {"schema": "p196.actual-source-preparation-workspace-files.v1",
                    "root": str(ROOT), "files": records,
                    "member_count": len(records), "regular_file_bytes": total,
                    "original_raw_index_identity_claimed": False,
                    "new_materializer_index": next((x for x in records if x["path"] == "final_union/.git/index"), None)}
        manifest_raw = encode(manifest)
        fresh(output / "workspace-members.json", manifest_raw)
        archive = output / "source-preparation-workspace.tar.gz"
        with archive.open("xb") as raw:
            with tarfile.open(fileobj=raw, mode="w:gz", compresslevel=1, format=tarfile.PAX_FORMAT) as packed:
                for record in records:
                    path = ROOT / record["path"]
                    meta = path.lstat()
                    need(stat.S_IMODE(meta.st_mode) == record["mode"]
                         and meta.st_mtime_ns == record["mtime_ns"], "Workspace metadata changed before archive")
                    if record["kind"] == "file":
                        need(meta.st_size == record["identity"]["bytes"], "Workspace file length changed")
                    info = packed.gettarinfo(str(path), arcname=record["path"])
                    info.uid = info.gid = 0
                    info.uname = info.gname = ""
                    if record["kind"] == "file":
                        need(info.isreg(), "Archive changed regular file type")
                        with path.open("rb") as stream:
                            packed.addfile(info, stream)
                    else:
                        need((record["kind"] == "directory" and info.isdir())
                             or (record["kind"] == "symlink" and info.issym()),
                             "Archive member type differs")
                        packed.addfile(info)
                raw.flush()
            raw.flush()
            os.fsync(raw.fileno())
        archive.chmod(0o600)
        need(0 < archive.stat().st_size <= MAX_ARCHIVE, "Archive size exceeds bound")
        archive_id = file_identity(archive)
        verified = []
        with tarfile.open(archive, mode="r:gz") as packed:
            for member in packed:
                need(len(verified) < len(records), "Archive contains extra members")
                expected_row = records[len(verified)]
                need(member.name == expected_row["path"] and member.mode == expected_row["mode"],
                     "Archive order, path, or mode differs")
                if expected_row["kind"] == "file":
                    need(member.isreg() and member.size == expected_row["identity"]["bytes"],
                         "Archive file shape differs")
                    h = hashlib.sha256()
                    g = hashlib.sha1(b"blob " + str(member.size).encode() + b"\0")
                    count = 0
                    stream = packed.extractfile(member)
                    need(stream is not None, "Archive file stream missing")
                    with stream:
                        while chunk := stream.read(1024 * 1024):
                            count += len(chunk)
                            need(count <= member.size, "Archive file exceeds bound")
                            h.update(chunk)
                            g.update(chunk)
                    observed = {"bytes": count, "sha256": h.hexdigest(), "git_blob": g.hexdigest()}
                    need(observed == expected_row["identity"], "Archive file body differs")
                    need(file_identity(ROOT / member.name) == observed, "Workspace changed after archiving")
                elif expected_row["kind"] == "symlink":
                    need(member.issym() and member.linkname == expected_row["target"],
                         "Archive link differs")
                    need(os.readlink(ROOT / member.name) == member.linkname, "Workspace link changed")
                else:
                    need(member.isdir() and (ROOT / member.name).is_dir(), "Archive directory differs")
                verified.append(member.name)
        need(len(verified) == len(records), "Archive omits workspace members")
        current_names = sorted(p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*"))
        need(current_names == [x["path"] for x in records], "Workspace membership changed during export")
        need(file_identity(archive) == archive_id, "Archive readback changed")
        writer_gate("before_sealing")
        receipt.update(status="SOURCE_WORKSPACE_RETAINED_NOT_ACCEPTED",
                       archive={"path": archive.name, **archive_id},
                       manifest={"path": "workspace-members.json", **identity(manifest_raw)},
                       member_count=len(records), regular_file_bytes=total,
                       all_archived_members_verified=True,
                       seconds=time.monotonic() - started)
    except BaseException as error:
        receipt.update(status="failed", error={"type": type(error).__name__, "message": str(error)[:2048]},
                       seconds=time.monotonic() - started)
        save()
        raise
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    save()
    print(json.dumps({"status": receipt["status"], "archive": receipt["archive"],
                      "members": len(records), "native_verification": "not-run",
                      "final_acceptance": False}, sort_keys=True))
    return 0

if __name__ == "__main__":
    raise SystemExit(main())

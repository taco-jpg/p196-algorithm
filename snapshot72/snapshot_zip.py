#!/usr/bin/env python3
"""Bounded outer ZIP validation and exact original-byte representations."""
from __future__ import annotations
import hashlib
import os
from pathlib import Path
import re
import stat
import struct
import zipfile
from inspect_snapshot_data import D

CHUNK = 1024 * 1024
PART = 8 * 1024 * 1024
MAX_ZIP = 768 * 1024 * 1024
MAX_OVERHEAD = 2 * 1024 * 1024
MAX_CENTRAL = 1024 * 1024
MAX_MEMBERS = 256
MAX_LAYOUT = 1024 * 1024


def need(v, label):
    if not v:
        raise ValueError(label)


def file_identity(path, cap=MAX_ZIP):
    return D.hash_file(path, cap)


def copy_range(source, offset, count, target, digest=None):
    need(type(offset) is int and offset >= 0 and type(count) is int and count >= 0,
         "FINITE_RANGE")
    source.seek(offset)
    done = 0
    while done < count:
        D.tick()
        block = source.read(min(CHUNK, count - done))
        need(block, "COMPLETE_RANGE_READ")
        target.write(block)
        if digest is not None:
            digest.update(block)
        done += len(block)
    return done


def central_directory(path, expected_count):
    size = Path(path).lstat().st_size
    need(22 <= size <= MAX_ZIP and 0 < expected_count <= MAX_MEMBERS, "ZIP_BOUNDS")
    with open(path, "rb") as src:
        start = max(0, size - 65557)
        src.seek(start)
        tail = src.read(size - start)
        candidates = []
        at = tail.find(b"PK\x05\x06")
        while at >= 0:
            if at + 22 <= len(tail):
                h = struct.unpack("<4s4H2IH", tail[at:at + 22])
                if at + 22 + h[-1] == len(tail):
                    candidates.append((start + at, h))
            at = tail.find(b"PK\x05\x06", at + 1)
        need(len(candidates) == 1, "SINGLE_COMPLETE_EOCD")
        eocd, h = candidates[0]
        _, disk, central_disk, disk_entries, entries, length, offset, comment = h
        need(disk == 0 and central_disk == 0, "SINGLE_DISK_ZIP")
        boundary = eocd
        if entries == 65535 or disk_entries == 65535 or length == 0xffffffff or offset == 0xffffffff:
            need(eocd >= 20, "ZIP64_LOCATOR_PRESENT")
            src.seek(eocd - 20)
            loc = src.read(20)
            sig, ldisk, zoff, disks = struct.unpack("<4sIQI", loc)
            need(sig == b"PK\x06\x07" and ldisk == 0 and disks == 1 and zoff + 56 <= eocd - 20,
                 "SINGLE_DISK_ZIP64_LOCATOR")
            src.seek(zoff)
            zraw = src.read(56)
            z = struct.unpack("<4sQ2H2I4Q", zraw)
            need(z[0] == b"PK\x06\x06" and 44 <= z[1] <= MAX_CENTRAL
                 and zoff + 12 + z[1] == eocd - 20 and z[4] == 0 and z[5] == 0,
                 "COMPLETE_ZIP64_EOCD")
            disk_entries, entries, length, offset = z[6:]
            boundary = zoff
        need(entries == disk_entries == expected_count and 0 < length <= MAX_CENTRAL
             and 0 <= offset < boundary and offset + length == boundary,
             "COMPLETE_BOUNDED_CENTRAL_DIRECTORY")
        return {"offset": offset, "bytes": length, "entries": entries,
                "eocd": eocd, "comment_bytes": comment, "zip_bytes": size}


def extract_exact(path, destination, capture, archive_pin):
    path, destination = Path(path), Path(destination)
    actual = file_identity(path)
    need(actual["bytes"] == archive_pin["bytes"] and actual["sha256"] == archive_pin["sha256"]
         and ("git_blob" not in archive_pin or actual["git_blob"] == archive_pin["git_blob"]),
         "WHOLE_ORIGINAL_ZIP_IDENTITY")
    names = {p["name"]: {k: p[k] for k in ("bytes", "sha256", "git_blob")} for p in capture["parts"]}
    need(len(names) == len(capture["parts"]) and len(names) < MAX_MEMBERS, "UNIQUE_CAPTURE_PARTS")
    names["build-progress.index.json"] = capture["snapshot_index"]
    cd = central_directory(path, len(names))
    need(not destination.exists(), "FRESH_ARCHIVE_DIRECTORY")
    destination.mkdir(mode=0o700)
    D.parents_regular(destination / "member")
    rows = []
    with zipfile.ZipFile(path) as zf, open(path, "rb") as src:
        entries = zf.infolist()
        need(len(entries) == len(names) and len({x.filename for x in entries}) == len(names)
             and {x.filename for x in entries} == set(names), "EXACT_OUTER_MEMBER_DOMAIN")
        need(zf.start_dir == cd["offset"], "CENTRAL_OFFSET_JOIN")
        for info in sorted(entries, key=lambda x: x.header_offset):
            D.tick()
            mode = (info.external_attr >> 16) & 0xffff
            need(not info.is_dir() and info.filename == info.orig_filename
                 and re.fullmatch(r"build-progress\.(index\.json|part-[0-9]{4}\.bin)", info.filename)
                 and info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED)
                 and info.flag_bits & ~(8 | 0x800 | 6) == 0
                 and not info.flag_bits & 1
                 and stat.S_IFMT(mode) in (0, stat.S_IFREG)
                 and info.volume == 0 and info.file_size == names[info.filename]["bytes"]
                 and 0 <= info.compress_size <= MAX_ZIP
                 and 0 <= info.header_offset < cd["offset"], "REGULAR_BOUNDED_ZIP_MEMBER")
            src.seek(info.header_offset)
            header = src.read(30)
            need(len(header) == 30, "COMPLETE_LOCAL_HEADER")
            h = struct.unpack("<4s5H3I2H", header)
            need(h[0] == b"PK\x03\x04" and h[2] == info.flag_bits and h[3] == info.compress_type,
                 "LOCAL_CENTRAL_METHOD_FLAGS")
            name_raw, extra = src.read(h[-2]), src.read(h[-1])
            encoding = "utf-8" if info.flag_bits & 0x800 else "cp437"
            need(name_raw.decode(encoding) == info.filename and len(extra) == h[-1],
                 "LOCAL_CENTRAL_NAME")
            if not info.flag_bits & 8:
                need(h[6] == info.CRC
                     and h[7] in (info.compress_size, 0xffffffff)
                     and h[8] in (info.file_size, 0xffffffff), "LOCAL_CENTRAL_SIZE_CRC")
            begin = info.header_offset + 30 + h[-2] + h[-1]
            end = begin + info.compress_size
            need(begin <= end <= cd["offset"]
                 and (not rows or rows[-1]["payload_end"] <= info.header_offset),
                 "NONOVERLAPPING_MEMBER_EXTENTS")
            if info.compress_type == zipfile.ZIP_STORED:
                need(info.compress_size == info.file_size, "STORED_SIZE_EQUAL")
            target = destination / info.filename
            fd = os.open(target, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
            n, sha, git = 0, hashlib.sha256(), hashlib.sha1(b"blob " + str(info.file_size).encode() + b"\0")
            try:
                with zf.open(info) as member, os.fdopen(fd, "wb", closefd=False) as out:
                    while True:
                        D.tick()
                        block = member.read(min(CHUNK, info.file_size + 1 - n))
                        if not block:
                            break
                        n += len(block)
                        need(n <= info.file_size, "OUTER_MEMBER_LENGTH_BOUND")
                        sha.update(block)
                        git.update(block)
                        out.write(block)
                    out.flush()
                    os.fsync(out.fileno())
            finally:
                os.close(fd)
            measured = {"bytes": n, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}
            need(measured == names[info.filename] and file_identity(target, PART) == measured,
                 "EXACT_OUTER_MEMBER_CRC_AND_IDENTITY")
            rows.append({"path": info.filename, "identity": measured, "method": info.compress_type,
                         "crc32": info.CRC, "flags": info.flag_bits, "header_offset": info.header_offset,
                         "payload_start": begin, "payload_end": end})
    need(file_identity(path) == actual, "ORIGINAL_ZIP_UNCHANGED_AFTER_EXTRACTION")
    return {"archive": actual, "central_directory": cd, "members": rows,
            "all_CRC_verified": True, "all_member_identities_verified": True}


def represent_zip(path, archive_directory, representation_directory, outer):
    path, archive_directory, root = Path(path), Path(archive_directory), Path(representation_directory)
    need(not root.exists(), "FRESH_REPRESENTATION_DIRECTORY")
    root.mkdir(mode=0o700)
    files, segments = {}, []
    size = outer["archive"]["bytes"]
    stored = all(x["method"] == zipfile.ZIP_STORED for x in outer["members"])
    if stored:
        overhead = size - sum(x["identity"]["bytes"] for x in outer["members"])
        need(0 <= overhead <= MAX_OVERHEAD, "BOUNDED_STORED_ZIP_OVERHEAD")
        overhead_path = root / "zip-overhead.bin"
        cursor, carried = 0, 0
        with open(path, "rb") as src, open(overhead_path, "xb") as dst:
            for row in outer["members"]:
                count = row["payload_start"] - cursor
                need(count >= 0, "ORDERED_STORED_PAYLOADS")
                if count:
                    copy_range(src, cursor, count, dst)
                    segments.append({"offset": cursor, "bytes": count, "path": "archive/zip-overhead.bin",
                                     "source_offset": carried})
                    carried += count
                name = "snapshot/" + row["path"]
                files[name] = archive_directory / row["path"]
                segments.append({"offset": row["payload_start"], "bytes": row["identity"]["bytes"],
                                 "path": name, "source_offset": 0})
                cursor = row["payload_end"]
            if cursor < size:
                copy_range(src, cursor, size - cursor, dst)
                segments.append({"offset": cursor, "bytes": size - cursor, "path": "archive/zip-overhead.bin",
                                 "source_offset": carried})
                carried += size - cursor
            dst.flush()
            os.fsync(dst.fileno())
        need(carried == overhead, "ALL_NONPAYLOAD_BYTES_PRESERVED")
        files["archive/zip-overhead.bin"] = overhead_path
        kind = "exact-stored-members-and-layout"
    else:
        cursor = 0
        with open(path, "rb") as src:
            while cursor < size:
                name = "archive/original.part-%04d.bin" % (cursor // PART)
                target = root / name.split("/")[-1]
                count = min(PART, size - cursor)
                with open(target, "xb") as dst:
                    copy_range(src, cursor, count, dst)
                    dst.flush()
                    os.fsync(dst.fileno())
                files[name] = target
                segments.append({"offset": cursor, "bytes": count, "path": name, "source_offset": 0})
                cursor += count
        # Index is useful without expanding the raw ZIP. The raw parts preserve all payloads exactly.
        files["snapshot/build-progress.index.json"] = archive_directory / "build-progress.index.json"
        kind = "exact-original-zip-parts"
    identities = {name: file_identity(value, PART) for name, value in sorted(files.items())}
    layout = {"schema": "p196.strong-snapshot-original-zip-layout.v1", "representation": kind,
              "original": outer["archive"], "segments": segments, "files": identities,
              "outer_member_inventory": outer["members"], "all_outer_CRC_verified": True,
              "native_acceptance": False, "Root_snapshot_DATA": None}
    need(len(D.canonical(layout)) <= MAX_LAYOUT, "FINITE_LAYOUT")
    replay_layout(layout, files)
    D.write_new(root / "zip-layout.json", D.canonical(layout))
    files["archive/zip-layout.json"] = root / "zip-layout.json"
    return layout, files


def replay_layout(layout, files):
    need(layout.get("schema") == "p196.strong-snapshot-original-zip-layout.v1"
         and layout.get("representation") in ("exact-stored-members-and-layout", "exact-original-zip-parts")
         and layout.get("native_acceptance") is False and layout.get("Root_snapshot_DATA") is None,
         "LAYOUT_SCOPE")
    need(set(files) == set(layout["files"]), "COMPLETE_LAYOUT_SOURCE_DOMAIN")
    for name, path in files.items():
        need(file_identity(path, PART) == layout["files"][name], "LAYOUT_SOURCE_WHOLE_IDENTITY")
    original = D.pin(layout["original"], MAX_ZIP)
    cursor, sha = 0, hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(original["bytes"]).encode() + b"\0")
    used = set()
    for row in layout["segments"]:
        need(set(row) == {"offset", "bytes", "path", "source_offset"}
             and type(row["offset"]) is int and row["offset"] == cursor
             and type(row["bytes"]) is int and row["bytes"] > 0
             and type(row["source_offset"]) is int and row["source_offset"] >= 0
             and row["path"] in files
             and row["source_offset"] + row["bytes"] <= layout["files"][row["path"]]["bytes"],
             "COMPLETE_CONTIGUOUS_ZIP_LAYOUT")
        with open(files[row["path"]], "rb") as src:
            src.seek(row["source_offset"])
            n = 0
            while n < row["bytes"]:
                D.tick()
                block = src.read(min(CHUNK, row["bytes"] - n))
                need(block, "COMPLETE_LAYOUT_READ")
                n += len(block)
                sha.update(block)
                git.update(block)
        cursor += row["bytes"]
        used.add(row["path"])
    need(cursor == original["bytes"] and sha.hexdigest() == original["sha256"]
         and git.hexdigest() == original["git_blob"], "EXACT_WHOLE_ORIGINAL_ZIP_INVERSE")
    expected_used = set(files)
    if layout["representation"] == "exact-original-zip-parts":
        expected_used.discard("snapshot/build-progress.index.json")
    if "archive/zip-overhead.bin" in expected_used and layout["files"]["archive/zip-overhead.bin"]["bytes"] == 0:
        expected_used.remove("archive/zip-overhead.bin")
    need(used == expected_used, "NO_UNREFERENCED_ZIP_PAYLOAD")
    return original

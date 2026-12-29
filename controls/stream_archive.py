#!/usr/bin/env python3
"""Bounded file-backed ZIP custody. No network, process, extraction or execution."""
import base64
import hashlib
import os
from pathlib import Path
import re
import stat
import struct
import zipfile
import zlib

CHUNK = 64 * 1024
MIB = 1024 * 1024
GIB = 1024 * MIB
MAX_REGULAR = 1024
MAX_EXPANDED = 3 * GIB
MAX_MEMBER = GIB
MAX_DEPTH = 24
MAX_NAME = 4096
MAX_ENTRIES = MAX_REGULAR * (MAX_DEPTH + 1)
MAX_CENTRAL = 16 * MIB
MAX_LOCAL_METADATA = 16 * MIB
MAX_END_RECORD = 4096
MAX_ARCHIVE = 545747612

class Rejected(Exception):
    pass

def need(ok, code):
    if not ok:
        raise Rejected(code)

def stable(st):
    return (st.st_dev, st.st_ino, st.st_mode, st.st_uid, st.st_gid, st.st_nlink,
            st.st_size, st.st_mtime_ns, st.st_ctime_ns)

def no_symlink(path):
    path = Path(path).absolute()
    need(".." not in path.parts, "FILE_PARENT_SEGMENT")
    for component in [*reversed(path.parents), path]:
        observed = component.lstat()
        need(not stat.S_ISLNK(observed.st_mode), "FILE_SYMLINK_COMPONENT")
        if component != path:
            need(stat.S_ISDIR(observed.st_mode), "FILE_PARENT_TYPE")
    return path

class FrozenFile:
    def __init__(self, path, maximum):
        self.path = no_symlink(path)
        self.before = self.path.lstat()
        need(stat.S_ISREG(self.before.st_mode) and self.before.st_nlink == 1
             and self.before.st_uid == os.getuid()
             and 0 <= self.before.st_size <= maximum, "FILE_TYPE_OWNER_LINK_OR_SIZE")
        fd = os.open(self.path, os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC)
        try:
            need(stable(os.fstat(fd)) == stable(self.before), "FILE_OPEN_CHANGED")
            self.stream = os.fdopen(fd, "rb")
        except BaseException:
            os.close(fd)
            raise

    def check(self):
        need(stable(os.fstat(self.stream.fileno())) == stable(self.before)
             == stable(self.path.lstat()), "FILE_CHANGED")

    def __enter__(self):
        return self

    def __exit__(self, kind, value, traceback):
        try:
            if kind is None:
                self.check()
        finally:
            self.stream.close()

def digest_stream(stream, length, tick, receiver=None):
    count, crc = 0, 0
    sha, git = hashlib.sha256(), hashlib.sha1(b"blob " + str(length).encode() + b"\0")
    while True:
        tick()
        data = stream.read(min(CHUNK, length - count + 1))
        need(isinstance(data, bytes), "STREAM_BYTES")
        if not data:
            break
        need(count + len(data) <= length, "STREAM_SIZE_OVERFLOW")
        sha.update(data)
        git.update(data)
        crc = zlib.crc32(data, crc)
        if receiver is not None:
            receiver(data)
        count += len(data)
    need(count == length, "STREAM_SIZE_SHORT")
    return {"bytes": count, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}, crc & 0xffffffff

def hash_file(path, maximum, tick):
    with FrozenFile(path, maximum) as opened:
        result, _ = digest_stream(opened.stream, opened.before.st_size, tick)
        opened.check()
        return result

def copy_exact(source, destination, expected, tick):
    destination = Path(destination).absolute()
    parent = no_symlink(destination.parent)
    need(parent.stat().st_uid == os.getuid(), "COPY_PARENT_OWNER")
    fd = os.open(destination, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    try:
        with os.fdopen(fd, "wb", closefd=False) as sink, FrozenFile(source, expected["bytes"]) as opened:
            need(opened.before.st_size == expected["bytes"], "COPY_SOURCE_LENGTH")
            observed, _ = digest_stream(opened.stream, expected["bytes"], tick, sink.write)
            need(observed == expected, "COPY_SOURCE_IDENTITY")
            sink.flush()
            os.fsync(fd)
            opened.check()
    finally:
        os.close(fd)
    need(hash_file(destination, expected["bytes"], tick) == expected, "COPY_WHOLE_READBACK")
    return expected

def at(stream, offset, length, extent, tick):
    need(type(offset) is int and type(length) is int and 0 <= offset <= extent
         and 0 <= length <= extent - offset, "ZIP_STRUCTURAL_EXTENT")
    tick()
    stream.seek(offset)
    data = stream.read(length)
    need(len(data) == length, "ZIP_STRUCTURAL_TRUNCATION")
    return data

def extras(raw):
    result, offset = {}, 0
    while offset < len(raw):
        need(len(raw) - offset >= 4, "ZIP_EXTRA_HEADER")
        kind, length = struct.unpack_from("<HH", raw, offset)
        offset += 4
        need(kind not in result and length <= len(raw) - offset, "ZIP_EXTRA_EXTENT_OR_DUPLICATE")
        result[kind] = raw[offset:offset + length]
        offset += length
    return result

def local_zip64(extra, uncompressed, compressed):
    fields = extras(extra)
    raw, offset = fields.get(1, b""), 0
    values = []
    for value in (uncompressed, compressed):
        if value == 0xffffffff:
            need(len(raw) - offset >= 8, "ZIP64_LOCAL_SIZE")
            value = struct.unpack_from("<Q", raw, offset)[0]
            offset += 8
        values.append(value)
    return tuple(values)

def envelope(stream, extent, tick):
    need(22 <= extent <= MAX_ARCHIVE, "ZIP_ARCHIVE_SIZE")
    start = max(0, extent - 65557)
    tail = at(stream, start, extent - start, extent, tick)
    pos = tail.rfind(b"PK\x05\x06")
    end = None
    while pos >= 0:
        if pos + 22 <= len(tail):
            fields = struct.unpack_from("<4s4H2IH", tail, pos)
            if pos + 22 + fields[-1] == len(tail):
                end = start + pos
                break
        pos = tail.rfind(b"PK\x05\x06", 0, pos)
    need(end is not None, "ZIP_EXACT_END_RECORD")
    _, disk, cd_disk, count_disk, count, size, offset, comment_size = fields
    need(disk == cd_disk == 0, "ZIP_MULTIDISK")
    boundary, zip64 = end, None
    locator = at(stream, end - 20, 20, extent, tick) if end >= 20 else b""
    if locator[:4] == b"PK\x06\x07":
        _, locator_disk, location, disks = struct.unpack("<4sIQI", locator)
        need(locator_disk == 0 and disks == 1, "ZIP64_MULTIDISK")
        fixed = at(stream, location, 56, extent, tick)
        z = struct.unpack("<4sQ2H2I4Q", fixed)
        need(z[0] == b"PK\x06\x06" and 44 <= z[1] <= MAX_END_RECORD
             and location + 12 + z[1] == end - 20 and z[4] == z[5] == 0
             and z[6] == z[7], "ZIP64_END_EXTENT")
        for old, sentinel, current in ((count_disk, 0xffff, z[6]), (count, 0xffff, z[7]),
                                       (size, 0xffffffff, z[8]), (offset, 0xffffffff, z[9])):
            need(old == sentinel or old == current, "ZIP64_END_JOIN")
        count, size, offset, boundary = z[7], z[8], z[9], location
        zip64 = {"record_offset": location, "record_bytes": 12 + z[1]}
    else:
        need(count_disk == count and count != 0xffff and size != 0xffffffff
             and offset != 0xffffffff, "ZIP_END_REQUIRES_ZIP64")
    need(0 < count <= MAX_ENTRIES and 0 < size <= MAX_CENTRAL
         and offset + size == boundary, "ZIP_CENTRAL_BOUND")
    cursor, observed = offset, 0
    while cursor < boundary:
        h = struct.unpack("<4s6H3I5H2I", at(stream, cursor, 46, extent, tick))
        need(h[0] == b"PK\x01\x02" and 0 < h[10] <= MAX_NAME, "ZIP_CENTRAL_HEADER")
        length = 46 + h[10] + h[11] + h[12]
        need(cursor + length <= boundary, "ZIP_CENTRAL_RECORD_EXTENT")
        observed += 1
        need(observed <= count, "ZIP_CENTRAL_COUNT_OVERFLOW")
        cursor += length
    need(cursor == boundary and observed == count, "ZIP_COMPLETE_CENTRAL_COUNT")
    return {"central_offset": offset, "central_bytes": size, "entries": count,
            "end_offset": end, "zip64": zip64,
            "comment_base64": base64.b64encode(tail[pos + 22:]).decode("ascii")}

def member_metadata(info):
    name = info.orig_filename
    need(name == info.filename and "\0" not in name and "\\" not in name
         and not name.startswith("/") and not re.match("^[A-Za-z]:", name)
         and not any(ord(c) < 32 or ord(c) == 127 for c in name), "ZIP_MEMBER_NAME")
    canonical = name[:-1] if info.is_dir() else name
    pieces = canonical.split("/")
    need(canonical and all(x not in ("", ".", "..") for x in pieces)
         and len(pieces) <= MAX_DEPTH and len(name.encode("utf-8")) <= MAX_NAME,
         "ZIP_MEMBER_PATH")
    mode = (info.external_attr >> 16) & 0xffff
    kind = stat.S_IFMT(mode)
    need(kind in (0, stat.S_IFREG, stat.S_IFDIR)
         and (not kind or info.is_dir() == (kind == stat.S_IFDIR)), "ZIP_MEMBER_TYPE")
    need(not info.flag_bits & ~0x080e and info.compress_type in (0, 8)
         and info.volume == 0, "ZIP_FLAGS_METHOD_OR_DISK")
    need(0 <= info.file_size <= MAX_MEMBER and 0 <= info.compress_size <= MAX_ARCHIVE,
         "ZIP_MEMBER_SIZE")
    need(not info.is_dir() or (info.file_size == 0 and info.CRC == 0), "ZIP_DIRECTORY_CONTENT")
    need(info.compress_type != 0 or info.compress_size == info.file_size, "ZIP_STORED_SIZE")
    extras(info.extra)
    return {"path": name, "canonical_path": canonical, "directory": info.is_dir(),
            "declared_bytes": info.file_size, "compressed_bytes": info.compress_size,
            "crc32": "%08x" % info.CRC, "flags": info.flag_bits,
            "compression": info.compress_type, "header_offset": info.header_offset,
            "create_system": info.create_system, "create_version": info.create_version,
            "extract_version": info.extract_version, "volume": info.volume,
            "external_attr": info.external_attr, "internal_attr": info.internal_attr,
            "zip_mode": format(mode, "06o"), "date_time": list(info.date_time),
            "central_extra_base64": base64.b64encode(info.extra).decode("ascii"),
            "central_comment_base64": base64.b64encode(info.comment).decode("ascii")}

def local_record(stream, info, next_offset, extent, tick):
    h = struct.unpack("<4s5H3I2H", at(stream, info.header_offset, 30, extent, tick))
    need(h[0] == b"PK\x03\x04" and h[2] == info.flag_bits
         and h[3] == info.compress_type and 0 < h[9] <= MAX_NAME, "ZIP_LOCAL_HEADER")
    raw = at(stream, info.header_offset + 30, h[9] + h[10], extent, tick)
    name_raw, extra = raw[:h[9]], raw[h[9]:]
    name = name_raw.decode("utf-8" if h[2] & 0x800 else "cp437", errors="strict")
    need(name == info.orig_filename, "ZIP_LOCAL_NAME_JOIN")
    uncompressed, compressed = local_zip64(extra, h[8], h[7])
    descriptor = bool(info.flag_bits & 8)
    need(h[6] in (0, info.CRC) if descriptor else h[6] == info.CRC, "ZIP_LOCAL_CRC_JOIN")
    need((uncompressed in (0, info.file_size) and compressed in (0, info.compress_size))
         if descriptor else (uncompressed == info.file_size and compressed == info.compress_size),
         "ZIP_LOCAL_SIZE_JOIN")
    data_offset = info.header_offset + 30 + len(raw)
    data_end = data_offset + info.compress_size
    need(data_end <= next_offset, "ZIP_LOCAL_OVERLAP")
    gap = next_offset - data_end
    descriptor_raw = at(stream, data_end, gap, extent, tick) if 0 <= gap <= 24 else b""
    if descriptor:
        need(gap in (12, 16, 20, 24), "ZIP_DESCRIPTOR_SIZE")
        values = descriptor_raw
        if gap in (16, 24):
            need(values[:4] == b"PK\x07\x08", "ZIP_DESCRIPTOR_SIGNATURE")
            values = values[4:]
        crc, csize, usize = struct.unpack("<III" if len(values) == 12 else "<IQQ", values)
        need((crc, csize, usize) == (info.CRC, info.compress_size, info.file_size),
             "ZIP_DESCRIPTOR_IDENTITY")
    else:
        need(gap == 0, "ZIP_UNEXPLAINED_GAP")
    return {"offset": info.header_offset, "data_offset": data_offset, "data_end": data_end,
            "record_end": next_offset, "version": h[1], "time": h[4], "date": h[5],
            "name_base64": base64.b64encode(name_raw).decode("ascii"),
            "extra_base64": base64.b64encode(extra).decode("ascii"),
            "descriptor_base64": base64.b64encode(descriptor_raw).decode("ascii"),
            "metadata_bytes": 30 + len(raw) + gap}

def member_data(stream, info, row, tick, receiver):
    stream.seek(row["local"]["data_offset"])
    left, count, crc = info.compress_size, 0, 0
    sha, git = hashlib.sha256(), hashlib.sha1(b"blob " + str(info.file_size).encode() + b"\0")
    def emit(data):
        nonlocal count, crc
        need(len(data) <= CHUNK and count + len(data) <= info.file_size, "ZIP_ACTUAL_SIZE_OVERFLOW")
        sha.update(data)
        git.update(data)
        crc = zlib.crc32(data, crc)
        count += len(data)
        if receiver is not None:
            receiver(data)
    if info.compress_type == 0:
        while left:
            tick()
            data = stream.read(min(CHUNK, left))
            need(data, "ZIP_COMPRESSED_TRUNCATION")
            left -= len(data)
            emit(data)
    else:
        decoder, pending = zlib.decompressobj(-15), b""
        while True:
            tick()
            if not pending and left:
                pending = stream.read(min(CHUNK, left))
                need(pending, "ZIP_COMPRESSED_TRUNCATION")
                left -= len(pending)
            data = decoder.decompress(pending, min(CHUNK, info.file_size - count + 1))
            pending = decoder.unconsumed_tail
            emit(data)
            if decoder.eof:
                need(not decoder.unused_data and not pending and left == 0,
                     "ZIP_DEFLATE_TRAILING_BYTES")
                break
            need(pending or left or data, "ZIP_DEFLATE_TRUNCATION")
    need(left == 0 and stream.tell() == row["local"]["data_end"]
         and count == info.file_size and crc & 0xffffffff == info.CRC, "ZIP_ACTUAL_SIZE_OR_CRC")
    return {"bytes": count, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}

def scan_archive(path, expected, tick, begin_member=None, end_member=None):
    need(hash_file(path, MAX_ARCHIVE, tick) == expected, "ZIP_WHOLE_BEFORE")
    rows, total, local_total = [], 0, 0
    with FrozenFile(path, MAX_ARCHIVE) as opened:
        stream, extent = opened.stream, opened.before.st_size
        control = envelope(stream, extent, tick)
        with zipfile.ZipFile(stream, "r", allowZip64=True) as archive:
            infos = archive.infolist()
            need(len(infos) == control["entries"], "ZIP_PARSER_ENTRY_JOIN")
            names, regular = set(), set()
            for info in infos:
                row = member_metadata(info)
                name = row["canonical_path"]
                need(name not in names, "ZIP_DUPLICATE_PATH")
                names.add(name)
                if not row["directory"]:
                    regular.add(name)
                total += row["declared_bytes"]
                need(len(regular) <= MAX_REGULAR and total <= MAX_EXPANDED, "ZIP_PRODUCER_BOUND")
                rows.append(row)
            need(regular, "ZIP_NO_REGULAR_MEMBERS")
            for name in names:
                pieces = name.split("/")
                need(not any("/".join(pieces[:i]) in regular for i in range(1, len(pieces))),
                     "ZIP_FILE_PARENT_COLLISION")
            ordered = sorted(range(len(infos)), key=lambda i: infos[i].header_offset)
            need(infos[ordered[0]].header_offset == 0, "ZIP_LEADING_BYTES")
            for position, index in enumerate(ordered):
                stop = infos[ordered[position + 1]].header_offset if position + 1 < len(ordered) else control["central_offset"]
                info = infos[index]
                need(info.header_offset < stop <= control["central_offset"], "ZIP_LOCAL_ORDER")
                local = local_record(stream, info, stop, extent, tick)
                local_total += local["metadata_bytes"]
                need(local_total <= MAX_LOCAL_METADATA, "ZIP_LOCAL_METADATA_BOUND")
                rows[index]["local"] = local
            for index, (info, row) in enumerate(zip(infos, rows)):
                tick()
                receiver = begin_member(index, row) if begin_member is not None else None
                observed = member_data(stream, info, row, tick, receiver)
                row["identity"] = observed
                row["member_read_status"] = "COMPLETE_STREAM_SIZE_CRC_SHA256_GIT_BLOB"
                if end_member is not None:
                    end_member(index, row)
            opened.check()
    need(hash_file(path, MAX_ARCHIVE, tick) == expected, "ZIP_WHOLE_AFTER")
    return {"schema": "p196.isolated14.streaming-member-custody.v1",
            "status": "COMPLETE_ORIGINAL_AND_ALL_MEMBER_IDENTITIES_DATA_ONLY",
            "raw_zip": expected, "envelope": control, "members": rows,
            "regular_members": len(regular), "entries": len(rows),
            "actual_expanded_bytes": total, "local_metadata_bytes": local_total,
            "whole_archive_unchanged": True, "untrusted_path_extraction": False,
            "member_execution": False, "native_acceptance_claimed": False}

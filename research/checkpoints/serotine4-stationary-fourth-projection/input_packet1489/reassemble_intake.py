#!/usr/bin/env python3
"""Copy-only intake of the exact executor5/1489 packet; never runs native tools."""
import argparse
import gzip
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import stat
import sys
import tarfile

ARCHIVE = "p196-executor5-1489-inputs.tar.gz"
ARCHIVE_BYTES = 20921650
ARCHIVE_SHA = "9c507f42510b6d8a0890ce2553401a3ffb5662103e6382a39947000210d6ade9"
PINS = {
    "PARTS.json": "964047fa7388de12faa770425c3a6dbdf6c8a9b7dd0f41ed9b42eac0e684b020",
    "ARCHIVE_INDEX.json": "1e4c868e3507fb8e66b4800e761fd6274718acba9b504948d6ccd5a798e66b30",
    "INPUT_PACKET.json": "c8c2fc1fca6b87113d052a58485083339bb3ee677d59bb9da4fa81a6bc4e6d28",
    "intake_with_paths.json": "1d91503f64e17e0995e380245a6bf77b67a89a543f15d952eba2d180a4e1aa1e",
}
TARGETS = {
    "StationaryFourthScalar": (3129, "46af94a1da280ebb4961300c957083cac9fb9bd4ad171074151ca2e5719779f5"),
    "StationaryFourthProjection": (3557, "abcba689eb9a8b1c18409e3addf58793c0b57392b4b372ffb1d1d4f8d4bf632b"),
    "StationaryFourthStream": (4605, "cd8c2636f8a8785ecf19bd21e27bc2524c0318b4e0f6455c05ff97bd80356d8b"),
    "OddCutMemory": (1134, "1c6539da99d03657e4beaef30dc2b26107269b005c15db7fa33d97fbf0155d8d"),
    "StationaryFourthFibre": (4317, "b21b3e38e6c5812f3e32812449940268a05ed55fdafd29cd245d2ea6328c7086"),
    "StationaryFourthFinite": (13486, "1d79731b51a6db91dd3c780d20a765e12edf87ea7a57bd4984a3ca2c54e20f01"),
}
PREFIX = "P196.UniformSixRelaxationProbe."
CAPTURE = {"INPUT_PACKET.json", "intake_with_paths.json", "ENDPOINTS.json"}


def need(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def no_duplicates(items):
    result = {}
    for key, value in items:
        need(key not in result, "duplicate JSON key: " + key)
        result[key] = value
    return result


def decode(data):
    def bad_constant(value):
        raise ValueError("non-finite JSON constant: " + value)
    result = json.loads(data, object_pairs_hook=no_duplicates, parse_constant=bad_constant)
    need(isinstance(result, dict), "JSON document must be an object")
    return result


def regular_bytes(path, limit):
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    with os.fdopen(fd, "rb") as stream:
        info = os.fstat(stream.fileno())
        need(stat.S_ISREG(info.st_mode) and info.st_size <= limit, "invalid regular file: " + str(path))
        data = stream.read(limit + 1)
        need(len(data) == info.st_size <= limit, "file size changed: " + str(path))
        return data


def safe_name(name):
    need(isinstance(name, str) and name and "\\" not in name and "\x00" not in name, "invalid member name")
    parts = name.split("/")
    need(all(part not in ("", ".", "..") for part in parts), "non-relative member: " + name)
    need(not PurePosixPath(name).is_absolute() and PurePosixPath(name).as_posix() == name, "unsafe member: " + name)
    return parts


def assemble(root):
    manifests = {}
    for name in ("PARTS.json", "ARCHIVE_INDEX.json"):
        data = regular_bytes(root / name, 2 * 1024 * 1024)
        need(sha(data) == PINS[name], "manifest pin mismatch: " + name)
        manifests[name] = decode(data)
    parts, index = manifests["PARTS.json"], manifests["ARCHIVE_INDEX.json"]
    for manifest in (parts, index):
        need((manifest["archive"], manifest["archive_bytes"], manifest["archive_sha256"]) ==
             (ARCHIVE, ARCHIVE_BYTES, ARCHIVE_SHA), "archive binding mismatch")
    need(index["schema"] == "p196.deterministic-input-archive-index.v1", "wrong index schema")
    members = index["members"]
    need(isinstance(members, dict) and len(members) == 295, "expected exactly 295 indexed members")
    for name, binding in members.items():
        components = safe_name(name)
        need(not any("/".join(components[:i]) in members for i in range(1, len(components))), "file/parent collision")
        need(type(binding["bytes"]) is int and binding["bytes"] >= 0, "invalid indexed size")
    entries = parts["parts"]
    need(isinstance(entries, list) and len(entries) == 40 and parts["part_size"] == 524288, "wrong part layout")
    partdir = root / "parts"
    need(stat.S_ISDIR(partdir.lstat().st_mode), "parts must be a real directory")
    names = {f"part-{i:03d}.bin" for i in range(40)}
    need({p.name for p in partdir.iterdir()} == names, "missing or extra parts-directory entry")
    result = io.BytesIO()
    whole = hashlib.sha256()
    offset = 0
    for i, entry in enumerate(entries):
        name = f"parts/part-{i:03d}.bin"
        size = min(524288, ARCHIVE_BYTES - offset)
        need((entry["name"], entry["offset"], entry["bytes"]) == (name, offset, size), "part name/offset/size mismatch")
        data = regular_bytes(root / name, size)
        need(len(data) == size and sha(data) == entry["sha256"], "part bytes mismatch: " + name)
        blob = hashlib.sha1(b"blob " + str(size).encode("ascii") + b"\x00" + data).hexdigest()
        need(blob == entry["git_blob_sha1"], "part Git blob mismatch: " + name)
        result.write(data)
        whole.update(data)
        offset += size
    need(offset == ARCHIVE_BYTES and whole.hexdigest() == ARCHIVE_SHA, "whole archive mismatch")
    return result, members


def open_member(rootfd, name):
    components = safe_name(name)
    current = os.dup(rootfd)
    try:
        for component in components[:-1]:
            try:
                os.mkdir(component, 0o700, dir_fd=current)
            except FileExistsError:
                pass
            following = os.open(component, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=current)
            os.close(current)
            current = following
        fd = os.open(components[-1], os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o400, dir_fd=current)
        return os.fdopen(fd, "wb")
    finally:
        os.close(current)


def scan(archive, members, rootfd=None):
    """Parse raw tar headers: do not let tarfile hide PAX/GNU/link members."""
    archive.seek(0)
    capture = {}
    position = 0
    with gzip.GzipFile(fileobj=archive, mode="rb") as stream:
        for name, binding in sorted(members.items()):
            header = stream.read(512)
            need(len(header) == 512 and header != bytes(512), "missing indexed header: " + name)
            member = tarfile.TarInfo.frombuf(header, "utf-8", "strict")
            need(member.type == tarfile.REGTYPE and not member.linkname, "non-regular tar entry: " + member.name)
            need(member.name == name and member.size == binding["bytes"], "unexpected/duplicate member or size: " + member.name)
            need((member.mode, member.uid, member.gid, member.mtime, member.uname, member.gname) ==
                 (0o444, 0, 0, 0, "", ""), "unexpected frozen tar metadata: " + name)
            digest = hashlib.sha256()
            saved = bytearray() if name in CAPTURE else None
            output = open_member(rootfd, name) if rootfd is not None else None
            try:
                remaining = member.size
                while remaining:
                    chunk = stream.read(min(1024 * 1024, remaining))
                    need(chunk, "truncated member: " + name)
                    remaining -= len(chunk)
                    digest.update(chunk)
                    if saved is not None:
                        saved.extend(chunk)
                    if output is not None:
                        output.write(chunk)
                need(digest.hexdigest() == binding["sha256"], "member hash mismatch: " + name)
                padding = (-member.size) % 512
                need(stream.read(padding) == bytes(padding), "nonzero/truncated member padding: " + name)
                position += 512 + member.size + padding
                if output is not None:
                    output.flush()
                    os.fchmod(output.fileno(), 0o444)
                    os.utime(output.fileno(), (0, 0))
            finally:
                if output is not None:
                    output.close()
            if saved is not None:
                capture[name] = bytes(saved)
        trailer = ((position + 1024 + 10239) // 10240) * 10240 - position
        need(stream.read(trailer) == bytes(trailer), "extra member or invalid tar terminator")
        need(stream.read(1) == b"", "extra decompressed archive data")
    return capture


def validate_bindings(capture, members):
    for name in ("INPUT_PACKET.json", "intake_with_paths.json"):
        need(sha(capture[name]) == PINS[name], "embedded document pin mismatch: " + name)
    packet, intake, endpoints = (decode(capture[name]) for name in
                                ("INPUT_PACKET.json", "intake_with_paths.json", "ENDPOINTS.json"))
    need(packet["schema"] == "p196.executor5-continuation1489.copy-only-input-packet.v1", "wrong packet schema")
    need(packet["files"] == {n: b for n, b in members.items() if n != "INPUT_PACKET.json"}, "packet/index membership mismatch")
    need(intake["status"] == "COMPLETE_EXACT_ACCEPTED_DEPENDENCY_INTAKE" and intake["module_count"] == 132,
         "wrong recorded base intake")
    need(intake["compiler_calls"] == intake["checker_calls"] == 0 and intake["missing"] == [], "unexpected base intake claim")
    modules = packet["modules"]
    need(isinstance(modules, dict) and len(modules) == 132 and modules == intake["modules"], "132 base records changed")
    need(set(packet["actual_pair_bindings"]) == set(modules), "actual-pair module set mismatch")
    payload = set()
    for module, record in modules.items():
        stem = module.replace(".", "/")
        for kind, name in (("source", "sources/" + stem + ".lean"), ("object", "lib/" + stem + ".olean")):
            actual = packet["actual_pair_bindings"][module][kind]
            need(actual["path"] == name and record.get(kind, name) == name, "pair path mismatch: " + module)
            need(members[name] == {"bytes": actual["bytes"], "sha256": actual["sha256"]} and
                 record[kind + "_sha256"] == actual["sha256"], "pair hash/size mismatch: " + module)
            payload.add(name)
    order = [PREFIX + name for name in TARGETS]
    need(packet["target_order"] == order and set(packet["targets"]) == set(order), "six target/order mismatch")
    all_endpoints = []
    for short, (size, digest) in TARGETS.items():
        module = PREFIX + short
        target = packet["targets"][module]
        name = "sources/" + module.replace(".", "/") + ".lean"
        need(target["source"] == name and target["source_bytes"] == size and target["source_sha256"] == digest,
             "target source binding mismatch: " + module)
        need(members[name] == {"bytes": size, "sha256": digest} and target["object_provided"] is False,
             "target source/object mismatch: " + module)
        need("lib/" + module.replace(".", "/") + ".olean" not in members, "unexpected target object: " + module)
        all_endpoints.extend(target["endpoints"])
        payload.add(name)
    need(len(all_endpoints) == len(set(all_endpoints)) == packet["endpoint_count"] == 21, "endpoint count mismatch")
    need(endpoints["target_order"] == order and endpoints["endpoint_count"] == 21 and
         endpoints["targets"] == {m: packet["targets"][m]["endpoints"] for m in order}, "endpoint binding mismatch")
    need(payload == {n for n in members if n.startswith(("sources/", "lib/"))} and len(payload) == 270,
         "missing or extra source/object payload")
    return packet["qualifications"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet_directory", type=Path, help="Contains exact PARTS.json, ARCHIVE_INDEX.json, and parts/")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--verify-only", action="store_true", help="Stream all actual bytes; write no extracted source/object tree")
    mode.add_argument("--destination", type=Path, help="Create this new directory after all byte/binding validation succeeds")
    parser.add_argument("--report", type=Path, help="Write a new JSON observation report; existing reports are never overwritten")
    args = parser.parse_args()
    report = {"schema": "p196.exact1489-copy-only-intake-observation.v1", "status": "FAILED_BYTE_INTAKE",
              "compiler_calls": 0, "checker_calls": 0, "native_calls": 0, "new_acceptance_claimed": False,
              "script_sha256": sha(Path(__file__).read_bytes()), "extraction_completed": False}
    exitcode = 1
    try:
        if args.report is not None:
            need(not os.path.lexists(args.report), "report already exists")
        root = args.packet_directory.absolute()
        need(stat.S_ISDIR(root.lstat().st_mode), "packet root must be a real directory")
        archive, members = assemble(root)
        qualifications = validate_bindings(scan(archive, members), members)
        if args.destination is not None:
            destination = args.destination.absolute()
            os.mkdir(destination, 0o700)  # Atomic fresh-directory claim; never merges or overwrites.
            report["created_destination"] = str(destination)
            rootfd = os.open(destination, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
            try:
                validate_bindings(scan(archive, members, rootfd), members)
            finally:
                os.close(rootfd)
            report["extraction_completed"] = True
        report.update(status="VERIFIED_EXACT_INPUT_BYTES_ONLY", archive=ARCHIVE, archive_bytes=ARCHIVE_BYTES,
                      archive_sha256=ARCHIVE_SHA, manifest_sha256=PINS, checked_parts=40, checked_members=295,
                      recorded_pair_bindings_checked=132, source_only_targets_checked=6, bound_endpoint_names=21,
                      qualifications=qualifications, verify_only=args.verify_only)
        exitcode = 0
    except Exception as error:
        report["error"] = type(error).__name__ + ": " + str(error)
        report["partial_destination_may_remain"] = "created_destination" in report
    encoded = (json.dumps(report, sort_keys=True, indent=2, ensure_ascii=True) + "\n").encode("ascii")
    if args.report is not None:
        try:
            fd = os.open(args.report, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o444)
            with os.fdopen(fd, "wb") as stream:
                stream.write(encoded)
        except OSError as error:
            print("Report was not saved: " + str(error), file=sys.stderr)
            exitcode = 1
    sys.stdout.buffer.write(encoded)
    return exitcode


if __name__ == "__main__":
    sys.exit(main())

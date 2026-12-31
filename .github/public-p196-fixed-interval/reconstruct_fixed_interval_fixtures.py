"""Reconstruct the exact, bounded, public historical test fixture."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat

def need(value, code):
    if not value:
        raise ValueError(code)

def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}

def read_regular(path, maximum):
    before = path.lstat()
    need(stat.S_ISREG(before.st_mode) and 0 <= before.st_size <= maximum, "REGULAR_BOUNDED_FILE")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    with os.fdopen(fd, "rb") as stream:
        opened = os.fstat(stream.fileno())
        need((opened.st_dev, opened.st_ino, opened.st_size) ==
             (before.st_dev, before.st_ino, before.st_size), "OPENED_FILE_IDENTITY")
        raw = stream.read(maximum + 1)
        after = os.fstat(stream.fileno())
    need(len(raw) == before.st_size <= maximum and
         (after.st_size, after.st_mtime_ns, after.st_ctime_ns) ==
         (opened.st_size, opened.st_mtime_ns, opened.st_ctime_ns), "COMPLETE_STABLE_READ")
    return raw

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    root = args.index.resolve(strict=True).parent
    index_raw = read_regular(args.index, 65536)
    index = json.loads(index_raw)
    need(index["schema"] == "p196.lossless-bounded-UTF8-delivery.v1" and
         index["role"] == "fixed-interval-test-fixtures.json" and
         index["whole_hosted"] is False and index["encoding"] == "utf-8" and
         index["complete_partition_inverse"] is True, "FIXTURE_DELIVERY")
    need(type(index["maximum_part_bytes"]) is int and
         index["maximum_part_bytes"] == 650000 and len(index["parts"]) == 14,
         "FIXED_PART_BOUNDS")
    chunks, byte_offset, utf16_offset = [], 0, 0
    for sequence, item in enumerate(index["parts"], 1):
        role = "fixed-interval-test-fixtures.json.parts/part-%03d.txt" % sequence
        need(type(item["sequence"]) is int and item["sequence"] == sequence and
             item["role"] == role and type(item["byte_offset"]) is int and
             item["byte_offset"] == byte_offset and type(item["utf16_start"]) is int and
             item["utf16_start"] == utf16_offset, "ORDERED_PARTITION")
        relative = Path(role)
        current = root
        for part in relative.parts[:-1]:
            current = current / part
            need(stat.S_ISDIR(current.lstat().st_mode), "REGULAR_PARENT_DIRECTORY")
        raw = read_regular(root / relative, 650000)
        need(pin(raw) == item["identity"], "WHOLE_PART_IDENTITY")
        text = raw.decode("utf-8", errors="strict")
        utf16_offset += len(text.encode("utf-16-le")) // 2
        byte_offset += len(raw)
        need(type(item["utf16_end"]) is int and item["utf16_end"] == utf16_offset,
             "UTF16_PARTITION")
        chunks.append(raw)
    whole = b"".join(chunks)
    expected = {"bytes": 6841393,
                "sha256": "4437c063edadfecd6f8e7a6fbf0286a712beb7c0e5355a4ca25d403e872de1a4",
                "git_blob": "fec9915800f003ec9a7775f0f1945b188d9fffc0"}
    need(pin(whole) == index["whole"] == expected, "WHOLE_FIXTURE_IDENTITY")
    pack = json.loads(whole)
    need(pack["schema"] == "p196.fixed-interval-manifest-fixtures.v1" and
         len(pack["records"]) == 22, "WHOLE_FIXTURE_SCHEMA")
    with args.output.open("xb") as stream:
        need(stream.write(whole) == len(whole), "COMPLETE_WRITE")
        stream.flush()
        os.fsync(stream.fileno())
    need(pin(read_regular(args.output, expected["bytes"])) == expected, "OUTPUT_READBACK")
    print("P196_FIXED_INTERVAL_FIXTURE_RESULT " + json.dumps(
        {"status": "PASS", "index": pin(index_raw), "parts": 14,
         "fixture": expected, "records": 22, "external_acquisitions": 0},
        sort_keys=True))
    return 0

if __name__ == "__main__":
    raise SystemExit(main())

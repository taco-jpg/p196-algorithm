"""Bounded lossless transport for the one canonical generated source catalog.

Physical files retain the 96 MiB limit. The decoded JSON has a separate finite
2 GiB ceiling, matching the existing complete-evidence ceiling. No archived
research payload, preservation-map limit, or native policy is changed here.
"""
from __future__ import annotations
import codecs
import hashlib
import os
from pathlib import Path
import stat
import struct
import zlib

LEGACY_PATH = "docs/catalog/sources.json"
SOURCE_PATH = "docs/catalog/sources.json.gz"
PHYSICAL_LIMIT = 100663296
DECODED_LIMIT = 2147483648
BLOCK = 1048576
HEADER = b"\x1f\x8b\x08\x00\x00\x00\x00\x00\x02\xff"
LEGACY_IDENTITY = {
    "bytes": 11288424,
    "sha256": "28a06ce6f67b70ed33e98af3c275ccedc5bfddd024c0de91e4c846629339f719",
    "git_blob": "4271009625be043f38f75129b781ec03007f5d24",
}
TRANSITION = {
    "schema": "p196.generated-sources-gzip-transition.v1",
    "old_path": LEGACY_PATH, "new_path": SOURCE_PATH,
    "original": LEGACY_IDENTITY, "prior": LEGACY_IDENTITY,
    "mode": "100644", "physical_byte_limit": PHYSICAL_LIMIT,
    "decoded_byte_limit": DECODED_LIMIT,
    "preserve_original_git_bytes": True, "native_acceptance": False,
}


def need(ok, message):
    if not ok:
        raise ValueError(message)


def identity(raw):
    need(type(raw) is bytes, "Exact source-catalog byte body")
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii")
                                    + b"\0" + raw).hexdigest()}


def selected_transition(value):
    """Exact typed selector; boolean/integer coercion cannot grant admission."""
    import json
    need(type(value) is dict, "Explicit source-catalog transition required")
    need(json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)
         == json.dumps(TRANSITION, sort_keys=True, separators=(",", ":"), allow_nan=False),
         "Exact finite source-catalog transition")
    return value


def decoded_chunks(compressed):
    need(type(compressed) is bytes and 18 <= len(compressed) <= PHYSICAL_LIMIT,
         "Source-catalog compressed physical limit")
    need(compressed[:10] == HEADER, "Canonical deterministic single-member gzip header")
    expected_size = struct.unpack("<I", compressed[-4:])[0]
    need(expected_size <= DECODED_LIMIT, "Source-catalog decoded limit")
    decoder = zlib.decompressobj(31)
    decoded_size = 0
    try:
        for start in range(0, len(compressed), BLOCK):
            pending = compressed[start:start + BLOCK]
            while pending:
                old_length = len(pending)
                decoded = decoder.decompress(pending, min(BLOCK, DECODED_LIMIT - decoded_size + 1))
                pending = decoder.unconsumed_tail
                need(decoded or len(pending) < old_length, "Bounded gzip decoder progress")
                decoded_size += len(decoded)
                need(decoded_size <= expected_size and decoded_size <= DECODED_LIMIT,
                     "Every decoded chunk stays within the declared bound")
                need(not decoder.unused_data, "No trailing gzip member or bytes")
                if decoded:
                    yield decoded
        while True:
            decoded = decoder.decompress(b"", min(BLOCK, DECODED_LIMIT - decoded_size + 1))
            if not decoded:
                break
            decoded_size += len(decoded)
            need(decoded_size <= expected_size and decoded_size <= DECODED_LIMIT,
                 "Bounded gzip decoder completion")
            yield decoded
    except zlib.error as error:
        raise ValueError("Invalid source-catalog gzip CRC or stream") from error
    need(decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail
         and decoded_size == expected_size, "Complete exact single-member gzip inverse")


def decode_source_catalog(compressed):
    return b"".join(decoded_chunks(compressed))


def source_catalog_receipt(compressed, original=None):
    """Authenticate every decoded byte, optionally against the renderer's input."""
    if original is not None:
        need(type(original) is bytes and len(original) <= DECODED_LIMIT,
             "Bounded exact renderer JSON bytes")
    need(type(compressed) is bytes and len(compressed) >= 18,
         "Complete source-catalog gzip")
    size = struct.unpack("<I", compressed[-4:])[0]
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(size).encode("ascii") + b"\0")
    utf8 = codecs.getincrementaldecoder("utf-8")("strict")
    position = 0
    for block in decoded_chunks(compressed):
        if original is not None:
            need(memoryview(original)[position:position + len(block)] == block,
                 "Every decoded byte equals the original generated JSON")
        sha.update(block); git.update(block); utf8.decode(block, final=False)
        position += len(block)
    utf8.decode(b"", final=True)
    need(original is None or position == len(original), "Complete renderer byte inverse")
    return {"schema": "p196.generated-sources-gzip-inverse.v1",
            "physical": identity(compressed),
            "logical": {"bytes": position, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()},
            "physical_byte_limit": PHYSICAL_LIMIT, "decoded_byte_limit": DECODED_LIMIT,
            "complete_byte_inverse": True, "renderer_bytes_compared": original is not None}


def read_source_catalog(path):
    """Read the exact regular physical file before bounded decoding."""
    path = Path(path)
    descriptor = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        before = os.fstat(descriptor)
        need(stat.S_ISREG(before.st_mode) and before.st_size <= PHYSICAL_LIMIT,
             "Regular bounded source-catalog file")
        chunks = []
        total = 0
        while True:
            block = os.read(descriptor, min(BLOCK, PHYSICAL_LIMIT - total + 1))
            if not block:
                break
            total += len(block)
            need(total <= PHYSICAL_LIMIT, "Source-catalog file grew beyond its physical limit")
            chunks.append(block)
        after = os.fstat(descriptor)
        need((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_ctime_ns)
             == (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns)
             and total == before.st_size, "Source-catalog file changed while reading")
    finally:
        os.close(descriptor)
    return decode_source_catalog(b"".join(chunks))

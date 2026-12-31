#!/usr/bin/env python3
"""DATA-only restoration of the frozen Original7 250-provider closure.

No Lean, checker, shell, subprocess, provider proof, native gate, ref mutation,
or acceptance decision is performed. A separately bound owner supplies the
original setup clock and deadline. This program does not authenticate a task
claim or grant any execution allowance.

Existing decoder semantics: helper 103815db67ead0300340613923a5edb6ed0a0272,
driver 26cba655829a0c4b45ae26cd4f9b99f78fc19b7a, and restore() from
81f083ea7a8f6b40976c511a3786879128bf3dd5. Exact provenance is in the plan.
"""
import argparse
import base64
import hashlib
import io
import json
import math
import os
from pathlib import Path
import re
import signal
import stat
import sys
import tarfile
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile
import zlib

REPOSITORY = "taco-jpg/p196-algorithm"
PLAN_SOURCE_TRANSPORT = "43242e0dbfdc517fbd142e26f04634cf23291320"
INPUT_PINS = json.loads(r'''{"O7_ACQ_RESOURCES.json":{"bytes":449517,"sha256":"350848fe85b2b9185ebfd9ae968559152956dd071cd7cca6681a014be83b8d7c","git_blob":"39b44ccb3d3a0ab92146b93bc117786abf4a7a76"},"O7_ACQ_CONTAINERS.json":{"bytes":162046,"sha256":"52b6fff247cb99f33c2371252cb6ab2cb9116edd8c74400d98c2cc4dfdd1975c","git_blob":"e006d424f628ca5816c721e62db00d43a4dc020b"},"O7_ACQ_RECIPES.json":{"bytes":792873,"sha256":"5a5577bf6f46846690da0400bad10fbb33883cd9834f410a16405a75ee13e88a","git_blob":"7199502c55d6c563821269706305835d1c963fe2"},"O7_ACQ_INLINE_SOURCES.json":{"bytes":560125,"sha256":"40f0c94fbc9ad64b52d2f356ecf8f6576005db3f229db749b6982d5df7b20f3e","git_blob":"cdda45f55136890a60105e605b2401f396a4b0b0"},"O7_ACQ_REFERENCE_RESOLUTION.json":{"bytes":99208,"sha256":"040adacdcbc96ee43ac86d5265e1d8c683438f5620c3778c68466db25ba6f6f7","git_blob":"d4f01a9fb0d89fb8dd5400f39088971e349ac0ba"}}''')
EXPECTED_PAYLOAD_BYTES = 95334430
EXPECTED_HTTP_BODY_READ_BOUND = 113906793
ARTIFACT_METADATA_READ_BOUND = 65537
TOTAL_HTTP_BODY_READ_BOUND = 113972330
EXPECTED_OUTPUT_BYTES = 185594888
MAX_RESOURCE_BYTES = 24217736
MAX_OUTPUT_BYTES = 13922984
MAX_ENCODED_BYTES = 16 * 1024 * 1024
MAX_ARCHIVE_ENTRIES = 100000
TAR_EXPANSION_CAP_BYTES = 64 * 1024 * 1024
MAX_EVENT_BYTES = 16 * 1024 * 1024
CHUNK_BYTES = 65536
EXPECTED_KIND_COUNTS = {
    "INLINE_UTF8": 36, "CONCAT_BASE64_GZIP": 12,
    "EXACT_ZIP_MEMBER": 338, "EXACT_TAR_GZIP_MEMBER": 5, "RAW_UTF8": 57,
    "HISTORICAL_JSON_ZLIB_BASE64_FILE": 10, "HISTORICAL_BASE64_GZIP": 6,
    "HISTORICAL_CONCAT_BASE64_GZIP": 13,
    "HISTORICAL_JSON_ZLIB_BASE64_PAYLOAD": 9, "CONCAT_RAW_BASE64": 6,
    "BASE64_ZLIB": 1, "JSON_FRAGMENT_BASE64_GZIP": 6, "RAW_BYTES": 1,
}
TOKEN_ENV = "P196_ARTIFACT_READ_TOKEN"
STATE = None
ROOT = None
STARTED = None
DEADLINE = None
EVENT_BYTES = 0
NETWORK_BYTES = 0

class DataFailure(Exception):
    pass

def require(test, code):
    if not test:
        raise DataFailure(code)

def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def check(raw, expected, code):
    got = identity(raw)
    require(all(got[k] == expected[k] for k in ("bytes", "sha256", "git_blob")), code)
    return got

def unique_json(raw):
    def pairs(items):
        out = {}
        for key, value in items:
            require(key not in out, "DUPLICATE_JSON_KEY")
            out[key] = value
        return out
    return json.loads(raw, object_pairs_hook=pairs)

def write_new(path, raw, mode=0o600):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    path.chmod(mode)

def json_bytes(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode()

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


HTTP = urllib.request.build_opener(NoRedirect())

def budget():
    require(time.monotonic() < DEADLINE, "CALLER_DEADLINE_EXHAUSTED")

def hard_deadline(_signum, _frame):
    # The caller also retains its enclosing deadline. Completed JSONL records
    # and immutable partial files remain available if this hard bound fires.
    os._exit(124)

def safe_path(name, directory=False):
    require(isinstance(name, str) and name and "\0" not in name and
            "\\" not in name and ":" not in name and not name.startswith("/"),
            "UNSAFE_RELATIVE_PATH")
    if directory and name.endswith("/"):
        name = name[:-1]
    require(name and all(p not in ("", ".", "..") for p in name.split("/")),
            "UNSAFE_RELATIVE_COMPONENT")
    require(all(ord(c) >= 32 and ord(c) != 127 for c in name), "CONTROL_PATH_CHARACTER")
    return name

def pin_shape(pin):
    require(isinstance(pin, dict) and type(pin.get("bytes")) is int and
            0 < pin["bytes"] <= MAX_RESOURCE_BYTES and
            re.fullmatch(r"[0-9a-f]{64}", pin.get("sha256", "")) and
            re.fullmatch(r"[0-9a-f]{40}", pin.get("git_blob", "")),
            "BAD_EXACT_PIN")

def regular_read(path, limit):
    budget()
    st = path.lstat()
    require(stat.S_ISREG(st.st_mode) and st.st_size <= limit, "INPUT_NOT_BOUNDED_REGULAR_FILE")
    with path.open("rb") as stream:
        raw = stream.read(limit + 1)
    require(len(raw) <= limit, "INPUT_READ_LIMIT")
    budget()
    return raw

def event(kind, **fields):
    global EVENT_BYTES
    budget()
    raw = json_bytes({"event": kind, "elapsed_from_caller_start": time.monotonic() - STARTED,
                      **fields})
    require(EVENT_BYTES + len(raw) <= MAX_EVENT_BYTES, "EVIDENCE_BOUND")
    with (ROOT / "evidence" / "events.jsonl").open("ab") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    EVENT_BYTES += len(raw)

def write_exact(path, raw, pin):
    budget()
    check(raw, pin, "WRITE_IDENTITY")
    require(not path.exists() and not path.is_symlink(), "OUTPUT_ALREADY_EXISTS")
    # ROOT is newly created, exclusively owned by this DATA operation.
    write_new(path, raw, 0o444)
    check(regular_read(path, pin["bytes"]), pin, "OUTPUT_READBACK")
    budget()

def json_access(obj, path):
    for component in path:
        obj = obj[component]
    return obj

def resource_id(pin):
    return "sha256:" + pin["sha256"] + ":" + str(pin["bytes"])

def ordered_parts(parts):
    require(isinstance(parts, list) and parts and
            [p["order"] for p in parts] == list(range(1, len(parts) + 1)),
            "PART_ORDER")
    return parts

def load_plan(inputs_root):
    docs = {}
    for filename, pin in INPUT_PINS.items():
        raw = regular_read(inputs_root / filename, pin["bytes"])
        check(raw, pin, "FROZEN_PLAN_INPUT")
        docs[filename] = unique_json(raw)
    resources = docs["O7_ACQ_RESOURCES.json"]["resources"]
    containers = docs["O7_ACQ_CONTAINERS.json"]["containers"]
    outputs = docs["O7_ACQ_RECIPES.json"]["outputs"]
    inline = docs["O7_ACQ_INLINE_SOURCES.json"]["records"]
    refs = docs["O7_ACQ_REFERENCE_RESOLUTION.json"]
    require(len(resources) == 200 and len(containers) == 16 and len(outputs) == 500
            and len(inline) == 36 and refs["reference_count"] == 235
            and refs["unresolved"] == [] and refs["cycles"] == [], "EXACT_PLAN_COUNTS")
    require(refs["original_transport"] == PLAN_SOURCE_TRANSPORT, "ORIGINAL_TRANSPORT_PIN")
    require(docs["O7_ACQ_RECIPES.json"]["reference_recipes_remaining"] == 0,
            "UNRESOLVED_TYPED_RECIPE")
    R, C, I = {}, {}, {}
    transfer_kinds = {}
    for row in resources:
        pin_shape(row["identity"])
        rid = row["resource_id"]
        require(rid == resource_id(row["identity"]) and rid not in R, "RESOURCE_DEDUP")
        req, limits, pin = row["primary_request"], row["limits"], row["identity"]
        kind = req["kind"]
        require(kind in ("git_blob", "immutable_raw_url", "github_actions_artifact"),
                "UNSUPPORTED_PRIMARY_REQUEST")
        expected_cap = 2 * pin["bytes"] + 4096 if kind == "git_blob" else pin["bytes"] + 1
        require(limits["http_response_limit_bytes"] == expected_cap and
                limits["raw_payload_bytes"] == pin["bytes"] and
                limits["raw_payload_read_limit_bytes"] == pin["bytes"] + 1,
                "RESOURCE_READ_BOUND")
        if kind == "git_blob":
            require(req["repository"] == REPOSITORY and req["blob"] == pin["git_blob"],
                    "GIT_RESOURCE_ROUTE")
        elif kind == "immutable_raw_url":
            parsed = urllib.parse.urlsplit(req["url"])
            require(parsed.scheme == "https" and parsed.netloc == "raw.githubusercontent.com"
                    and not parsed.query and not parsed.fragment and
                    re.fullmatch(r"/taco-jpg/p196-algorithm/[0-9a-f]{40}/.+", parsed.path),
                    "IMMUTABLE_RAW_ROUTE")
            safe_path(parsed.path[1:])
        else:
            require(req == {"kind": "github_actions_artifact", "repository": REPOSITORY,
                            "artifact_id": 17791409213, "original_run_id": 51645671927,
                            "original_source_commit": "5f7ca5743b0879454e566107c80a7f2755373e4e"},
                    "EXACT_ARTIFACT_ROUTE")
        transfer_kinds[kind] = transfer_kinds.get(kind, 0) + 1
        R[rid] = row
    require(transfer_kinds == {"git_blob": 56, "immutable_raw_url": 143,
                              "github_actions_artifact": 1}, "TRANSFER_KIND_COUNTS")
    require(sum(r["identity"]["bytes"] for r in resources) == EXPECTED_PAYLOAD_BYTES and
            sum(r["limits"]["http_response_limit_bytes"] for r in resources)
            == EXPECTED_HTTP_BODY_READ_BOUND, "AGGREGATE_TRANSFER_BOUND")
    for row in inline:
        pin_shape(row["identity"])
        require(row["inline_id"] == "inline:" + row["identity"]["git_blob"]
                and row["inline_id"] not in I, "INLINE_IDENTITY")
        check(row["text"].encode("utf-8"), row["identity"], "INLINE_UTF8_ORIGINAL")
        I[row["inline_id"]] = row
    for row in containers:
        pin_shape(row["identity"])
        cid = row["container_id"]
        require(cid == "container:" + row["identity"]["sha256"] and cid not in C
                and row["format"] in ("zip", "tar.gz"), "CONTAINER_IDENTITY")
        construction = row["construction"]
        if construction["kind"] == "ACQUIRED_EXACT_ARCHIVE":
            require(construction["resource"] in R and
                    R[construction["resource"]]["identity"] == row["identity"],
                    "EXACT_ACQUIRED_ARCHIVE")
        else:
            require(construction["kind"] == "CONCAT_ASCII_BASE64_DECODE"
                    and construction["strip_ascii_whitespace"] is True
                    and construction["decoded_bytes_limit"] == row["identity"]["bytes"],
                    "EXACT_ASSEMBLED_ARCHIVE")
            for part in ordered_parts(construction["parts"]):
                require(part["resource"] in R, "ARCHIVE_PART_ROUTE")
        names = set()
        for member in row["selected_members"]:
            safe_path(member["member"])
            pin_shape(member["expected"])
            require(member["member"] not in names, "SELECTED_ARCHIVE_MEMBER_DUPLICATE")
            names.add(member["member"])
        C[cid] = row
    seen, modules, kinds, imports_by_module = set(), {}, {}, {}
    selected_archive_members, referenced_resources, referenced_inline = set(), set(), set()
    for row in outputs:
        module, side, pin, recipe = row["module"], row["side"], row["expected"], row["recipe"]
        require(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*", module)
                and side in ("source", "object") and (module, side) not in seen,
                "PROVIDER_IDENTITY")
        pin_shape(pin)
        require(pin["bytes"] <= MAX_OUTPUT_BYTES and recipe["expected"] == pin and
                type(row["compile"]) is int and row["compile"] == 0 and
                type(row["replay"]) is int and row["replay"] == 0, "NO_PROVIDER_PROOF")
        expected_path = ("sources/" if side == "source" else "lib/") + \
                        module.replace(".", "/") + (".lean" if side == "source" else ".olean")
        require(row["destination"] == expected_path, "EXACT_OUTPUT_PATH")
        safe_path(expected_path)
        kind = recipe["kind"]
        require(kind in EXPECTED_KIND_COUNTS, "UNSUPPORTED_RECIPE")
        kinds[kind] = kinds.get(kind, 0) + 1
        if kind == "INLINE_UTF8":
            require(recipe["inline_id"] in I and I[recipe["inline_id"]]["identity"] == pin,
                    "INLINE_RECIPE")
            referenced_inline.add(recipe["inline_id"])
        elif kind in ("EXACT_ZIP_MEMBER", "EXACT_TAR_GZIP_MEMBER"):
            cid, member = recipe["container"], recipe["member"]
            require(cid in C and C[cid]["format"] == ("zip" if kind == "EXACT_ZIP_MEMBER"
                                                     else "tar.gz"), "ARCHIVE_CODEC_JOIN")
            safe_path(member)
            matches = [m for m in C[cid]["selected_members"] if m["member"] == member]
            require(len(matches) == 1 and matches[0]["expected"] == pin
                    and matches[0]["output"] == module + "." + side, "ARCHIVE_MEMBER_JOIN")
            selected_archive_members.add((cid, member))
        elif "resource" in recipe:
            require(recipe["resource"] in R, "DIRECT_RESOURCE_JOIN")
            referenced_resources.add(recipe["resource"])
        elif "parts" in recipe:
            for part in ordered_parts(recipe["parts"]):
                require(part["resource"] in R, "PART_RESOURCE_JOIN")
                referenced_resources.add(part["resource"])
        else:
            raise DataFailure("RECIPE_WITHOUT_EXACT_DATA_INPUT")
        if side == "source":
            require(isinstance(row.get("imports"), list), "SOURCE_IMPORT_METADATA")
            imports_by_module[module] = row["imports"]
        else:
            require("imports" not in row or row["imports"] is None, "OBJECT_IMPORT_FIELD")
        modules.setdefault(module, set()).add(side)
        seen.add((module, side))
    for c in C.values():
        construction = c["construction"]
        if "resource" in construction:
            referenced_resources.add(construction["resource"])
        else:
            referenced_resources.update(p["resource"] for p in construction["parts"])
    require(len(modules) == 250 and all(s == {"source", "object"} for s in modules.values())
            and kinds == EXPECTED_KIND_COUNTS and len(selected_archive_members) == 343
            and referenced_resources == set(R) and referenced_inline == set(I),
            "COMPLETE_SELECTED_CLOSURE")
    require(sum(o["expected"]["bytes"] for o in outputs) == EXPECTED_OUTPUT_BYTES,
            "FINAL_EXPANDED_OUTPUT_BOUND")
    temporary, complete, order = set(), set(), []
    def visit(module):
        require(module not in temporary, "PROJECT_IMPORT_CYCLE")
        if module in complete:
            return
        temporary.add(module)
        for dep in imports_by_module[module]:
            if dep in ("Std", "Lean") or dep.startswith("Init."):
                continue
            require(dep in modules, "PROVIDER_IMPORT_OUTSIDE_FROZEN_CLOSURE")
            visit(dep)
        temporary.remove(module)
        complete.add(module)
        order.append(module)
    for module in modules:
        visit(module)
    return docs, R, C, I, outputs, order

def open_response(url, authenticated=False):
    budget()
    parsed = urllib.parse.urlsplit(url)
    require(parsed.scheme == "https" and parsed.hostname and not parsed.username
            and not parsed.password and not parsed.fragment and parsed.port in (None, 443),
            "UNSAFE_HTTPS_DESTINATION")
    host = parsed.hostname
    require(host in ("api.github.com", "github.com", "raw.githubusercontent.com") or
            host.endswith(".blob.core.windows.net") or
            host.endswith(".githubusercontent.com") or host.endswith(".amazonaws.com"),
            "UNEXPECTED_DATA_HOST")
    headers = {"User-Agent": "P196-Original7-Exact-Provider-DATA"}
    if authenticated:
        require(parsed.netloc == "api.github.com" and not parsed.query and
                (re.fullmatch(r"/repos/taco-jpg/p196-algorithm/git/blobs/[0-9a-f]{40}", parsed.path)
                 or re.fullmatch(r"/repos/taco-jpg/p196-algorithm/actions/artifacts/[0-9]+(?:/zip)?",
                                 parsed.path)), "TOKEN_TARGET_NOT_FIXED_API")
        token = os.environ.get(TOKEN_ENV)
        require(isinstance(token, str) and token and "\r" not in token and "\n" not in token,
                "ARTIFACT_READ_TOKEN_MISSING")
        headers["Authorization"] = "Bearer " + token
        headers["Accept"] = "application/vnd.github+json"
    try:
        return HTTP.open(urllib.request.Request(url, headers=headers),
                         timeout=min(20.0, max(0.001, DEADLINE - time.monotonic())))
    except urllib.error.HTTPError as error:
        return error

def response_bytes(stream, limit):
    global NETWORK_BYTES
    require(type(limit) is int and limit > 0, "HTTP_READ_BOUND_TYPE")
    chunks, count = [], 0
    while count < limit:
        budget()
        raw = stream.read(min(CHUNK_BYTES, limit - count))
        if not raw:
            break
        count += len(raw)
        NETWORK_BYTES += len(raw)
        require(NETWORK_BYTES <= TOTAL_HTTP_BODY_READ_BOUND, "TOTAL_HTTP_BODY_BOUND")
        chunks.append(raw)
    require(count < limit, "HTTP_RESPONSE_BOUND_REACHED")
    budget()
    return b"".join(chunks)

def capture_http_failure(stream, limit, label):
    status = stream.status
    raw = response_bytes(stream, min(limit, 65537))
    path = ROOT / "evidence" / "http-failure.bin"
    write_new(path, raw)
    event("HTTP_FAILURE", label=label, status=status, identity=identity(raw),
          body_path="evidence/http-failure.bin")
    raise DataFailure("HTTP_STATUS_" + str(status))

def acquire_all(resources):
    paths = {}
    for row in resources.values():
        budget()
        rid, pin, req = row["resource_id"], row["identity"], row["primary_request"]
        event("ACQUISITION_START", resource_id=rid, request_kind=req["kind"], expected=pin)
        if req["kind"] == "git_blob":
            url = "https://api.github.com/repos/" + REPOSITORY + "/git/blobs/" + req["blob"]
            with open_response(url, True) as stream:
                if stream.status != 200:
                    capture_http_failure(stream, row["limits"]["http_response_limit_bytes"], rid)
                wrapped = response_bytes(stream, row["limits"]["http_response_limit_bytes"])
            doc = unique_json(wrapped)
            require(doc["encoding"] == "base64" and doc["sha"] == pin["git_blob"]
                    and doc["size"] == pin["bytes"] and isinstance(doc["content"], str),
                    "GIT_API_HEADER_MISMATCH")
            encoded = re.sub(rb"[ \t\r\n\f\v]", b"", doc["content"].encode("ascii"))
            require(len(encoded) == 4 * ((pin["bytes"] + 2) // 3), "GIT_BASE64_SIZE")
            raw = base64.b64decode(encoded, validate=True)
            require(base64.b64encode(raw) == encoded, "GIT_BASE64_CANONICAL")
        elif req["kind"] == "immutable_raw_url":
            with open_response(req["url"], False) as stream:
                if stream.status != 200:
                    capture_http_failure(stream, row["limits"]["http_response_limit_bytes"], rid)
                raw = response_bytes(stream, row["limits"]["http_response_limit_bytes"])
        else:
            api = ("https://api.github.com/repos/" + REPOSITORY +
                   "/actions/artifacts/" + str(req["artifact_id"]))
            with open_response(api, True) as stream:
                if stream.status != 200:
                    capture_http_failure(stream, ARTIFACT_METADATA_READ_BOUND, "artifact-metadata")
                metadata_raw = response_bytes(stream, ARTIFACT_METADATA_READ_BOUND)
            meta = unique_json(metadata_raw)
            require(meta["id"] == req["artifact_id"] and
                    meta["size_in_bytes"] == pin["bytes"] and meta["expired"] is False and
                    meta["workflow_run"]["id"] == req["original_run_id"] and
                    meta.get("digest") in (None, "sha256:" + pin["sha256"]),
                    "ORIGINAL_ARTIFACT_API_MISMATCH")
            # The stored source commit is provenance, not an asserted run head.
            # The authenticated original run id, artifact id, size and digest
            # bind the bytes; report the API's head without conflating fields.
            observed_head = meta["workflow_run"].get("head_sha")
            write_new(ROOT / "evidence" / "original-artifact-metadata.json", metadata_raw)
            event("ARTIFACT_METADATA", identity=identity(metadata_raw),
                  artifact_id=req["artifact_id"], original_run_id=req["original_run_id"],
                  observed_head=observed_head, source_commit_provenance=req["original_source_commit"],
                  expired=False, digest=meta.get("digest"))
            url, authenticated, stream = api + "/zip", True, None
            for _ in range(4):
                stream = open_response(url, authenticated)
                if stream.status == 200:
                    break
                if stream.status not in (301, 302, 303, 307, 308):
                    with stream:
                        capture_http_failure(stream, row["limits"]["http_response_limit_bytes"], rid)
                location = stream.headers.get("Location")
                stream.close()
                require(isinstance(location, str) and location, "ARTIFACT_REDIRECT_MISSING")
                url = urllib.parse.urljoin(url, location)
                authenticated = False
            else:
                raise DataFailure("ARTIFACT_REDIRECT_LIMIT")
            with stream:
                raw = response_bytes(stream, row["limits"]["http_response_limit_bytes"])
        try:
            check(raw, pin, "ACQUIRED_ORIGINAL_IDENTITY")
        except DataFailure:
            write_new(ROOT / "evidence" / "failed-acquisition.bin", raw)
            event("ACQUISITION_IDENTITY_FAILURE", resource_id=rid, expected=pin,
                  observed=identity(raw), body_path="evidence/failed-acquisition.bin")
            raise
        path = ROOT / "transports" / (pin["sha256"] + ".bin")
        write_exact(path, raw, pin)
        paths[rid] = path
        STATE["resources"].append({"resource_id": rid, "identity": pin,
                                   "path": str(path.relative_to(ROOT))})
        event("ACQUISITION_COMPLETE", resource_id=rid, identity=pin)
    require(len(paths) == 200, "ALL_RESOURCE_ACQUISITIONS")
    return paths

def read_resource(rid, resources, paths):
    require(rid in resources and rid in paths, "RESOURCE_NOT_ACQUIRED")
    pin = resources[rid]["identity"]
    raw = regular_read(paths[rid], pin["bytes"])
    check(raw, pin, "RESOURCE_REUSE_IDENTITY")
    return raw

def assemble_parts(recipe, resources, paths):
    fragments, wire_parts, offset = [], [], 0
    for part in ordered_parts(recipe["parts"]):
        raw = read_resource(part["resource"], resources, paths)
        if "start" in part or "end_exclusive" in part:
            require(part.get("start") == offset and
                    part.get("end_exclusive") == offset + len(raw), "ORIGINAL_PART_OFFSETS")
            offset += len(raw)
        wire_parts.append(raw)
        field = part.get("json_field")
        if field is not None:
            document = unique_json(raw)
            header = recipe.get("fragment_header_validation")
            if header is not None:
                require(document.get("encoding") == header["encoding"] and
                        header["index_matches_order"] is True and
                        document.get("index") == part["order"], "ORIGINAL_FRAGMENT_HEADER")
            fragment = document[field]
            require(isinstance(fragment, str), "FRAGMENT_TYPE")
            fragments.append(fragment.encode("ascii"))
        else:
            fragments.append(raw)
    wire = b"".join(wire_parts)
    if recipe.get("opaque") is not None:
        check(wire, recipe["opaque"], "ORIGINAL_OPAQUE_PART_CONCAT")
    encoded = b"".join(fragments)
    if recipe.get("strip_ascii_whitespace", False):
        encoded = re.sub(rb"[ \t\r\n\f\v]", b"", encoded)
    require(len(encoded) <= MAX_ENCODED_BYTES, "ENCODED_DATA_BOUND")
    return encoded

def exact_inflate(compressed, expected_bytes, codec):
    require(type(expected_bytes) is int and 0 <= expected_bytes <= TAR_EXPANSION_CAP_BYTES,
            "EXPANSION_BOUND_TYPE")
    budget()
    decoder = zlib.decompressobj(31 if codec == "gzip" else 15)
    raw = decoder.decompress(compressed, expected_bytes + 1)
    require(len(raw) <= expected_bytes and decoder.eof and
            not decoder.unconsumed_tail and not decoder.unused_data, "COMPRESSED_STREAM_BOUND")
    budget()
    return raw

def decode_object(encoded, recipe, codec):
    require(len(encoded) <= MAX_ENCODED_BYTES, "ENCODED_OBJECT_BOUND")
    if recipe.get("encoded") is not None:
        check(encoded, recipe["encoded"], "ENCODED_OBJECT_IDENTITY")
    if recipe.get("encoded_sha256") is not None:
        require(hashlib.sha256(encoded).hexdigest() == recipe["encoded_sha256"], "ENCODED_HASH")
    if recipe.get("encoded_size_if_canonical") is not None:
        require(len(encoded) == recipe["encoded_size_if_canonical"], "ENCODED_CANONICAL_SIZE")
    compressed = base64.b64decode(encoded, validate=True)
    if recipe.get("compressed") is not None:
        check(compressed, recipe["compressed"], "COMPRESSED_OBJECT_IDENTITY")
    raw = exact_inflate(compressed, recipe["expected"]["bytes"], codec)
    check(raw, recipe["expected"], "DECODED_ORIGINAL_OBJECT")
    if recipe.get("gzip_crc32") is not None:
        require(format(zlib.crc32(raw) & 0xffffffff, "08x") == recipe["gzip_crc32"],
                "ORIGINAL_GZIP_CRC32")
    return raw

def historical_object(row, resources, paths):
    recipe, expected = row["recipe"], row["expected"]
    parts = [read_resource(p["resource"], resources, paths)
             for p in ordered_parts(recipe["parts"])]
    kind = recipe["kind"]
    if kind in ("HISTORICAL_BASE64_GZIP", "HISTORICAL_CONCAT_BASE64_GZIP"):
        encoded = re.sub(rb"[ \t\r\n\f\v]", b"", b"".join(parts))
        codec = "gzip"
    elif kind == "HISTORICAL_JSON_ZLIB_BASE64_FILE":
        require(len(parts) == 1, "JSON_FILE_CARRIER_COUNT")
        document, selection = unique_json(parts[0]), recipe["json_selection"]
        require(document["schema"] == selection["schema"], "ORIGINAL_JSON_FILE_SCHEMA")
        entry = document["files"][selection["member"]]
        require(entry["encoding"] == "zlib+base64" and
                entry["bytes"] == expected["bytes"] and entry["sha256"] == expected["sha256"]
                and isinstance(entry["data"], str), "ORIGINAL_JSON_FILE_PIN")
        require(selection["access"] == ["files", selection["member"], "data"],
                "EXACT_JSON_FILE_ACCESS")
        encoded = entry["data"].encode("ascii")
        codec = "zlib"
    elif kind == "HISTORICAL_JSON_ZLIB_BASE64_PAYLOAD":
        require(len(parts) == 1, "JSON_PAYLOAD_CARRIER_COUNT")
        document, selection = unique_json(parts[0]), recipe["json_selection"]
        for key, value in selection["optional_headers"].items():
            require(key not in document or document[key] == value, "ORIGINAL_PAYLOAD_HEADER")
        if selection["schema_if_required"] is not None:
            require(document["schema"] == selection["schema_if_required"], "ORIGINAL_PAYLOAD_SCHEMA")
        for key, selected in (("source", recipe.get("source")), ("raw", expected),
                              ("encoded", recipe.get("encoded")), ("compressed", recipe.get("compressed"))):
            if key in document:
                require(isinstance(selected, dict) and isinstance(document[key], dict),
                        "ORIGINAL_EMBEDDED_PIN_MISSING")
                item = document[key]
                embedded_git = item.get("git_blob", item.get("git_blob_sha1"))
                require(item["bytes"] == selected["bytes"] and item["sha256"] == selected["sha256"]
                        and (embedded_git is None or embedded_git == selected["git_blob"]),
                        "ORIGINAL_EMBEDDED_PIN_MISMATCH")
        require(selection["field"] == "payload" and
                isinstance(document["payload"], str), "ORIGINAL_PAYLOAD_TYPE")
        encoded = document["payload"].encode("ascii")
        codec = "zlib"
    else:
        raise DataFailure("UNSELECTED_HISTORICAL_CODEC")
    return decode_object(encoded, recipe, codec)

def install_output(row, raw):
    pin = row["expected"]
    check(raw, pin, "SELECTED_FILE_IDENTITY")
    if row["side"] == "source":
        text = raw.decode("utf-8", errors="strict")
        found = re.findall(r"^import\s+(\S+)\s*$", text, re.M)
        require(found == row["imports"], "LITERAL_PROVIDER_IMPORT_ORDER")
    write_exact(ROOT / safe_path(row["destination"]), raw, pin)
    STATE["outputs"].append({"module": row["module"], "side": row["side"],
                             "path": row["destination"], "identity": pin,
                             "recipe_kind": row["recipe"]["kind"]})
    event("OUTPUT_MATERIALIZED", module=row["module"], side=row["side"],
          path=row["destination"], identity=pin)

def container_bytes(container, resources, paths):
    construction = container["construction"]
    if construction["kind"] == "ACQUIRED_EXACT_ARCHIVE":
        raw = read_resource(construction["resource"], resources, paths)
    else:
        encoded = assemble_parts(construction, resources, paths)
        require(len(encoded) == 4 * ((container["identity"]["bytes"] + 2) // 3),
                "ASSEMBLED_ARCHIVE_BASE64_SIZE")
        raw = base64.b64decode(encoded, validate=True)
        require(base64.b64encode(raw) == encoded, "ASSEMBLED_ARCHIVE_CANONICAL_BASE64")
        write_exact(ROOT / "assembled" / (container["identity"]["sha256"] + ".zip"),
                    raw, container["identity"])
    check(raw, container["identity"], "EXACT_CONTAINER_IDENTITY")
    return raw

def materialize_archives(containers, resources, paths, outputs):
    wanted = {(row["recipe"]["container"], row["recipe"]["member"]): row
              for row in outputs if row["recipe"]["kind"] in
              ("EXACT_ZIP_MEMBER", "EXACT_TAR_GZIP_MEMBER")}
    require(len(wanted) == 343, "EXACT_ARCHIVE_OUTPUT_COUNT")
    for cid, container in containers.items():
        budget()
        event("CONTAINER_START", container_id=cid, format=container["format"],
              identity=container["identity"])
        raw = container_bytes(container, resources, paths)
        selected = {m["member"]: m for m in container["selected_members"]}
        entries = {}
        if container["format"] == "zip":
            with zipfile.ZipFile(io.BytesIO(raw), "r") as handle:
                infos = handle.infolist()
                require(len(infos) <= MAX_ARCHIVE_ENTRIES, "ZIP_HEADER_COUNT_BOUND")
                for info in infos:
                    budget()
                    require(info.orig_filename == info.filename, "ZIP_TRUNCATED_FILENAME")
                    name = safe_path(info.filename, info.is_dir())
                    require(name not in entries, "ZIP_DUPLICATE_PATH")
                    mode = stat.S_IFMT(info.external_attr >> 16)
                    require(mode in (0, stat.S_IFREG, stat.S_IFDIR)
                            and not (info.flag_bits & 1), "ZIP_UNSAFE_MEMBER_TYPE")
                    require((info.is_dir() and mode in (0, stat.S_IFDIR)) or
                            (not info.is_dir() and mode in (0, stat.S_IFREG)),
                            "ZIP_DIRECTORY_MODE_MISMATCH")
                    entries[name] = info
                require(set(selected) <= set(entries), "ZIP_MISSING_SELECTED_MEMBER")
                for name, declared in selected.items():
                    info = entries[name]
                    require(not info.is_dir() and info.file_size == declared["expected"]["bytes"],
                            "ZIP_SELECTED_SIZE_OR_TYPE")
                    with handle.open(info, "r") as stream:
                        data = stream.read(declared["expected"]["bytes"] + 1)
                    budget()
                    check(data, declared["expected"], "ZIP_SELECTED_ORIGINAL_BYTES")
                    install_output(wanted[(cid, name)], data)
                observed = {"format": "zip", "entry_count": len(infos),
                            "selected_member_count": len(selected)}
        else:
            # New bounded TAR adapter. The 64MiB ceiling is an implementation
            # rejection bound, not a historical observation of expanded size.
            tar_raw = exact_inflate(raw, TAR_EXPANSION_CAP_BYTES, "gzip")
            require(len(tar_raw) % 512 == 0 and len(tar_raw) >= 1024,
                    "TAR_BLOCK_STRUCTURE")
            with tarfile.open(fileobj=io.BytesIO(tar_raw), mode="r:") as handle:
                infos = handle.getmembers()
                require(len(infos) <= MAX_ARCHIVE_ENTRIES, "TAR_HEADER_COUNT_BOUND")
                for info in infos:
                    budget()
                    name = safe_path(info.name, info.isdir())
                    require(name not in entries, "TAR_DUPLICATE_PATH")
                    require(info.isdir() or info.type in (tarfile.REGTYPE, tarfile.AREGTYPE),
                            "TAR_LINK_DEVICE_OR_UNSUPPORTED_MEMBER")
                    require(not getattr(info, "sparse", None) and info.size >= 0,
                            "TAR_SPARSE_OR_NEGATIVE_SIZE")
                    require(not info.isdir() or info.size == 0, "TAR_DIRECTORY_PAYLOAD")
                    entries[name] = info
                require(0 <= handle.offset <= len(tar_raw) - 1024 and
                        not tar_raw[handle.offset:].strip(b"\0"), "TAR_TRAILING_NONZERO_DATA")
                require(set(selected) <= set(entries), "TAR_MISSING_SELECTED_MEMBER")
                for name, declared in selected.items():
                    info = entries[name]
                    require(info.isfile() and info.size == declared["expected"]["bytes"],
                            "TAR_SELECTED_SIZE_OR_TYPE")
                    stream = handle.extractfile(info)
                    require(stream is not None, "TAR_SELECTED_STREAM_MISSING")
                    with stream:
                        data = stream.read(declared["expected"]["bytes"] + 1)
                    budget()
                    check(data, declared["expected"], "TAR_SELECTED_ORIGINAL_BYTES")
                    install_output(wanted[(cid, name)], data)
                observed = {"format": "tar.gz", "entry_count": len(infos),
                            "selected_member_count": len(selected),
                            "observed_uncompressed_bytes": len(tar_raw),
                            "observed_uncompressed_identity": identity(tar_raw),
                            "uncompressed_rejection_cap": TAR_EXPANSION_CAP_BYTES}
            del tar_raw
        STATE["containers"].append({"container_id": cid, "identity": container["identity"],
                                     **observed})
        event("CONTAINER_COMPLETE", container_id=cid, **observed)

def materialize_other(row, resources, paths, inline):
    recipe, kind = row["recipe"], row["recipe"]["kind"]
    if kind == "INLINE_UTF8":
        raw = inline[recipe["inline_id"]]["text"].encode("utf-8")
    elif kind in ("RAW_UTF8", "RAW_BYTES"):
        raw = read_resource(recipe["resource"], resources, paths)
    elif kind in ("CONCAT_BASE64_GZIP", "JSON_FRAGMENT_BASE64_GZIP"):
        raw = decode_object(assemble_parts(recipe, resources, paths), recipe, "gzip")
    elif kind.startswith("HISTORICAL_"):
        raw = historical_object(row, resources, paths)
    elif kind == "BASE64_ZLIB":
        raw = decode_object(read_resource(recipe["resource"], resources, paths), recipe, "zlib")
    elif kind == "CONCAT_RAW_BASE64":
        encoded = assemble_parts(recipe, resources, paths)
        require(len(encoded) == 4 * ((row["expected"]["bytes"] + 2) // 3)
                and len(encoded) == recipe["canonical_encoded_bytes"], "RAW_BASE64_SIZE")
        if recipe.get("encoded") is not None:
            check(encoded, recipe["encoded"], "RAW_BASE64_ORIGINAL_ENCODING")
        raw = base64.b64decode(encoded, validate=True)
        require(base64.b64encode(raw) == encoded, "RAW_BASE64_NONCANONICAL")
    else:
        raise DataFailure("UNSUPPORTED_NONARCHIVE_RECIPE")
    install_output(row, raw)

def final_integrity(outputs, resources, paths, inputs_root):
    observed = set()
    for root_name in ("sources", "lib"):
        for path in (ROOT / root_name).rglob("*"):
            budget()
            require(not path.is_symlink(), "FINAL_SYMLINK")
            if path.is_file():
                observed.add(str(path.relative_to(ROOT)))
            else:
                require(path.is_dir(), "FINAL_SPECIAL_FILE")
    require(observed == {row["destination"] for row in outputs}, "EXACT_FINAL_500_PATHS")
    for row in outputs:
        raw = regular_read(ROOT / row["destination"], row["expected"]["bytes"])
        check(raw, row["expected"], "FINAL_PROVIDER_BYTES")
    for rid, path in paths.items():
        pin = resources[rid]["identity"]
        check(regular_read(path, pin["bytes"]), pin, "FINAL_TRANSPORT_BYTES")
    for filename, pin in INPUT_PINS.items():
        check(regular_read(inputs_root / filename, pin["bytes"]), pin, "FINAL_PLAN_BYTES")
    require(len(STATE["outputs"]) == 500 and len(STATE["resources"]) == 200 and
            len(STATE["containers"]) == 16, "FINAL_MATERIALIZATION_COUNTS")
    event("FINAL_INTEGRITY", files=500, modules=250, resources=200, containers=16,
          final_output_bytes=EXPECTED_OUTPUT_BYTES, provider_compile=0, provider_replay=0)

def write_result(status, error_code=None):
    budget()
    STATE["status"] = status
    STATE["elapsed_from_caller_start"] = time.monotonic() - STARTED
    STATE["materializer_elapsed"] = time.monotonic() - STATE["materializer_started_monotonic"]
    STATE["http_response_bytes_read"] = NETWORK_BYTES
    STATE["error_code"] = error_code
    raw = json_bytes(STATE)
    require(len(raw) <= 4 * 1024 * 1024, "RESULT_JSON_BOUND")
    write_new(ROOT / "evidence" / "RESULT.json", raw, 0o444)
    budget()
    print(json.dumps({"status": status, "result_identity": identity(raw),
                      "provider_files": len(STATE["outputs"]),
                      "resources": len(STATE["resources"]), "native_calls": 0},
                     separators=(",", ":")), flush=True)

def main():
    global ROOT, STARTED, DEADLINE, STATE
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs-root", required=True)
    parser.add_argument("--output-root", required=True)
    parser.add_argument("--task-reference", required=True)
    parser.add_argument("--started-monotonic", type=float, required=True)
    parser.add_argument("--deadline-monotonic", type=float, required=True)
    args = parser.parse_args()
    STARTED, DEADLINE = args.started_monotonic, args.deadline_monotonic
    now = time.monotonic()
    require(math.isfinite(STARTED) and math.isfinite(DEADLINE) and
            0 <= STARTED <= now < DEADLINE, "CALLER_CLOCK_INVALID")
    require(args.task_reference.strip() and len(args.task_reference) <= 4096,
            "TASK_PROVENANCE_LABEL_MISSING")
    signal.signal(signal.SIGALRM, hard_deadline)
    signal.setitimer(signal.ITIMER_REAL, max(0.001, DEADLINE - now))
    inputs_root = Path(args.inputs_root).resolve(strict=True)
    ROOT = Path(args.output_root).absolute()
    require(not ROOT.exists() and not ROOT.is_symlink(), "FRESH_OUTPUT_ROOT_REQUIRED")
    ROOT.mkdir(parents=False, exist_ok=False, mode=0o700)
    (ROOT / "evidence").mkdir(mode=0o700)
    STATE = {
        "schema": "p196.original7.exact250-provider-materialization.v1",
        "status": "STARTED_DATA_ONLY", "task_reference": args.task_reference,
        "task_reference_authentication": "EXTERNAL_OWNER_RECORD_REQUIRED_NOT_SELF_AUTHENTICATED",
        "caller_started_monotonic": STARTED, "caller_deadline_monotonic": DEADLINE,
        "materializer_started_monotonic": now,
        "source_script_identity": identity(Path(__file__).read_bytes()),
        "plan_inputs": INPUT_PINS, "source_transport": PLAN_SOURCE_TRANSPORT,
        "resources": [], "containers": [], "outputs": [],
        "provider_compile": 0, "provider_replay": 0, "native_calls": 0,
        "authority_granted": False, "admission_granted": False,
        "pending_original7_targets_executed": 0, "ref_updates": 0,
        "http_response_bytes_bound": TOTAL_HTTP_BODY_READ_BOUND,
        "tar_per_container_expansion_rejection_bound": TAR_EXPANSION_CAP_BYTES,
        "tar_size_qualification": "Not a historical uncompressed-size observation.",
    }
    try:
        event("START", task_reference=args.task_reference, plan_inputs=INPUT_PINS,
              caller_clock_check="EXTERNAL_OWNER_SETUP_CLOCK; numeric ordering only",
              authority_granted=False)
        docs, resources, containers, inline, outputs, order = load_plan(inputs_root)
        STATE["provider_topological_order"] = order
        event("PLAN_VERIFIED", providers=250, files=500, resolved_references=235,
              network_payload_bytes=EXPECTED_PAYLOAD_BYTES)
        token = os.environ.get(TOKEN_ENV)
        require(isinstance(token, str) and token and "\n" not in token and "\r" not in token,
                "ARTIFACT_READ_TOKEN_MISSING")
        paths = acquire_all(resources)
        materialize_archives(containers, resources, paths, outputs)
        for row in outputs:
            if row["recipe"]["kind"] not in ("EXACT_ZIP_MEMBER", "EXACT_TAR_GZIP_MEMBER"):
                budget()
                materialize_other(row, resources, paths, inline)
        final_integrity(outputs, resources, paths, inputs_root)
        write_result("ALL_500_ORIGINAL_FILES_MATERIALIZED_DATA_ONLY")
        return 0
    except Exception as error:
        # Do not print exception URLs: redirected storage URLs may be signed.
        code = str(error) if isinstance(error, DataFailure) else type(error).__name__
        code = code[:240]
        if time.monotonic() < DEADLINE:
            event("DATA_FAILURE", error_code=code, completed_files=len(STATE["outputs"]))
            write_result("FAILED_DATA_ONLY_PARTIALS_RETAINED", code)
        return 1

if __name__ == "__main__":
    sys.exit(main())

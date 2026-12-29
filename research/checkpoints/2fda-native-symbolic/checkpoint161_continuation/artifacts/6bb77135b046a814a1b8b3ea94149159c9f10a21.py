"""Exact public transport recovery and native evidence utilities for CP161."""
import base64, hashlib, json, os, re, urllib.request
from pathlib import Path

REPO = "taco-jpg/p196-algorithm"
API = "https://api.github.com/repos/" + REPO
ROOT = Path(os.environ["P196_NATIVE_ROOT"])
CACHE = ROOT / "text-cache"
EVIDENCE = ROOT / "evidence"
TOKEN = os.environ.get("GH_TOKEN", "")
COUNTERS = {"public_text_fetches": 0, "fresh_raw_materializations": 0,
            "raw_cache_reuses": 0, "accepted_parent_builds": 0,
            "accepted_parent_replays": 0, "new_object_encodings": 0}

def pin(b):
    return {"blob": hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest(),
            "sha256": hashlib.sha256(b).hexdigest(), "bytes": len(b)}

def normalize(p):
    return {"blob": p.get("blob", p.get("git_blob_sha1_computed", p.get("git_blob_sha1"))),
            "sha256": p["sha256"], "bytes": p["bytes"]}

def checked(b, p, label):
    p = normalize(p)
    got = pin(b)
    assert all(p[k] is None or got[k] == p[k] for k in p), (label, got, p)
    return b

def write_json(path, obj):
    path = Path(path); path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes((json.dumps(obj, indent=2, ensure_ascii=False) + "\n").encode())

def api(method, suffix, payload=None):
    headers = {"Accept": "application/vnd.github+json", "User-Agent": "p196-cp161-exact-native",
               "X-GitHub-Api-Version": "2022-11-28"}
    if TOKEN:
        headers["Authorization"] = "Bearer " + TOKEN
    body = None if payload is None else json.dumps(payload).encode()
    if body is not None:
        headers["Content-Type"] = "application/json"
    request = urllib.request.Request(API + suffix, data=body, headers=headers, method=method)
    with urllib.request.urlopen(request, timeout=120) as response:
        return json.loads(response.read())

def get_text(p):
    p = normalize(p)
    assert re.fullmatch(r"[0-9a-f]{40}", p["blob"])
    CACHE.mkdir(parents=True, exist_ok=True)
    target = CACHE / (p["blob"] + ".txt")
    if target.exists():
        return checked(target.read_bytes(), p, "cached-text").decode("utf-8")
    response = api("GET", "/git/blobs/" + p["blob"])
    assert response["sha"] == p["blob"] and response["encoding"] == "base64"
    b = base64.b64decode(response["content"].replace("\n", ""), validate=True)
    checked(b, p, "public-text")
    b.decode("utf-8")
    target.write_bytes(b); target.chmod(0o444)
    COUNTERS["public_text_fetches"] += 1
    return b.decode("utf-8")

def publish_text(body):
    b = body.encode("utf-8") if isinstance(body, str) else body
    b.decode("utf-8")
    p = pin(b)
    response = api("POST", "/git/blobs", {"encoding": "utf-8", "content": b.decode()})
    assert response["sha"] == p["blob"], (response, p)
    assert get_text(p).encode() == b
    return p

def publish_json(obj):
    return publish_text(json.dumps(obj, indent=2, ensure_ascii=False) + "\n")

def safe_module(module):
    assert re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", module), module
    return Path(*module.split("."))

def exact_record(packet_text, binding):
    packet = json.loads(packet_text)
    record = packet["files"][binding["original_path"]]
    if "original_character_slice" in binding:
        s = binding["original_character_slice"]
        literal = packet_text[s["start"]:s["end_exclusive"]].encode()
        checked(literal, binding["record_text"], "literal-original-record")
        assert json.loads(literal) == record
    elif "compact_record" in binding:
        literal = json.dumps(record, separators=(",", ":"), ensure_ascii=False).encode()
        checked(literal, binding["compact_record"], "compact-original-record")
    assert record["encoding"] == "zlib+base64"
    assert isinstance(record["data"], str)
    return record

def zlib_raw(compressed, expected):
    import zlib
    z = zlib.decompressobj()
    b = z.decompress(compressed, expected["bytes"] + 1)
    assert len(b) == expected["bytes"] and z.eof and not z.unconsumed_tail and not z.unused_data
    return checked(b, expected, "decoded-raw")


def gzip_raw(compressed, expected):
    import zlib
    stream = zlib.decompressobj(16 + zlib.MAX_WBITS)
    body = stream.decompress(compressed, expected["bytes"] + 1)
    assert len(body) == expected["bytes"] and stream.eof
    assert not stream.unconsumed_tail and not stream.unused_data
    return checked(body, expected, "decoded-gzip-raw")

def original_encoded_record(locator, expected):
    binding = locator["complete_binding"]
    assert normalize(binding["raw"]) == normalize(expected)
    if isinstance(locator.get("packet"), dict):
        record = exact_record(get_text(locator["packet"]), binding)
    else:
        assert isinstance(locator.get("packet"), str), "unsupported-original-record-route"
        # Only the additional explicitly physical compact record route.
        literal = get_text(binding["compact_record"])
        record = json.loads(literal)
        checked(literal.encode("utf-8"), binding["compact_record"], "physical-compact-record")
    assert record["encoding"] == "zlib+base64"
    assert record["bytes"] == expected["bytes"] and record["sha256"] == expected["sha256"]
    encoded = record["data"].encode("ascii")
    count = binding.get("encoded_data_characters", binding.get("encoded_characters"))
    if count is not None:
        assert len(encoded) == count
    if "encoded_data_identity" in binding:
        checked(encoded, binding["encoded_data_identity"], "original-encoded-data")
    if "compressed_base64_text_sha256" in binding:
        assert hashlib.sha256(encoded).hexdigest() == binding["compressed_base64_text_sha256"]
    return record

def materialize(locator, expected):
    kind = locator["kind"]
    if kind == "public_git_utf8_source_blob":
        return checked(get_text(locator["pin"]).encode(), expected, "literal-source")
    if kind == "existing_archive_descriptor":
        text = locator["complete_descriptor_text"]
        checked(text.encode(), locator["descriptor_pin"], "embedded-descriptor")
        d = json.loads(text)
        transport = d["compressed_transport"]
        assert transport["algorithm"] == "zlib"
        chunks = []; offset = 0
        for i, part in enumerate(transport["parts"]):
            text = get_text(part)
            record = json.loads(text)
            assert record["encoding"] == "base64-of-zlib-stream-slice"
            assert record["slice_index"] == i and record["slice_count"] == len(transport["parts"])
            assert record["compressed_offset"] == part["compressed_offset"] == offset
            compressed = base64.b64decode(record["data"], validate=True)
            assert len(compressed) == part["compressed_slice_bytes"] == record["compressed_slice_bytes"]
            assert hashlib.sha256(compressed).hexdigest() == part["compressed_slice_sha256"] == record["compressed_slice_sha256"]
            assert record["raw_member_sha256"] == expected["sha256"]
            chunks.append(compressed); offset += len(compressed)
        compressed = b"".join(chunks)
        assert len(compressed) == transport["bytes"]
        assert hashlib.sha256(compressed).hexdigest() == transport["sha256"]
        return zlib_raw(compressed, expected)
    if kind == "existing_exporter04_record_segments":
        record_locator = locator["complete_record_locator"]
        chunks = []
        for segment in record_locator["segments"]:
            part = get_text(segment["part"])
            chunks.append(part[segment["part_start"]:segment["part_end_exclusive"]])
        literal = "".join(chunks).encode()
        checked(literal, record_locator["record_text"], "exporter04-literal-record")
        record = json.loads(literal)
        assert record["encoding"] == "zlib+base64"
        assert record["bytes"] == expected["bytes"] and record["sha256"] == expected["sha256"]
        return zlib_raw(base64.b64decode(record["data"], validate=True), expected)
    if kind == "existing_original_encoded_record":
        record = original_encoded_record(locator, expected)
        return zlib_raw(base64.b64decode(record["data"], validate=True), expected)
    if kind == "existing_gzip_base64_literal_parts":
        assert locator["codec"] == "gzip+base64"
        pieces = []; offset = 0
        for part in locator["literal_parts"]:
            assert part["start"] == offset
            piece = get_text(part["pin"]).encode("ascii")
            assert part["end_exclusive"] - part["start"] == len(piece)
            pieces.append(piece); offset = part["end_exclusive"]
        opaque = b"".join(pieces)
        checked(opaque, locator["opaque"], "gzip-full-literal")
        assert offset == len(opaque)
        compact = b"".join(opaque.split())
        compressed = base64.b64decode(compact, validate=True)
        if locator.get("compressed_identity") is not None:
            checked(compressed, locator["compressed_identity"], "gzip-compressed")
        return gzip_raw(compressed, expected)
    if kind == "existing_native_zlib_json_packet":
        assert locator["codec"] == "zlib+base64" and locator["payload_field"] == "payload"
        assert locator["compressed_identity_field"] == "compressed"
        assert locator["encoded_identity_field"] == "encoded"
        packet = json.loads(get_text(locator["packet"]))
        required = locator["required_packet_fields"]
        assert set(required) == {"module", "source", "raw", "compression", "encoding"}
        safe_module(required["module"])
        assert packet["module"] == required["module"]
        assert normalize(packet["source"]) == normalize(required["source"])
        assert normalize(packet["raw"]) == normalize(required["raw"]) == normalize(expected)
        assert packet["compression"] == required["compression"] == "zlib"
        assert packet["encoding"] == required["encoding"] == "base64"
        for field in ("compressed", "encoded"):
            inner_pin = normalize(packet[field])
            assert re.fullmatch(r"[0-9a-f]{40}", inner_pin["blob"])
            assert re.fullmatch(r"[0-9a-f]{64}", inner_pin["sha256"])
            assert isinstance(inner_pin["bytes"], int) and inner_pin["bytes"] > 0
            if locator.get(field + "_identity") is not None:
                assert inner_pin == normalize(locator[field + "_identity"])
        encoded = packet["payload"].encode("ascii")
        checked(encoded, packet["encoded"], "native-packet-encoded")
        compressed = base64.b64decode(b"".join(encoded.split()), validate=True)
        checked(compressed, packet["compressed"], "native-packet-compressed")
        return zlib_raw(compressed, expected)
    raise AssertionError("Unrecognized exact transport kind: " + kind)

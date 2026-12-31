def bind_fixed_historical_identity(raw, pin, label):
    bind_raw(raw, (pin["bytes"], pin["sha256"]), label)
    require(git_blob_sha1(raw) == pin["git_blob_sha1"],
            "Fixed historical Git identity differs: " + label)


def decode_fixed_historical_json(record, carrier, expected):
    module = record["module"]
    fixed = FIXED_HISTORICAL_JSON_OBJECTS.get(module)
    require(fixed is not None and record["encoding"] == "json-zlib-base64-file",
            "Unselected historical JSON object")
    require(record["parts"] == [fixed["part"]] and
            all(expected[key] == fixed["raw"][key]
                for key in ("bytes", "sha256", "git_blob_sha1")),
            "Fixed historical route or accepted raw identity changed")
    bind_fixed_historical_identity(carrier, fixed["part"], module + " original JSON carrier")
    document = unique_json(carrier)
    require(isinstance(document, dict) and document.get("schema") == fixed["schema"] and
            isinstance(document.get("files"), dict),
            "Original JSON file-carrier schema differs")
    safe_member(fixed["member"])
    entry = document["files"][fixed["member"]]
    require(isinstance(entry, dict) and entry.get("encoding") == "zlib+base64" and
            entry.get("bytes") == expected["bytes"] and
            entry.get("sha256") == expected["sha256"],
            "Original JSON raw identity differs")
    value = entry["data"]
    require(isinstance(value, str), "Original JSON file data is not text")
    encoded = value.encode("ascii", errors="strict")
    require(len(encoded) <= 16 * CHUNK, "Invalid bounded encoded historical object")
    bind_fixed_historical_identity(encoded, fixed["encoded"], module + " retained encoded object")
    compressed = base64.b64decode(encoded, validate=True)
    bind_fixed_historical_identity(compressed, fixed["compressed"], module + " retained compressed object")
    decoder = zlib.decompressobj(15)
    raw = decoder.decompress(compressed, expected["bytes"] + 1)
    require(decoder.eof and not decoder.unconsumed_tail and not decoder.unused_data,
            "Incomplete or extended original compressed stream")
    bind_fixed_historical_identity(raw, fixed["raw"], module + " original decoded accepted object")
    return raw



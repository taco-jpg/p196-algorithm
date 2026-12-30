"""Exact provider restoration extension for the pinned Root controller.
Read-only source draft. Root alone may integrate and activate it.
The baseline functions get_blob, check, require, sha, save, strings,
legacy_objects, imports_of and existing imports are reused unchanged.
"""

def gzip_object(row):
    p = row["provider"]
    pieces = []
    offset = 0
    for item in p["parts"]:
        require(item["index"] == len(pieces) and item["offset"] == offset,
                "Gzip part order")
        carrier = json.loads(get_blob(item["carrier"]))
        if "payload_key" in item:
            key = item["payload_key"]
            require(key in ("content", "data", "canonical_content"),
                    "Pinned gzip payload key")
            require(isinstance(carrier.get(key), str), "Gzip payload type")
            candidates = [carrier[key]]
        else:
            candidates = strings(carrier)
        matches = []
        for value in candidates:
            if len(value) < item["part"]["bytes"]:
                continue
            try:
                data = base64.b64decode("".join(value.split()), validate=True)
            except ValueError:
                continue
            if len(data) == item["part"]["bytes"] and sha(data) == item["part"]["sha256"]:
                matches.append(data)
        require(len(matches) == 1, "Unique authenticated gzip payload")
        pieces.append(check(matches[0], item["part"], "Gzip part"))
        offset += len(matches[0])
    compressed = check(b"".join(pieces), p["compressed"], "Gzip object")
    return check(gzip.decompress(compressed), row["object"], row["module"])


def accepted_receipt_record(row, document):
    p = row["provider"]
    mode = p.get("receipt_mode", "native")
    record = document
    if mode == "hosted_subject":
        subjects = document.get("subjects")
        require(isinstance(subjects, list), "Hosted subject list")
        matches = [x for x in subjects
                   if isinstance(x, dict) and x.get("module") == row["module"]]
        require(len(matches) == 1, "Unique original hosted subject")
        record = matches[0]
        require(record.get("status") == "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
                "Hosted subject rejected")
        execution = record.get("execution")
        require(isinstance(execution, dict) and execution.get("returncode") == 0,
                "Hosted subject process")
    elif mode == "hosted_envelope":
        execution = record.get("execution")
        require(isinstance(execution, dict) and execution.get("returncode") == 0,
                "Hosted envelope process")
        require(record.get("encoding") == "gzip+base64", "Hosted envelope schema")
        require(record.get("module") == row["module"], "Hosted envelope module")
    else:
        require(mode == "native", "Known original receipt mode")
        require(record.get("status") == "PASS", "Provider original rejected")
    require(record.get("module") == row["module"], "Provider receipt module")
    if "source_git_blob" in record:
        source_blob = record["source_git_blob"]
    else:
        source_record = record.get("source")
        require(isinstance(source_record, dict), "Original source metadata type")
        source_blob = source_record.get("git_blob")
    require(source_blob == row["source"]["git_blob"], "Provider original source")
    if "candidate_object" in record:
        require(record.get("adoptable_object") is True, "Candidate object not adopted")
        object_record = record["candidate_object"]
        require(isinstance(object_record, dict), "Candidate object metadata type")
        object_sha = object_record.get("sha256")
        object_bytes = object_record.get("bytes")
    elif "object_sha256" in record:
        object_sha = record["object_sha256"]
        object_bytes = record.get("object_bytes")
    else:
        object_record = record.get("original_object") if mode == "hosted_envelope" else record.get("object")
        require(isinstance(object_record, dict), "Original object metadata type")
        object_sha = object_record.get("sha256")
        object_bytes = object_record.get("bytes")
    if p.get("adoptable_object_required"):
        require(record.get("adoptable_object") is True, "Explicit original adoption")
    require(object_sha == row["object"]["sha256"] and
            object_bytes == row["object"]["bytes"], "Provider raw object identity")
    return record


def restore(m):
    dest = OUT.parent / ("actual-provider-imports-" + os.environ["GITHUB_RUN_ID"])
    dest.mkdir(exist_ok=False)
    old = legacy_objects(m)
    names = {r["module"] for r in m["providers"]}
    require(len(names) == len(m["providers"]) == m["provider_count"],
            "Exact pinned provider count")
    rows = []
    for row in m["providers"]:
        require(imports_of(get_blob(row["source"])) == row["imports"],
                "Accepted source import graph")
        require(all(n == "Std" or n in names for n in row["imports"]),
                "Complete accepted import cone")
        require(row["destination"] == row["module"].replace(".", "/") + ".olean",
                "Canonical module destination")
        p = row["provider"]
        kind = p["kind"]
        if kind == "original_partial_archive_member":
            data = old[row["module"]]
        elif kind == "retained_gzip_carriers":
            data = gzip_object(row)
        elif kind == "retained_zlib_base64_chunks":
            data = zlib_object(row)
        elif kind == "direct_authenticated_git_blob":
            data = check(get_blob(p["object_blob"]), row["object"], row["module"])
        else:
            raise RuntimeError("Unknown exact object transport")
        if p.get("receipt"):
            receipt_raw = get_blob(p["receipt"])
            accepted_receipt_record(row, json.loads(receipt_raw))
            (OUT / (row["module"].replace(".", "__") + ".original.json")).write_bytes(receipt_raw)
        else:
            require(kind == "original_partial_archive_member",
                    "Non-legacy original receipt required")
            require(p["original143"]["source_sha256"] == row["source"]["sha256"] and
                    p["original143"][".olean"]["sha256"] == row["object"]["sha256"] and
                    p["original143"][".olean"]["bytes"] == row["object"]["bytes"],
                    "Legacy accepted source/object binding")
        path = dest / row["destination"]
        require(path.resolve().is_relative_to(dest.resolve()), "Destination escape")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        path.chmod(0o444)
        rows.append({"module": row["module"], "source": row["source"],
                     "object": row["object"], "mode": "0444", "provider": kind})
    save(OUT / "RESTORE_RECEIPT.json",
         {"status": "EXACT_ACCEPTED_COPIES", "objects": rows,
          "accepted_compiler_invocations": 0, "accepted_kernel_replays": 0})
    return dest

"""Restore three exact archived Lean objects; never invoke Lean or mutate a ref."""
import base64, hashlib, json, lzma, os, pathlib, urllib.request
REPO = "taco-jpg/p196-algorithm"
MANIFEST = {"git_blob":"bd6320dbd068258f913ce35a8b2863c80ca25856","bytes":6229,"sha256":"380eecfa7691ed2e2f0d020a5fa732c98bfb0d376279ac86959bcf3f7c4c47c5"}
LIMIT = 32 * 1024 * 1024
def pin(raw):
    return {"git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
            "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}
def api(path, data=None, limit=2 * LIMIT):
    assert path.startswith("/git/blobs") or path == "/git/trees"
    payload = None if data is None else json.dumps(data, separators=(",", ":")).encode()
    request = urllib.request.Request("https://api.github.com/repos/" + REPO + path, data=payload,
        headers={"Authorization": "Bearer " + os.environ["GITHUB_TOKEN"],
                 "Accept": "application/vnd.github+json", "Content-Type": "application/json",
                 "User-Agent": "p196-root494839-archived-modular-byte-recovery"})
    with urllib.request.urlopen(request, timeout=60) as response:
        raw = response.read(limit + 1)
    assert len(raw) <= limit
    return json.loads(raw)
def read_blob(expected):
    response = api("/git/blobs/" + expected["git_blob"])
    assert response["sha"] == expected["git_blob"] and response["encoding"] == "base64"
    raw = base64.b64decode("".join(response["content"].split()), validate=True)
    actual = pin(raw)
    assert all(actual[k] == v for k, v in expected.items())
    return raw
def publish(raw):
    expected = pin(raw)
    response = api("/git/blobs", {"encoding": "base64", "content": base64.b64encode(raw).decode()})
    assert response["sha"] == expected["git_blob"]
    assert read_blob(expected) == raw
    return expected
def run():
    assert os.environ["GITHUB_REPOSITORY"] == REPO
    assert os.environ["GITHUB_EVENT_NAME"] == "push"
    assert os.environ["GITHUB_REF"] == "refs/heads/main"
    assert os.environ["GITHUB_RUN_ATTEMPT"] == "1" and os.environ["GITHUB_RUN_NUMBER"] == "1"
    manifest = json.loads(read_blob(MANIFEST))
    assert manifest["lean_invocations_authorized"] == 0
    assert manifest["ref_updates_from_runner_authorized"] == 0
    assert len(manifest["items"]) == 3
    root = pathlib.Path(os.environ["RUNNER_TEMP"]) / ("p196-modular-byte-recovery-" + os.environ["GITHUB_RUN_ID"])
    root.mkdir(parents=True, exist_ok=False)
    restored = []
    entries = []
    for item in manifest["items"]:
        name = item["name"]
        assert name in {"CarryPartition", "StrideCounts", "MaskPopulation"}
        compressed = read_blob(item["compressed"])
        decoder = lzma.LZMADecompressor(format=lzma.FORMAT_XZ, memlimit=64 * 1024 * 1024)
        raw = decoder.decompress(compressed, max_length=LIMIT + 1)
        assert len(raw) <= LIMIT and decoder.eof and not decoder.unused_data
        assert hashlib.sha256(raw).hexdigest() == item["expected_raw_sha256"]
        path = "objects/" + name + ".olean"
        target = root / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(raw)
        object_pin = publish(raw)
        restored.append({"name": name, "module": item["module"], "source": item["source"],
                         "compressed": pin(compressed), "object": object_pin,
                         "archived_receipts": item["archived_receipts"]})
        entries.append({"path": path, "mode": "100644", "type": "blob", "sha": object_pin["git_blob"]})
    result = {"schema": "P196_ARCHIVED_MODULAR_OBJECT_RECOVERY_RESULT_V1",
              "status": "THREE_EXACT_ARCHIVED_OBJECTS_RECOVERED_NO_LEAN_EXECUTION",
              "manifest": MANIFEST, "head": os.environ["GITHUB_SHA"],
              "run_id": os.environ["GITHUB_RUN_ID"], "run_attempt": 1, "run_number": 1,
              "restored": restored, "lean_invocations": 0, "ref_updates": 0,
              "object_bytes": sum(x["object"]["bytes"] for x in restored)}
    result_raw = (json.dumps(result, indent=2, sort_keys=True) + "\n").encode()
    (root / "RESULT.json").write_bytes(result_raw)
    result_pin = publish(result_raw)
    entries.append({"path": "RESULT.json", "mode": "100644", "type": "blob", "sha": result_pin["git_blob"]})
    tree = api("/git/trees", {"tree": entries})
    assert len(tree["sha"]) == 40
    print("P196_MODULAR_BYTE_RECOVERY_RESULT=" + json.dumps({"result": result_pin, "tree": tree["sha"]}, separators=(",", ":")), flush=True)
if __name__ == "__main__":
    run()

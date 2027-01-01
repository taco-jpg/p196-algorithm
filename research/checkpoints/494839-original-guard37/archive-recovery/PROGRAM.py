import base64, hashlib, io, json, os, pathlib, stat, urllib.request, zipfile

REPO = "taco-jpg/p196-algorithm"
ACTIVATION_PATH = "research/checkpoints/494839-original-guard37/archive-recovery/ACTIVATE.json"
WORKFLOW_PATH = ".github/workflows/research-494839-original37-archive-recovery-once.yml"
ROOT = pathlib.Path(os.environ["RUNNER_TEMP"]) / "p196-original37-archive-recovery"
ROOT.mkdir(parents=True, exist_ok=True)
COUNTS = {"artifact_download_requests": 0, "blob_creates": 0, "tree_creates": 0,
          "source_provider_type_compiler_invocations": 0, "git_ref_changes": 0,
          "old_original_endpoint_requests": 0}
class SafeRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        if not newurl.startswith("https://"):
            raise RuntimeError("HTTPS redirect required")
        nxt = super().redirect_request(req, fp, code, msg, headers, newurl)
        if nxt is not None:
            nxt.remove_header("Authorization")
        return nxt
OPENER = urllib.request.build_opener(SafeRedirect())
def identity(raw):
    return {"git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
            "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}
def encode_json(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode("utf-8")
def request_bytes(method, path, maximum, value=None):
    data = None if value is None else json.dumps(value, ensure_ascii=False).encode("utf-8")
    req = urllib.request.Request("https://api.github.com/repos/" + REPO + "/" + path,
        data=data, method=method, headers={"Authorization": "Bearer " + os.environ["GITHUB_TOKEN"],
        "Accept": "application/vnd.github+json", "Content-Type": "application/json",
        "User-Agent": "p196-original37-evidence-only-recovery"})
    with OPENER.open(req, timeout=180) as response:
        raw = response.read(maximum + 1)
    if method == "GET" and path == "actions/artifacts/18389517534/zip":
        (ROOT / "ACQUIRED_ORIGINAL37_UNVERIFIED.bin").write_bytes(raw)
        save_progress({"phase": "BOUNDED_ORIGINAL_RESPONSE_SAVED_BEFORE_IDENTITY_GUARDS",
            "observed_response": identity(raw), "configured_maximum": maximum,
            "exceeds_bound": len(raw) > maximum,
            "complete_original_archive_authenticated": False})
    if len(raw) > maximum:
        raise RuntimeError("Response size bound: " + path)
    return raw
def api(method, path, value=None):
    return json.loads(request_bytes(method, path, 33554432, value))
def read_blob(pin):
    d = api("GET", "git/blobs/" + pin["git_blob"])
    assert d["sha"] == pin["git_blob"] and d["encoding"] == "base64"
    raw = base64.b64decode("".join(d["content"].split()), validate=True)
    assert identity(raw) == pin
    return raw
def put_blob(raw):
    p = identity(raw)
    d = api("POST", "git/blobs", {"encoding": "base64",
        "content": base64.b64encode(raw).decode("ascii")})
    assert d["sha"] == p["git_blob"]
    COUNTS["blob_creates"] += 1
    return p
def save_progress(value):
    (ROOT / "PROGRESS.json").write_bytes(encode_json({"counts": COUNTS, "state": value}))
def checked_members(z, limits):
    files, seen, total = [], set(), 0
    for info in z.infolist():
        name = info.filename
        if info.is_dir():
            continue
        assert name and not name.startswith("/") and "\\" not in name and "\0" not in name
        assert all(part not in ("", ".", "..") for part in name.split("/"))
        assert name not in seen and not (info.flag_bits & 1)
        mode = (info.external_attr >> 16) & 0xFFFF
        assert not stat.S_ISLNK(mode)
        assert 0 <= info.file_size <= limits["member_bytes"]
        seen.add(name)
        total += info.file_size
        assert total <= limits["total_uncompressed_bytes"]
        files.append(info)
        assert len(files) <= limits["member_count"]
    return sorted(files, key=lambda x: x.filename), total
def self_test():
    lim = {"member_bytes": 10000, "total_uncompressed_bytes": 10000, "member_count": 10}
    def sample(names):
        out = io.BytesIO()
        with zipfile.ZipFile(out, "w") as z:
            for name in names:
                z.writestr(name, b"original bytes\n")
        return out.getvalue()
    with zipfile.ZipFile(io.BytesIO(sample(["A.json", "sub/B.bin"]))) as z:
        files, total = checked_members(z, lim)
        assert [f.filename for f in files] == ["A.json", "sub/B.bin"] and total == 30
    for names in [["../outside"], ["/absolute"], ["same", "same"]]:
        rejected = False
        try:
            with zipfile.ZipFile(io.BytesIO(sample(names))) as z:
                checked_members(z, lim)
        except AssertionError:
            rejected = True
        assert rejected
    return {"cases": 4, "passed": 4, "original_inputs": 0}
def main():
    assert os.environ["GITHUB_REPOSITORY"] == REPO
    assert os.environ["GITHUB_EVENT_NAME"] == "push"
    assert os.environ["GITHUB_REF"] == "refs/heads/main"
    assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"
    assert os.environ["GITHUB_RUN_NUMBER"] == "1"
    tests = self_test()
    sha = os.environ["GITHUB_SHA"]
    doc = api("GET", "contents/" + ACTIVATION_PATH + "?ref=" + sha)
    assert doc["type"] == "file" and doc["encoding"] == "base64"
    activation_raw = base64.b64decode("".join(doc["content"].split()), validate=True)
    assert identity(activation_raw)["git_blob"] == doc["sha"]
    activation = json.loads(activation_raw)
    assert activation["schema"] == "P196_ORIGINAL37_ARCHIVE_RECOVERY_ACTIVATION_V1"
    assert activation["status"] == "ROOT_ACTIVATED_EVIDENCE_ONLY"
    assert activation["program"] == identity(pathlib.Path(__file__).read_bytes())
    commit = api("GET", "commits/" + sha)
    assert [p["sha"] for p in commit["parents"]] == [activation["stage_commit"]]
    assert len(commit["files"]) == 1
    assert commit["files"][0]["filename"] == ACTIVATION_PATH
    assert commit["files"][0]["status"] == "added" and commit["files"][0]["sha"] == doc["sha"]
    m = json.loads(read_blob(activation["manifest"]))
    assert m["schema"] == "P196_ORIGINAL37_ARCHIVE_RECOVERY_MANIFEST_V1" and m["repository"] == REPO
    o, artifact, limits = m["original"], m["artifact"], m["limits"]
    assert o["run_id"] == 53109759010 and o["job_id"] == 164460838351
    assert o["activation_commit"] == "cb37a5aeea25109135c4d9b6c822d32f6242cfde"
    assert o["attempt"] == 1 and o["run_number"] == 1
    assert artifact["id"] == 18389517534 and artifact["size_in_bytes"] == 18891089
    assert artifact["digest"] == "sha256:01b71b4a3f9b1b1b49d59467052ebc759a5bfd3e59cc00700977c005b895bb20"
    run = json.loads(read_blob(o["terminal_run"]))
    jobs = json.loads(read_blob(o["terminal_jobs"]))
    arts = json.loads(read_blob(o["terminal_artifacts"]))
    assert run["id"] == o["run_id"] and run["head_sha"] == o["activation_commit"]
    assert run["status"] == "completed" and run["conclusion"] == "success"
    assert run["run_attempt"] == 1 and run["run_number"] == 1
    assert any(j["id"] == o["job_id"] and j["status"] == "completed" and j["conclusion"] == "success" for j in jobs["jobs"])
    assert artifact in arts["artifacts"]
    known = {}
    for p in m["known_existing_blobs"]:
        assert p["git_blob"] not in known or known[p["git_blob"]] == p
        known[p["git_blob"]] = p
    preflight = put_blob(encode_json({"schema": "P196_ARCHIVE_RECOVERY_IMMUTABLE_BLOB_PREFLIGHT_V1",
        "recovery_run_id": int(os.environ["GITHUB_RUN_ID"]), "native_invocations": 0}))
    save_progress({"phase": "WRITE_PERMISSION_CONFIRMED_BEFORE_ORIGINAL_ARCHIVE", "preflight": preflight})
    COUNTS["artifact_download_requests"] += 1
    assert COUNTS["artifact_download_requests"] == 1
    archive = request_bytes("GET", "actions/artifacts/18389517534/zip", limits["archive_bytes"])
    assert len(archive) == artifact["size_in_bytes"]
    assert hashlib.sha256(archive).hexdigest() == artifact["digest"].split(":", 1)[1]
    (ROOT / "ACQUIRED_ORIGINAL37_UNVERIFIED.bin").replace(ROOT / "ORIGINAL37.zip")
    archive_pin = put_blob(archive)
    print("P196_ORIGINAL37_ARCHIVE_SAVED " + json.dumps(archive_pin, sort_keys=True), flush=True)
    save_progress({"phase": "WHOLE_ORIGINAL_ZIP_SAVED", "archive": archive_pin})
    rows, raw_tree, batch, batch_bytes = [], None, [], 0
    def flush():
        nonlocal raw_tree, batch, batch_bytes
        if not batch:
            return
        payload = {"tree": batch}
        if raw_tree is not None:
            payload["base_tree"] = raw_tree
        result = api("POST", "git/trees", payload)
        raw_tree = result["sha"]
        COUNTS["tree_creates"] += 1
        batch, batch_bytes = [], 0
        save_progress({"phase": "RAW_MEMBER_TREE_PROGRESS", "archive": archive_pin,
            "raw_tree": raw_tree, "members_processed": len(rows)})
    with zipfile.ZipFile(io.BytesIO(archive)) as z:
        infos, total = checked_members(z, limits)
        paths = {f.filename for f in infos}
        assert all(p in paths for p in m["required_members"])
        for info in infos:
            raw = z.read(info)
            assert len(raw) == info.file_size
            p = identity(raw)
            row = {"path": info.filename, "pin": p, "zip_crc32": info.CRC,
                "zip_compressed_bytes": info.compress_size, "zip_uncompressed_bytes": info.file_size}
            entry = {"path": info.filename, "mode": "100644", "type": "blob"}
            if p["git_blob"] in known:
                assert p == known[p["git_blob"]]
                entry["sha"] = p["git_blob"]
                row["publication"] = "EXACT_ARCHIVE_BYTES_MATCH_PREVIOUSLY_PUBLISHED_GIT_BLOB"
            else:
                try:
                    if b"\0" in raw:
                        raise UnicodeError("binary NUL")
                    content = raw.decode("utf-8", errors="strict")
                    candidate = dict(entry, content=content)
                    size = len(json.dumps(candidate, ensure_ascii=False).encode("utf-8"))
                    if size <= limits["tree_json_bytes"]:
                        entry = candidate
                        row["publication"] = "EXACT_UTF8_INLINE_GIT_TREE"
                    else:
                        entry["sha"] = put_blob(raw)["git_blob"]
                        row["publication"] = "EXACT_LARGE_GIT_BLOB"
                except UnicodeError:
                    entry["sha"] = put_blob(raw)["git_blob"]
                    row["publication"] = "EXACT_BINARY_GIT_BLOB"
            entry_bytes = len(json.dumps(entry, ensure_ascii=False).encode("utf-8"))
            if batch and batch_bytes + entry_bytes > limits["tree_json_bytes"]:
                flush()
            batch.append(entry)
            batch_bytes += entry_bytes
            rows.append(row)
        flush()
    actual = api("GET", "git/trees/" + raw_tree + "?recursive=1")
    assert actual.get("truncated") is False
    actual_files = {r["path"]: r for r in actual["tree"] if r["type"] == "blob"}
    assert set(actual_files) == {r["path"] for r in rows}
    for r in rows:
        got = actual_files[r["path"]]
        assert got["sha"] == r["pin"]["git_blob"] and got["mode"] == "100644"
        if "size" in got:
            assert got["size"] == r["pin"]["bytes"]
    inventory = {"schema": "P196_ORIGINAL37_COMPLETE_ZIP_MEMBER_INVENTORY_V1",
        "status": "COMPLETE_EXACT_ORIGINAL_ARTIFACT_MEMBERS_PRESERVED",
        "original_run_id": o["run_id"], "original_job_id": o["job_id"],
        "artifact": artifact, "archive": archive_pin, "raw_tree": raw_tree,
        "file_count": len(rows), "total_uncompressed_bytes": total,
        "unique_blob_count": len({r["pin"]["git_blob"] for r in rows}), "files": rows,
        "omissions": [], "original_decoded_log_acquired": False}
    inventory_raw = encode_json(inventory)
    (ROOT / "INVENTORY.json").write_bytes(inventory_raw)
    inventory_pin = put_blob(inventory_raw)
    custody = {"schema": "P196_ORIGINAL37_ARCHIVE_RECOVERY_CUSTODY_V1",
        "status": "COMPLETE_ORIGINAL_ARCHIVE_BYTES_AND_MEMBERS",
        "original": o, "artifact": artifact, "archive": archive_pin,
        "inventory": inventory_pin, "raw_tree": raw_tree,
        "recovery": {"run_id": int(os.environ["GITHUB_RUN_ID"]),
            "head": sha, "attempt": 1, "run_number": 1,
            "workflow_path": WORKFLOW_PATH, "stage_commit": activation["stage_commit"],
            "whole_activation": activation, "activation": identity(activation_raw),
            "program": identity(pathlib.Path(__file__).read_bytes()),
            "manifest": activation["manifest"]},
        "counts": dict(COUNTS), "archive_digest_matches_native_metadata": True,
        "all_member_crc_checks_passed": True, "all_final_git_tree_pins_matched": True,
        "original_decoded_log_acquired": False, "original_endpoint_reacquisitions": 0,
        "self_tests": tests, "mathematical_adoptions": 0}
    custody_raw = encode_json(custody)
    (ROOT / "CUSTODY.json").write_bytes(custody_raw)
    custody_pin = put_blob(custody_raw)
    result = {"schema": "P196_ORIGINAL37_ARCHIVE_RECOVERY_RESULT_V1",
        "status": "COMPLETE", "archive": archive_pin, "raw_tree": raw_tree,
        "inventory": inventory_pin, "custody": custody_pin,
        "members": len(rows), "unique_blobs": inventory["unique_blob_count"],
        "uncompressed_bytes": total, "original_run_id": o["run_id"],
        "recovery_run_id": int(os.environ["GITHUB_RUN_ID"]), "counts": dict(COUNTS)}
    (ROOT / "RESULT.json").write_bytes(encode_json(result))
    print("P196_ORIGINAL37_ARCHIVE_RECOVERY_RESULT " + json.dumps(result, sort_keys=True), flush=True)
if __name__ == "__main__":
    main()

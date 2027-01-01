#!/usr/bin/env python3
"""Restore exact original Gate5 members. No Lean or proof execution."""
import base64, hashlib, io, json, os, pathlib, stat, sys, urllib.parse, urllib.request, zipfile

MARK = "P196_ORIGINAL_OBJECT_RECOVERY_V1 "
def pin(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}
def emit(item):
    print(MARK + json.dumps(item, separators=(",", ":"), sort_keys=True), flush=True)
class SafeRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        if urllib.parse.urlsplit(newurl).scheme != "https":
            raise RuntimeError("non-HTTPS redirect")
        out = super().redirect_request(req, fp, code, msg, headers, newurl)
        if out is not None and urllib.parse.urlsplit(newurl).netloc != urllib.parse.urlsplit(req.full_url).netloc:
            out.remove_header("Authorization")
        return out
def main():
    request_path = pathlib.Path(sys.argv[1])
    request_raw = request_path.read_bytes()
    req = json.loads(request_raw)
    assert req["schema"] == "p196-root95-original-gate5-recovery-request-v1"
    assert req["repository"] == "taco-jpg/p196-algorithm"
    assert req["artifact"]["id"] == 17791409213
    assert len(req["members"]) == 6
    output = pathlib.Path(os.environ["RUNNER_TEMP"]) / "p196-root95-original-recovery"
    output.mkdir()
    url = "https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17791409213/zip"
    opener = urllib.request.build_opener(SafeRedirect())
    headers = {"Authorization": "Bearer " + os.environ["P196_RECOVERY_TOKEN"],
               "Accept": "application/vnd.github+json", "User-Agent": "p196-original-member-recovery",
               "X-GitHub-Api-Version": "2022-11-28"}
    bound = req["artifact"]["archive_pin"]["bytes"]
    chunks, total = [], 0
    with opener.open(urllib.request.Request(url, headers=headers), timeout=120) as response:
        while True:
            chunk = response.read(min(1024*1024, bound + 1 - total))
            if not chunk:
                break
            chunks.append(chunk)
            total += len(chunk)
            if total > bound:
                raise RuntimeError("archive size exceeds original exact bound")
    archive = b"".join(chunks)
    assert pin(archive) == req["artifact"]["archive_pin"], "original archive pin mismatch"
    selected, inventory = [], []
    with zipfile.ZipFile(io.BytesIO(archive)) as zipped:
        infos = zipped.infolist()
        names = [entry.filename for entry in infos]
        assert len(names) == len(set(names)), "duplicate archive member"
        by_name = {entry.filename: entry for entry in infos}
        for entry in infos:
            inventory.append({"member": entry.filename, "bytes": entry.file_size,
                "compressed_bytes": entry.compress_size, "crc32": entry.CRC,
                "mode": entry.external_attr >> 16, "directory": entry.is_dir()})
        for row in req["members"]:
            name, destination = row["member"], row["path"]
            parts = pathlib.PurePosixPath(destination).parts
            assert not destination.startswith("/") and all(v not in ("", ".", "..") for v in parts)
            entry = by_name[name]
            assert not entry.is_dir()
            assert not stat.S_ISLNK(entry.external_attr >> 16)
            assert entry.file_size == row["pin"]["bytes"]
            with zipped.open(entry) as stream:
                data = stream.read(row["pin"]["bytes"] + 1)
            assert pin(data) == row["pin"], "original member mismatch: " + name
            target = output.joinpath(*parts)
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
            selected.append({"member": name, "path": destination, "pin": pin(data)})
    inventory_raw = (json.dumps(inventory, indent=2, sort_keys=True) + "\n").encode()
    (output / "ORIGINAL_ARCHIVE_INVENTORY.json").write_bytes(inventory_raw)
    (output / "REQUEST.json").write_bytes(request_raw)
    program = pathlib.Path(__file__).read_bytes()
    assert pin(program) == req["program"], "restoration program pin"
    (output / "restore_original.py").write_bytes(program)
    receipt = {"schema": "p196-root95-original-gate5-recovery-result-v1",
        "status": "PASS_EXACT_ORIGINAL_ARCHIVE_AND_SIX_MEMBERS",
        "repository": req["repository"], "head": os.environ["GITHUB_SHA"],
        "run_id": int(os.environ["GITHUB_RUN_ID"]), "artifact": req["artifact"],
        "program": pin(program), "request": pin(request_raw),
        "complete_archive_inventory": pin(inventory_raw), "selected": selected,
        "lean_invocations": 0, "accepted_provider_builds": 0, "accepted_provider_replays": 0,
        "qualification": "Byte restoration only. Original acceptance is retained separately; this job establishes no new mathematical theorem."}
    (output / "RESULT.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    files = sorted(path for path in output.rglob("*") if path.is_file())
    emit({"kind": "begin", "repository": req["repository"], "head": os.environ["GITHUB_SHA"],
          "run_id": int(os.environ["GITHUB_RUN_ID"]), "file_count": len(files),
          "artifact_id": req["artifact"]["id"]})
    index, total_bytes = [], 0
    for path in files:
        relative, data = path.relative_to(output).as_posix(), path.read_bytes()
        data_pin = pin(data)
        encoded = base64.b64encode(data).decode("ascii")
        count = (len(encoded) + 49151) // 49152
        emit({"kind": "file", "path": relative, "pin": data_pin, "chunks": count})
        for number in range(count):
            emit({"kind": "chunk", "path": relative, "index": number,
                  "data": encoded[number*49152:(number+1)*49152]})
        emit({"kind": "file_end", "path": relative, "pin": data_pin, "chunks": count})
        index.append({"path": relative, "pin": data_pin})
        total_bytes += len(data)
    emit({"kind": "end", "file_count": len(files), "total_bytes": total_bytes, "files": index})
if __name__ == "__main__":
    main()

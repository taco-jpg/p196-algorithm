import base64, hashlib, io, json, os, pathlib, urllib.request, zipfile, zlib

REPO = "taco-jpg/p196-algorithm"
ORIGINAL_RUN = 53021627327
ORIGINAL_HEAD = "7ef6c9c8360672fd8058a93b540b408f06e7dc3a"
ARTIFACT = 18353680191
ZIP_BYTES = 15954500
ZIP_SHA256 = "ab255220be3fdf24c68e1fc6b01e626b9120036c5a40cf63276aad7622773d46"
assert os.environ["GITHUB_REPOSITORY"] == REPO
assert os.environ["GITHUB_EVENT_NAME"] == "push"
assert os.environ["GITHUB_REF"] == "refs/heads/main"
assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"
assert os.environ["GITHUB_RUN_NUMBER"] == "1"

class SafeRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        assert newurl.startswith("https://")
        nxt = super().redirect_request(req, fp, code, msg, headers, newurl)
        if nxt is not None:
            nxt.remove_header("Authorization")
        return nxt

def identity(raw):
    return {"git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
            "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}

def emit(path, raw):
    packed = zlib.compress(raw, 9)
    encoded = base64.b64encode(packed).decode("ascii")
    parts = [encoded[i:i+12000] for i in range(0, len(encoded), 12000)]
    print("P196_" + "CLOUD_FILE " + json.dumps(dict(path=path, **identity(raw),
          zlib_bytes=len(packed), zlib_sha256=hashlib.sha256(packed).hexdigest(),
          parts=len(parts)), separators=(",", ":")), flush=True)
    for i, part in enumerate(parts):
        print("P196_" + "CLOUD_CHUNK " + json.dumps({"path": path, "index": i, "data": part},
              separators=(",", ":")), flush=True)

request = urllib.request.Request(
    "https://api.github.com/repos/" + REPO + "/actions/artifacts/" + str(ARTIFACT) + "/zip",
    headers={"Authorization": "Bearer " + os.environ["GITHUB_TOKEN"],
             "Accept": "application/vnd.github+json", "User-Agent": "p196-guard19-evidence-recovery"})
opener = urllib.request.build_opener(SafeRedirect())
with opener.open(request, timeout=90) as response:
    archive = response.read(ZIP_BYTES + 1)
assert len(archive) == ZIP_BYTES
assert hashlib.sha256(archive).hexdigest() == ZIP_SHA256
rows, names, selected = [], set(), []
total = 0
with zipfile.ZipFile(io.BytesIO(archive)) as zipped:
    infos = [info for info in zipped.infolist() if not info.is_dir()]
    assert len(infos) <= 10000
    assert sum(info.file_size for info in infos) <= 256 * 1024 * 1024
    for info in infos:
        path = info.filename
        assert path and not path.startswith("/") and "\\" not in path
        assert all(part not in ("", ".", "..") for part in path.split("/"))
        assert path not in names
        names.add(path)
        assert info.file_size <= 32 * 1024 * 1024
        raw = zipped.read(info)
        assert len(raw) == info.file_size
        pin = identity(raw)
        include = not path.startswith("prior_object_carriers/")
        rows.append({"path": path, **pin, "emitted": include,
                     "scope": "original artifact bytes" if include else "copied prior carrier, identity retained"})
        total += len(raw)
        if include:
            if not path.endswith(".olean"):
                try:
                    raw.decode("utf-8")
                except UnicodeDecodeError as exc:
                    raise RuntimeError("Unexpected non-UTF8 artifact path: " + path) from exc
            selected.append((path, raw))
assert any(path.endswith("BATCH_RECEIPT.json") or path.endswith("CONTROLLER_FAILURE.json")
           for path, raw in selected)
packed_total = sum(len(zlib.compress(raw, 9)) for path, raw in selected)
report = {"schema": "P196_ORIGINAL_GUARD19_ARTIFACT_RECOVERY_V1",
          "original_run": ORIGINAL_RUN, "original_head": ORIGINAL_HEAD,
          "artifact_id": ARTIFACT, "artifact_zip_bytes": ZIP_BYTES,
          "artifact_zip_sha256": ZIP_SHA256,
          "recovery_run": int(os.environ["GITHUB_RUN_ID"]),
          "files": len(rows), "original_raw_bytes": total,
          "emitted_files": len(selected), "emitted_original_zlib_bytes": packed_total,
          "source_or_provider_or_audit_execution": 0, "original_run_retry": False,
          "omission": "Only prior_object_carriers bytes omitted; every omitted identity retained below.",
          "inventory": rows}
report_raw = (json.dumps(report, indent=2) + "\n").encode()
report_packed = len(zlib.compress(report_raw, 9))
assert packed_total + report_packed <= 4 * 1024 * 1024
for path, raw in selected:
    emit(path, raw)
emit("RECOVERY_REPORT.json", report_raw)
print("P196_RECOVERY_COMPLETE " + json.dumps(
      {"files": len(rows), "emitted": len(selected), "packed_bytes": packed_total + report_packed,
       "source_invocations": 0}, separators=(",", ":")), flush=True)

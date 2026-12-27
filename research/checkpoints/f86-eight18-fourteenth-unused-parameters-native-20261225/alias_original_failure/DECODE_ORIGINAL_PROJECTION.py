import base64, hashlib, json, re, zlib
from pathlib import Path

ROOT = Path(__file__).resolve().parent
context = json.loads((ROOT / "INTAKE_CONTEXT.json").read_text())
raw = (ROOT / "ORIGINAL_JOB_LOG.txt").read_bytes()
def identity(body):
    return {"bytes": len(body), "sha256": hashlib.sha256(body).hexdigest(),
            "git_blob_sha1": hashlib.sha1(b"blob " + str(len(body)).encode() + b"\0" + body).hexdigest()}
assert identity(raw) == context["raw_binding"]
assert context["original"]["attempt"] == 1
assert context["original"]["job_conclusion"] in {"success", "failure", "cancelled", "timed_out"}
records = []
for line in raw.decode("utf-8").splitlines():
    match = re.fullmatch(r"\ufeff?\d{4}-\d\d-\d\dT[^ ]+Z P196_EVIDENCE_JSON (.*)", line)
    if match:
        records.append(json.loads(match.group(1)))
assert all(r.get("kind") in {"file", "chunk", "complete"} for r in records)
done = [r for r in records if r["kind"] == "complete"]
if len(done) != 1 or not records or records[-1] != done[0]:
    failure = {"schema": 1, "status": "NO_COMPLETE_ORIGINAL_PROJECTION",
               "raw": identity(raw), "records": len(records), "complete_records": len(done),
               "native_acceptance": False, "original_provider_requests_by_decoder": 0,
               "qualification": "The raw original is preserved. No missing bytes or native result are reconstructed."}
    (ROOT / "PROJECTION_INCOMPLETE.json").write_text(json.dumps(failure, indent=2) + "\n")
    raise SystemExit("Complete original projection unavailable; retain raw custody and use only a separately reserved original artifact if needed.")
complete = done[0]
assert complete["scope"] == "POST_PRESERVATION_BYTE_PROJECTION"
assert complete["transport_complete"] is True
assert complete["native_acceptance_claimed"] is False
assert complete["recorded_job_status"] == context["original"]["job_conclusion"]
for key in ("native_proof_processes", "extractor_network_requests", "hosted_same_artifact_downloads",
            "original_provider_acquisition_requests"):
    assert complete[key] == 0, key
headers = [r for r in records if r["kind"] == "file"]
chunks = [r for r in records if r["kind"] == "chunk"]
expected = context["expected_projection_paths"]
assert len(expected) == len(set(expected))
assert len(complete["expected_paths"]) == len(expected)
assert set(complete["expected_paths"]) == set(expected)
assert len({r["path"] for r in headers}) == len(headers)
missing = complete["missing_files"]
assert all(r["reason"] == "absent_from_preserved_original" for r in missing)
assert len({r["path"] for r in missing}) == len(missing)
assert {r["path"] for r in headers} | {r["path"] for r in missing} == set(expected)
assert not ({r["path"] for r in headers} & {r["path"] for r in missing})
assert complete["all_expected_members_present"] == (not missing)
assert [{k: v for k, v in h.items() if k != "kind"} for h in headers] == complete["files"]
assert len(chunks) == sum(h["chunks"] for h in headers)
assert set(c["path"] for c in chunks) <= set(h["path"] for h in headers)
checks, bindings = [], []
total = 0
def check(name, actual, wanted):
    ok = actual == wanted
    checks.append({"name": name, "passed": ok, "actual": actual, "expected": wanted})
    if not ok:
        raise AssertionError(name)
for h in headers:
    rel = Path(h["path"])
    assert not rel.is_absolute() and all(p not in {"..", "."} for p in rel.parts)
    parts = [c for c in chunks if c["path"] == h["path"]]
    check("chunk count " + h["path"], len(parts), h["chunks"])
    check("chunk order " + h["path"], [c["index"] for c in parts], list(range(h["chunks"])))
    decoded, offset = [], 0
    for c in parts:
        body = base64.b64decode(c["base64"], validate=True)
        check("chunk canonical " + h["path"] + " " + str(c["index"]),
              base64.b64encode(body).decode("ascii"), c["base64"])
        check("chunk offset " + h["path"] + " " + str(c["index"]), c["offset"], offset)
        check("chunk bytes " + h["path"] + " " + str(c["index"]), len(body), c["bytes"])
        check("chunk SHA256 " + h["path"] + " " + str(c["index"]),
              hashlib.sha256(body).hexdigest(), c["sha256"])
        offset += len(body)
        decoded.append(body)
    body = b"".join(decoded)
    check("file bytes " + h["path"], len(body), h["bytes"])
    check("file SHA256 " + h["path"], hashlib.sha256(body).hexdigest(), h["sha256"])
    check("file CRC32 " + h["path"], f"{zlib.crc32(body) & 0xffffffff:08x}", h["crc32"])
    check("original ZIP mode " + h["path"], h["original_zip_mode"], 420)
    assert len(body) <= 16777216
    total += len(body)
    out = ROOT / "selected_originals" / rel
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_bytes(body)
    assert out.read_bytes() == body
    text_file = not h["path"].endswith(".olean")
    if text_file:
        body.decode("utf-8")
    bindings.append({**h, **identity(body), "saved_git_mode": "100644",
                     "local_file": str(out), "utf8_text": text_file})
assert total <= 16777216
report = {"schema": 1, "status": "COMPLETE_ORIGINAL_PROJECTION_BYTE_VERIFIED",
          "original": context["original"], "raw": identity(raw), "record_count": len(records),
          "file_count": len(headers), "chunk_count": len(chunks), "total_decoded_bytes": total,
          "expected_paths": len(expected), "genuine_missing_paths": missing,
          "bindings": bindings, "check_count": len(checks), "checks": checks, "failed": [],
          "complete": complete, "native_execution": 0, "original_provider_requests": 0,
          "native_acceptance": False}
(ROOT / "PROJECTION_COMPLETE.json").write_text(json.dumps(complete, indent=2) + "\n")
(ROOT / "PROJECTION_BYTE_CHECKS.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps({k: report[k] for k in ("status", "file_count", "chunk_count", "total_decoded_bytes",
                                        "expected_paths", "genuine_missing_paths", "check_count",
                                        "native_acceptance")}))


"""Recover only two exact original A6 UTF-8 JSON ledger records."""
from __future__ import annotations
import hashlib, io, json, os, struct, urllib.error, urllib.parse, urllib.request, zipfile
from pathlib import Path

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/2fda-original-a6-ledger-recovery01"
ARTIFACT = 17788453198
ARCHIVE_SHA256 = "a7431d38d9f5f0aebbcb41a44ada8553a16804954890d4e4ab02ab96664376a1"
ARCHIVE_BYTES = 22153212
MEMBERS = (
    {"name": "kernel-replay-ok.json", "raw_bytes": 780069, "compressed_bytes": 303543, "sha256": "5bfeef6ca0a1637578a6caf939224301fd450e5e626313f63ac3121ccde78d09"},
    {"name": "native_replay_ledger_binding.json", "raw_bytes": 384, "compressed_bytes": 274, "sha256": "2282659c4ea2c7ca21fb07786578bb902efb135052998daccf70fa40b873e758"},
)
LIMIT = 128 * 1024 * 1024
OUT = Path("reports/research/TwoFdaOriginalA6LedgerRecovery01")
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def sha(data):
    return hashlib.sha256(data).hexdigest()

def fetch_archive():
    url = f"https://api.github.com/repos/{REPO}/actions/artifacts/{ARTIFACT}/zip"
    request = urllib.request.Request(url, headers={"Authorization": "Bearer " + os.environ["GH_TOKEN"], "Accept": "application/vnd.github+json", "User-Agent": "p196-original-object-recovery"})
    opener = urllib.request.build_opener(NoRedirect())
    try:
        response = opener.open(request, timeout=45)
    except urllib.error.HTTPError as exc:
        if exc.code not in (301, 302, 303, 307, 308):
            raise RuntimeError("artifact API status " + str(exc.code)) from None
        location = exc.headers.get("Location", "")
        exc.close()
        parsed = urllib.parse.urlparse(location)
        host = (parsed.hostname or "").lower()
        allowed = host.endswith(".blob.core.windows.net") or host.endswith(".githubusercontent.com") or host == "github.com"
        if parsed.scheme != "https" or parsed.username or parsed.password or not allowed:
            raise RuntimeError("unsupported artifact storage redirect") from None
        # The API credential is deliberately absent from the storage request.
        response = opener.open(urllib.request.Request(location, headers={"User-Agent": "p196-original-object-recovery"}), timeout=45)
    chunks, total = [], 0
    with response:
        while True:
            block = response.read(1024 * 1024)
            if not block:
                break
            total += len(block)
            if total > LIMIT:
                raise RuntimeError("archive transport limit exceeded")
            chunks.append(block)
    data = b"".join(chunks)
    if len(data) != ARCHIVE_BYTES or sha(data) != ARCHIVE_SHA256:
        raise RuntimeError("original archive identity mismatch")
    return data

def reject_nonfinite(value):
    raise ValueError("non-finite JSON constant")

def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("duplicate JSON object key")
        result[key] = value
    return result

def recover(data):
    if len(data) != ARCHIVE_BYTES or sha(data) != ARCHIVE_SHA256:
        raise RuntimeError("original archive identity mismatch")
    outputs, records = {}, []
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        entries = archive.infolist()
        if len(entries) > 10000:
            raise RuntimeError("archive entry limit")
        names = [entry.filename for entry in entries]
        if len(set(names)) != len(names):
            raise RuntimeError("duplicate archive member names")
        for spec in MEMBERS:
            matches = [entry for entry in entries if entry.filename == spec["name"]]
            if len(matches) != 1:
                raise RuntimeError("expected exactly one selected metadata member")
            target = matches[0]
            if target.is_dir() or target.flag_bits & 1 or target.compress_type != 8:
                raise RuntimeError("unsupported metadata member")
            if target.file_size != spec["raw_bytes"] or target.compress_size != spec["compressed_bytes"]:
                raise RuntimeError("metadata member size mismatch")
            off = target.header_offset
            if off < 0 or off + 30 > len(data) or data[off:off+4] != b"PK\x03\x04":
                raise RuntimeError("invalid local member header")
            flags, method = struct.unpack_from("<HH", data, off+6)
            name_len, extra_len = struct.unpack_from("<HH", data, off+26)
            name_start = off + 30
            start = name_start + name_len + extra_len
            end = start + target.compress_size
            if flags != target.flag_bits or method != target.compress_type or data[name_start:name_start+name_len] != target.filename.encode("utf-8") or end > len(data):
                raise RuntimeError("local-central metadata binding mismatch")
            # Only these two exact metadata records are decompressed; no object member is opened.
            with archive.open(target, "r") as member:
                raw = member.read(spec["raw_bytes"] + 1)
            if len(raw) != spec["raw_bytes"] or sha(raw) != spec["sha256"]:
                raise RuntimeError("original metadata identity mismatch")
            text = raw.decode("utf-8", errors="strict")
            value = json.loads(text, object_pairs_hook=unique_object, parse_constant=reject_nonfinite)
            outputs[spec["name"]] = raw
            records.append({"name": spec["name"], "sha256": sha(raw), "raw_bytes": len(raw), "compressed_bytes": target.compress_size, "compressed_sha256": sha(data[start:end]), "method": method, "crc32": target.CRC, "local_offset": off, "compressed_start": start, "compressed_end": end, "utf8_strict": True, "json_valid": True, "json_root_type": type(value).__name__, "original_bytes_preserved": True})
    if len(outputs) != 2 or sum(len(raw) for raw in outputs.values()) != 780453:
        raise RuntimeError("metadata aggregate mismatch")
    receipt = {
        "schema": "P196_ORIGINAL_A6_LEDGER_METADATA_RECOVERY_V1",
        "status": "ORIGINAL_UTF8_JSON_METADATA_PRESERVED",
        "original_artifact": {"id": ARTIFACT, "archive_sha256": ARCHIVE_SHA256, "archive_bytes": len(data)},
        "original_verification": {"blob": "278e379c88e4cd90ccd711a3ec673096b3b4bdd3", "sha256": "b0d7eb17c7a4ec0ab2b81cf290c934ccad78d5034703c3799f5c6962500c7b81", "bytes": 776812},
        "members": records,
        "metadata_raw_bytes": 780453,
        "execution": {"raw_metadata_members_decoded": 2, "raw_binary_members_decoded": 0, "proof_invocations": 0, "census_invocations": 0},
        "admitted": False, "actual196_resolved": False
    }
    return outputs, receipt

def main():
    if not __debug__ or os.environ.get("GITHUB_REPOSITORY") != REPO or os.environ.get("GITHUB_REF_NAME") != BRANCH or os.environ.get("GITHUB_RUN_ATTEMPT") != "1" or os.environ.get("GITHUB_EVENT_NAME") != "push":
        raise RuntimeError("wrong run identity")
    run = os.environ.get("GITHUB_RUN_ID", "")
    source = os.environ.get("GITHUB_SHA", "")
    if not run.isdecimal() or int(run) <= 0 or len(source) != 40 or any(c not in "0123456789abcdef" for c in source):
        raise RuntimeError("invalid run/source identity")
    outputs, receipt = recover(fetch_archive())
    receipt["recovery_run"] = {"repository": REPO, "branch": BRANCH, "source_commit": source, "run_id": int(run), "attempt": 1}
    destination = OUT / (run + "_1")
    destination.mkdir(parents=True, exist_ok=False)
    for name, raw in outputs.items():
        (destination/name).write_bytes(raw)
    receipt_raw = (json.dumps(receipt, indent=2) + "\n").encode("utf-8")
    (destination/"original-ledger-recovery-receipt.json").write_bytes(receipt_raw)
    print(json.dumps({"status": "ORIGINAL_UTF8_JSON_METADATA_PRESERVED", "metadata_members": 2, "metadata_raw_bytes": 780453, "raw_binary_decodes": 0, "proof_invocations": 0}))
if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        # Do not disclose signed storage URLs or authentication headers through tracebacks.
        print(json.dumps({"status": "RECOVERY_FAILED", "error_type": type(exc).__name__}))
        raise SystemExit(1)

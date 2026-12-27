"""Copy one original compressed A6 proof-object record without decoding any proof."""
from __future__ import annotations
import base64, hashlib, io, json, os, struct, urllib.error, urllib.parse, urllib.request, zipfile
from pathlib import Path

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/2fda-original-a6-object-recovery01"
ARTIFACT = 17788453198
ARCHIVE_SHA256 = "a7431d38d9f5f0aebbcb41a44ada8553a16804954890d4e4ab02ab96664376a1"
MODULE = "P196.Direct196Overflow.AFirstHitReducedCoverage"
SUFFIX = MODULE.replace(".", "/") + ".olean"
OBJECT_SHA256 = "dcad3d1d050e24e807446fb82105d393da2a0b3b3c315069069e04fdb792ebc7"
SOURCE = {"blob": "3abf5717848731b095a80a6dbce7b8c4a6a16012", "sha256": "7ab338110d0d4903709eb206adc1488f64dd21fafff2dfb7c4fd5eb529104c4d", "bytes": 2174}
LIMIT = 128 * 1024 * 1024
OUT = Path("reports/research/TwoFdaOriginalA6ObjectRecovery01")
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
    if sha(data) != ARCHIVE_SHA256:
        raise RuntimeError("original archive SHA256 mismatch")
    return data

def recover(data):
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        entries = archive.infolist()
        if len(entries) > 10000:
            raise RuntimeError("archive entry limit")
        names = [entry.filename for entry in entries]
        if len(set(names)) != len(names):
            raise RuntimeError("duplicate archive member names")
        matches = [entry for entry in entries if entry.filename == SUFFIX or entry.filename.endswith("/" + SUFFIX)]
        if len(matches) != 1:
            raise RuntimeError("expected exactly one original object member")
        target = matches[0]
        if target.is_dir() or target.flag_bits & 1 or target.compress_type not in (0, 8):
            raise RuntimeError("unsupported object member")
        if not (0 < target.file_size <= 64 * 1024 * 1024 and 0 < target.compress_size <= 2 * 1024 * 1024):
            raise RuntimeError("object record size limit")
        off = target.header_offset
        if off < 0 or off + 30 > len(data) or data[off:off+4] != b"PK\x03\x04":
            raise RuntimeError("invalid local member header")
        method = struct.unpack_from("<H", data, off+8)[0]
        name_len, extra_len = struct.unpack_from("<HH", data, off+26)
        name_start = off + 30
        start = name_start + name_len + extra_len
        end = start + target.compress_size
        if method != target.compress_type or data[name_start:name_start+name_len] != target.filename.encode("utf-8") or end > len(data):
            raise RuntimeError("local-central member binding mismatch")
        compressed = data[start:end]
        # No archive.read, extract, decompression, Lean invocation, or old-object hydration.
        packet = {
            "schema": "P196_ORIGINAL_A6_COMPRESSED_OBJECT_TRANSPORT_V1",
            "status": "ORIGINAL_COMPRESSED_RECORD_COPIED_RAW_DECODE_PENDING",
            "module": MODULE, "source": SOURCE,
            "original_artifact": {"id": ARTIFACT, "archive_sha256": ARCHIVE_SHA256, "archive_bytes": len(data)},
            "original_runtime_recovery": {"blob": "71c2c8684acbfa2e16867d96ba2c994db6a24ded", "sha256": "e02653157ed2c928eb881fc9fcf287ee0c37bb9a14555c8279a52a322af12032", "bytes": 41568},
            "member": {"name": target.filename, "local_offset": off, "compressed_start": start, "compressed_end": end, "method": method, "crc32": target.CRC, "raw_bytes": target.file_size, "expected_object_sha256": OBJECT_SHA256},
            "compressed": {"sha256": sha(compressed), "bytes": len(compressed), "encoding": "base64-original-zip-member", "data": base64.b64encode(compressed).decode("ascii")},
            "execution": {"raw_members_decoded": 0, "proof_invocations": 0, "census_invocations": 0},
            "admitted": False, "actual196_resolved": False
        }
        index = {"schema": "P196_ORIGINAL_A6_ARCHIVE_INDEX_V1", "artifact_id": ARTIFACT, "archive_sha256": ARCHIVE_SHA256, "archive_bytes": len(data), "members": [{"name": e.filename, "compressed_bytes": e.compress_size, "raw_bytes": e.file_size, "method": e.compress_type, "selected": e is target} for e in entries], "selected": target.filename, "raw_members_decoded": 0}
        return packet, index

def main():
    if not __debug__ or os.environ.get("GITHUB_REPOSITORY") != REPO or os.environ.get("GITHUB_REF_NAME") != BRANCH or os.environ.get("GITHUB_RUN_ATTEMPT") != "1":
        raise RuntimeError("wrong run identity")
    run = os.environ.get("GITHUB_RUN_ID", "")
    if not run.isdecimal():
        raise RuntimeError("invalid run ID")
    packet, index = recover(fetch_archive())
    destination = OUT / (run + "_1")
    destination.mkdir(parents=True, exist_ok=False)
    for name, value in (("original-compressed-object.json", packet), ("archive-index.json", index)):
        raw = (json.dumps(value, indent=2) + "\n").encode("utf-8")
        (destination/name).write_bytes(raw)
    print(json.dumps({"status": "ORIGINAL_COMPRESSED_RECORD_PRESERVED", "module": MODULE, "compressed_bytes": packet["compressed"]["bytes"], "raw_bytes": packet["member"]["raw_bytes"], "raw_decodes": 0, "proof_invocations": 0}))
if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        # Do not disclose signed storage URLs or authentication headers through tracebacks.
        print(json.dumps({"status": "RECOVERY_FAILED", "error_type": type(exc).__name__}))
        raise SystemExit(1)

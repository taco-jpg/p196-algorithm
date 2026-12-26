#!/usr/bin/env python3
"""Fixed original-artifact range reader. No proof, compiler, replay, or whole-ZIP download."""
import argparse, base64, gzip, hashlib, io, json, os, resource, struct, time
import urllib.error, urllib.parse, urllib.request, zlib
from pathlib import Path

OBJECT_LIMIT = 32 * 1024 * 1024
TEXT_LIMIT = 8 * 1024 * 1024
ARCHIVE_SIZE = 138669746
ARTIFACT_ID = 17900853374
ORIGINAL_RUN = 51919458157
ORIGINAL_HEAD = "beda767aae425d8a0dfb0f0b464b55de9ab6e6c4"
ARCHIVE_DIGEST = "sha256:0f0d32dd06543b0645167d04d2504dfbb0bc58e148594e95d257a13118c78689"
REPOSITORY = "taco-jpg/p196-algorithm"

class BoundError(Exception):
    pass

def need(test, message):
    if not test:
        raise BoundError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def write_json(path, value):
    raw = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()
    need(len(raw) <= TEXT_LIMIT, "Metadata output exceeds unchanged text bound")
    temp = path.with_suffix(path.suffix + ".tmp")
    with temp.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    temp.replace(path)
    return {"sha256": sha(raw), "bytes": len(raw)}

def checked_json(path, expected=None):
    raw = path.read_bytes()
    need(len(raw) <= TEXT_LIMIT, "Metadata input exceeds unchanged text bound")
    if expected:
        need(sha(raw) == expected["sha256"] and len(raw) == expected["bytes"], "Metadata input identity mismatch")
    return json.loads(raw)

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

class Reader:
    def __init__(self, plan, output):
        self.plan, self.output = plan, output
        self.requests, self.etag, self.url = [], None, None
        self.opener = urllib.request.build_opener(NoRedirect())
        self.started = time.monotonic()
        self.object_acquisitions = 0
        self.object_decodes = 0

    def api(self, suffix, redirect=False):
        token = os.environ.get("GITHUB_TOKEN")
        need(bool(token), "Missing authorized repository token")
        req = urllib.request.Request("https://api.github.com/repos/" + REPOSITORY + suffix,
            headers={"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
                     "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "p196-fixed-original-artifact-reader"})
        try:
            response = self.opener.open(req, timeout=30)
        except urllib.error.HTTPError as exc:
            if redirect and exc.code == 302:
                location = exc.headers.get("Location", "")
                exc.close()
                u = urllib.parse.urlsplit(location)
                host = (u.hostname or "").lower()
                need(u.scheme == "https" and not u.username and not u.password and
                     (host.endswith(".blob.core.windows.net") or host.endswith(".amazonaws.com") or
                      host.endswith(".actions.githubusercontent.com")), "Unsupported artifact storage redirect")
                return location
            exc.close()
            raise BoundError("Authorized artifact API request failed")
        with response:
            need(not redirect and response.status == 200, "Unexpected artifact API response")
            raw = response.read(1024 * 1024 + 1)
            need(len(raw) <= 1024 * 1024, "Artifact API metadata too large")
            return json.loads(raw)

    def bind_archive(self):
        a = self.api("/actions/artifacts/" + str(ARTIFACT_ID))
        w = a.get("workflow_run", {})
        need(a["id"] == ARTIFACT_ID and a["size_in_bytes"] == ARCHIVE_SIZE and
             a["digest"] == ARCHIVE_DIGEST and not a["expired"] and
             w["id"] == ORIGINAL_RUN and w["head_sha"] == ORIGINAL_HEAD, "Original artifact identity mismatch")
        write_json(self.output / "ARTIFACT_METADATA.json", a)
        self.url = self.api("/actions/artifacts/" + str(ARTIFACT_ID) + "/zip", redirect=True)

    def read_range(self, start, length, kind):
        need(isinstance(start, int) and isinstance(length, int) and start >= 0 and length > 0 and
             start + length <= ARCHIVE_SIZE, "Invalid bounded archive range")
        need(length <= OBJECT_LIMIT + 1024 * 1024, "Range exceeds unchanged object transport bound")
        need(len(self.requests) < 40 and time.monotonic() - self.started < 1200, "One-acquisition transport budget exhausted")
        row = {"ordinal": len(self.requests), "start": start, "bytes": length, "kind": kind, "status": "ENTERED_ONCE"}
        self.requests.append(row)
        write_json(self.output / "RANGE_LEDGER.json", self.requests)
        headers = {"Range": "bytes=" + str(start) + "-" + str(start + length - 1), "Accept-Encoding": "identity"}
        if self.etag is not None:
            headers["If-Match"] = self.etag
        try:
            response = self.opener.open(urllib.request.Request(self.url, headers=headers), timeout=30)
        except urllib.error.HTTPError as exc:
            exc.close()
            raise BoundError("Original archive range request failed; no automatic retry")
        with response:
            need(response.status == 206, "Range server did not return 206; body was not read")
            need(response.headers.get("Content-Range") == "bytes " + str(start) + "-" + str(start + length - 1) + "/" + str(ARCHIVE_SIZE),
                 "Content-Range mismatch; body was not read")
            need(response.headers.get("Content-Length") == str(length), "Range Content-Length mismatch; body was not read")
            need(response.headers.get("Content-Encoding", "identity") == "identity", "Unexpected range content encoding")
            etag = response.headers.get("ETag")
            need(bool(etag) and not etag.startswith("W/"), "Missing immutable storage ETag")
            if self.etag is None:
                self.etag = etag
            need(etag == self.etag, "Archive changed between ranges")
            raw = response.read(length + 1)
            if kind in ("EOCD_METADATA", "ZIP64_LOCATOR_METADATA", "ZIP64_EOCD_METADATA", "CENTRAL_DIRECTORY_METADATA_ONLY"):
                # Preserve the first metadata response before length checks or directory parsing.
                need(len(raw) <= TEXT_LIMIT + 1, "Returned metadata exceeds bounded first-response storage")
                chunks = []
                for part, offset in enumerate(range(0, len(raw), 4 * 1024 * 1024)):
                    chunk = raw[offset:offset + 4 * 1024 * 1024]
                    name = "RANGE_" + str(row["ordinal"]).zfill(2) + "_PART_" + str(part).zfill(2) + ".json"
                    identity = write_json(self.output / name, {
                        "schema": "p196-original-directory-first-range-chunk-v1",
                        "range_ordinal": row["ordinal"], "kind": kind, "archive_start": start + offset,
                        "part": part, "raw_sha256": sha(chunk), "raw_bytes": len(chunk),
                        "encoding": "base64", "data": base64.b64encode(chunk).decode("ascii")})
                    chunks.append({"path": name, **identity, "raw_sha256": sha(chunk), "raw_bytes": len(chunk)})
                row.update(status="BODY_RETURNED_PRESERVED_BEFORE_DIRECTORY_VALIDATION",
                           returned_sha256=sha(raw), returned_bytes=len(raw), metadata_chunks=chunks)
                write_json(self.output / "RANGE_LEDGER.json", self.requests)
            need(len(raw) == length, "Truncated or oversized range; no automatic retry")
        row.update(status="RETURNED", sha256=sha(raw))
        write_json(self.output / "RANGE_LEDGER.json", self.requests)
        return raw

    def directory(self):
        tail = self.read_range(ARCHIVE_SIZE - 22, 22, "EOCD_METADATA")
        sig, disk, cd_disk, count_disk, count, size, offset, comment = struct.unpack("<4s4H2LH", tail)
        need(sig == b"PK\x05\x06" and disk == cd_disk == 0 and comment == 0, "Unsupported EOCD or ZIP comment")
        if count == 65535 or size == 0xffffffff or offset == 0xffffffff:
            loc = self.read_range(ARCHIVE_SIZE - 42, 20, "ZIP64_LOCATOR_METADATA")
            lsig, ldisk, loffset, ldisks = struct.unpack("<4sLQL", loc)
            need(lsig == b"PK\x06\x07" and ldisk == 0 and ldisks == 1 and 0 <= loffset < ARCHIVE_SIZE - 42, "Invalid ZIP64 locator")
            z64 = self.read_range(loffset, 56, "ZIP64_EOCD_METADATA")
            zsig, zsize, made, required, zdisk, zcdisk, count_disk, count, size, offset = struct.unpack("<4sQ2H2L4Q", z64)
            need(zsig == b"PK\x06\x06" and zsize == 44 and zdisk == zcdisk == 0, "Unsupported ZIP64 EOCD")
            directory_end_limit = loffset
        else:
            directory_end_limit = ARCHIVE_SIZE - 22
        need(count == count_disk and 0 < count <= 10000 and 0 < size <= TEXT_LIMIT and
             offset + size == directory_end_limit, "Central directory bounds mismatch")
        cd = self.read_range(offset, size, "CENTRAL_DIRECTORY_METADATA_ONLY")
        entries, at = {}, 0
        for unused in range(count):
            need(at + 46 <= len(cd), "Truncated central directory")
            f = struct.unpack_from("<4s6H3L5H2L", cd, at)
            sig, made, required, flags, method, tm, dt, crc, compressed, expanded, nl, xl, cl, disk, ia, ea, local = f
            need(sig == b"PK\x01\x02" and at + 46 + nl + xl + cl <= len(cd), "Invalid central entry")
            name_bytes = cd[at + 46:at + 46 + nl]
            name = name_bytes.decode("utf-8" if flags & 2048 else "cp437")
            extra = cd[at + 46 + nl:at + 46 + nl + xl]
            if expanded == 0xffffffff or compressed == 0xffffffff or local == 0xffffffff or disk == 65535:
                p, zextra = 0, None
                while p + 4 <= len(extra):
                    tag, length = struct.unpack_from("<HH", extra, p)
                    need(p + 4 + length <= len(extra), "Invalid ZIP extra field")
                    if tag == 1:
                        need(zextra is None, "Duplicate ZIP64 field")
                        zextra = extra[p + 4:p + 4 + length]
                    p += 4 + length
                need(zextra is not None, "Missing ZIP64 values")
                q = 0
                values = [expanded, compressed, local]
                for i in range(3):
                    if values[i] == 0xffffffff:
                        need(q + 8 <= len(zextra), "Truncated ZIP64 value")
                        values[i] = struct.unpack_from("<Q", zextra, q)[0]
                        q += 8
                expanded, compressed, local = values
                if disk == 65535:
                    need(q + 4 <= len(zextra), "Truncated ZIP64 disk")
                    disk = struct.unpack_from("<L", zextra, q)[0]
            need(name not in entries and disk == 0 and 0 <= local < offset, "Duplicate name, split ZIP, or invalid local offset")
            entries[name] = {"name": name, "flags": flags, "method": method, "crc32": crc,
                             "compressed_bytes": compressed, "object_bytes": expanded, "local_offset": local,
                             "name_hex": name_bytes.hex()}
            at += 46 + nl + xl + cl
        need(at == len(cd), "Extra central directory bytes")
        offsets = sorted(e["local_offset"] for e in entries.values())
        need(len(offsets) == len(set(offsets)), "Duplicate local ZIP offsets")
        selected = []
        for expected in self.plan["objects"]:
            need(expected["member"] in entries, "Exact selected member missing")
            entry = dict(entries[expected["member"]])
            need(entry["method"] in (0, 8) and not (entry["flags"] & (1 | 64 | 8192)) and
                 0 < entry["object_bytes"] <= OBJECT_LIMIT and 0 < entry["compressed_bytes"] <= OBJECT_LIMIT + 1024 * 1024,
                 "Selected member encoding or original object bound invalid")
            pos = offsets.index(entry["local_offset"])
            entry["next_local_or_directory"] = offsets[pos + 1] if pos + 1 < len(offsets) else offset
            entry["expected_object_sha256"] = expected["object_sha256"]
            entry["module"] = expected["module"]
            selected.append(entry)
        receipt = {"schema": "p196-original-artifact-directory-v1", "status": "DIRECTORY_ONLY_NO_OBJECT_ACQUISITION",
                   "artifact_id": ARTIFACT_ID, "original_run": ORIGINAL_RUN, "original_head": ORIGINAL_HEAD,
                   "archive_bytes": ARCHIVE_SIZE, "archive_digest_authenticated_metadata_only": ARCHIVE_DIGEST,
                   "whole_archive_hashed": False, "central_directory_sha256": sha(cd), "central_directory_bytes": len(cd),
                   "central_directory_offset": offset, "central_directory_chunks": self.requests[-1]["metadata_chunks"],
                   "entry_count": count, "selected": selected,
                   "new_object_acquisitions": 0, "old_object_acquisitions": 0, "object_decodes": 0}
        write_json(self.output / "DIRECTORY_RECEIPT.json", receipt)
        return receipt

    def objects(self, receipt):
        need(receipt["artifact_id"] == ARTIFACT_ID and receipt["original_run"] == ORIGINAL_RUN and
             receipt["original_head"] == ORIGINAL_HEAD and receipt["archive_bytes"] == ARCHIVE_SIZE and
             receipt["whole_archive_hashed"] is False and len(receipt["selected"]) == 9, "Bound directory receipt mismatch")
        selected, prepared = receipt["selected"], []
        for expected, entry in zip(self.plan["objects"], selected):
            need(entry["name"] == expected["member"] and entry["module"] == expected["module"] and
                 entry["expected_object_sha256"] == expected["object_sha256"] and
                 expected["object_bytes"] == entry["object_bytes"] and expected["crc32"] == entry["crc32"] and
                 isinstance(expected["object_bytes"], int) and
                 0 < expected["object_bytes"] <= OBJECT_LIMIT, "Exact original object size/identity remains unbound")
            header = self.read_range(entry["local_offset"], 30, "SELECTED_NEW_LOCAL_HEADER")
            sig, required, flags, method, tm, dt, crc, compressed, expanded, nl, xl = struct.unpack("<4s5H3L2H", header)
            need(sig == b"PK\x03\x04" and flags == entry["flags"] and method == entry["method"], "Selected local header mismatch")
            need(nl > 0 and nl + xl <= 65535, "Selected local name/extra bound")
            name_extra = self.read_range(entry["local_offset"] + 30, nl + xl, "SELECTED_NEW_NAME_AND_EXTRA")
            need(name_extra[:nl].hex() == entry["name_hex"], "Selected local filename mismatch")
            if flags & 8:
                need(crc in (0, entry["crc32"]) and compressed in (0, 0xffffffff, entry["compressed_bytes"]) and
                     expanded in (0, 0xffffffff, entry["object_bytes"]), "Local descriptor placeholders mismatch")
            else:
                need(crc == entry["crc32"] and compressed in (0xffffffff, entry["compressed_bytes"]) and
                     expanded in (0xffffffff, entry["object_bytes"]), "Local exact sizes/CRC mismatch")
            start = entry["local_offset"] + 30 + nl + xl
            need(start + entry["compressed_bytes"] <= entry["next_local_or_directory"], "Selected range overlaps another member")
            prepared.append((expected, entry, start))
        for ordinal, (expected, entry, start) in enumerate(prepared):
            self.object_acquisitions += 1
            need(self.object_acquisitions <= 9, "New-object acquisition budget exceeded")
            payload = self.read_range(start, entry["compressed_bytes"], "SELECTED_NEW_OBJECT_" + str(ordinal))
            if entry["method"] == 8:
                decoder = zlib.decompressobj(-15)
                data = decoder.decompress(payload, entry["object_bytes"] + 1)
                self.object_decodes += 1
                need(decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail, "Deflate stream does not end exactly")
            else:
                data = payload
            need(len(data) == entry["object_bytes"] and zlib.crc32(data) & 0xffffffff == entry["crc32"] and
                 sha(data) == expected["object_sha256"], "Original object length/CRC/SHA256 mismatch")
            buf = io.BytesIO()
            with gzip.GzipFile(filename="", mode="wb", fileobj=buf, mtime=0, compresslevel=9) as stream:
                stream.write(data)
            gz = buf.getvalue()
            need(len(gz) <= OBJECT_LIMIT + 1024 * 1024, "New object carrier exceeds unchanged compression bound")
            carrier = b"".join(base64.b64encode(gz[i:i + 49152]) + b"\n" for i in range(0, len(gz), 49152))
            name = "object-" + str(ordinal).zfill(2) + ".olean.gz.b64"
            (self.output / name).write_bytes(carrier)
            record = {"status": "ORIGINAL_NEW_OBJECT_BYTES_VERIFIED", "module": expected["module"], "member": expected["member"],
                      "artifact_id": ARTIFACT_ID, "original_run": ORIGINAL_RUN, "original_head": ORIGINAL_HEAD,
                      "original_target": expected["original_target"], "object_sha256": sha(data), "object_bytes": len(data),
                      "original_zip_crc32": entry["crc32"], "original_zip_compressed_sha256": sha(payload),
                      "original_zip_compressed_bytes": len(payload), "range_start": start,
                      "encoding": "gzip-mtime0-base64-lines", "compression_level": 9,
                      "gzip_sha256": sha(gz), "gzip_bytes": len(gz),
                      "base64_sha256": sha(carrier), "base64_bytes": len(carrier), "carrier": name,
                      "original_acquisitions": 1, "old_object_acquisitions": 0, "proof_execution": False}
            write_json(self.output / ("OBJECT_" + str(ordinal).zfill(2) + ".json"), record)
            print(json.dumps({"completed_original_object": ordinal, "sha256": sha(data), "bytes": len(data)}), flush=True)
            del data, payload, gz, carrier

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--phase", choices=["directory", "objects"], required=True)
    parser.add_argument("--plan", required=True)
    parser.add_argument("--output", required=True)
    parser.add_argument("--directory")
    args = parser.parse_args()
    resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))
    resource.setrlimit(resource.RLIMIT_AS, (8589934592, 8589934592))
    os.environ["LEAN_NUM_THREADS"] = "1"
    need(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Original transport attempt only")
    plan = checked_json(Path(args.plan))
    need(plan["artifact_id"] == ARTIFACT_ID and plan["original_run"] == ORIGINAL_RUN and plan["original_head"] == ORIGINAL_HEAD and
         plan["archive_bytes"] == ARCHIVE_SIZE and plan["archive_digest_authenticated_metadata_only"] == ARCHIVE_DIGEST and
         len(plan["objects"]) == 9 and len({x["member"] for x in plan["objects"]}) == 9, "Fixed transport plan mismatch")
    need(plan["phase"] == args.phase, "Transport phase mismatch")
    out = Path(args.output)
    need(not out.exists(), "Output already exists; no repeat acquisition")
    out.mkdir(parents=True)
    reader = Reader(plan, out)
    write_json(out / "TRANSPORT_INTENT.json", {"phase": args.phase, "artifact_id": ARTIFACT_ID, "original_run": ORIGINAL_RUN,
               "original_head": ORIGINAL_HEAD, "body_entered_once": True, "old_object_acquisitions": 0,
               "plan_sha256": sha(Path(args.plan).read_bytes()), "reader_sha256": sha(Path(__file__).read_bytes())})
    try:
        reader.bind_archive()
        if args.phase == "directory":
            need(plan["object_acquisition_budget"] == 0, "Directory phase cannot acquire objects")
            reader.directory()
        else:
            need(plan["object_acquisition_budget"] == 9 and args.directory and plan["directory_receipt"], "Object phase not bound")
            directory = checked_json(Path(args.directory), plan["directory_receipt"])
            reader.objects(directory)
        result = {"status": "COMPLETE", "phase": args.phase, "new_object_acquisitions": reader.object_acquisitions,
                  "new_object_zip_decodes": reader.object_decodes, "old_object_acquisitions": 0, "whole_archive_hashed": False,
                  "range_requests": len(reader.requests), "proof_execution": False}
        write_json(out / "TRANSPORT_RESULT.json", result)
        print(json.dumps(result), flush=True)
    except BaseException as exc:
        result = {"status": "FAILED_PRESERVE_ALL_COMPLETED_OUTPUTS_NO_RETRY", "phase": args.phase,
                  "error_type": type(exc).__name__, "reason": str(exc) if isinstance(exc, BoundError) else "Transport exception; credentials withheld",
                  "new_object_acquisitions": reader.object_acquisitions, "new_object_zip_decodes": reader.object_decodes,
                  "old_object_acquisitions": 0, "proof_execution": False}
        write_json(out / "TRANSPORT_RESULT.json", result)
        print(json.dumps(result), flush=True)
        raise SystemExit(1)

if __name__ == "__main__":
    main()

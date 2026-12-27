#!/usr/bin/env python3
"""Resume historical239 leaf copying from authenticated failed Copy337 custody."""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import signal
import stat
import struct
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile
import zlib

class Rejected(RuntimeError):
    pass

def require(condition, message):
    if not condition:
        raise Rejected(message)

def no_duplicates(pairs):
    value = {}
    for key, item in pairs:
        require(key not in value, "Duplicate JSON key")
        value[key] = item
    return value

def parse_json(raw):
    return json.loads(raw.decode("utf-8"), object_pairs_hook=no_duplicates,
                      parse_constant=lambda _: (_ for _ in ()).throw(Rejected("Nonfinite JSON")))

def json_bytes(value):
    return (json.dumps(value, sort_keys=True, indent=2, ensure_ascii=True) + "\n").encode("utf-8")

def safe_relative(value, directory=False):
    require(isinstance(value, str) and value and len(value.encode("utf-8")) <= 2048,
            "Invalid member name length")
    require("\\" not in value and ":" not in value and not value.startswith("/"),
            "Absolute or redirected member name")
    require(all(ord(c) >= 32 and ord(c) != 127 for c in value), "Control in member name")
    trimmed = value[:-1] if directory and value.endswith("/") else value
    parts = trimmed.split("/")
    require(all(p and p not in (".", "..") for p in parts), "Unsafe member path component")
    require(PurePosixPath(trimmed).as_posix() == trimmed, "Noncanonical member path")
    return trimmed

def git_digest(size):
    h = hashlib.sha1()
    h.update(("blob " + str(size) + "\0").encode("ascii"))
    return h

def identity(raw):
    h = git_digest(len(raw))
    h.update(raw)
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": h.hexdigest()}

def pin(value):
    require(isinstance(value, dict), "Missing identity record")
    size = value.get("bytes")
    sha = value.get("sha256")
    require(type(size) is int and size >= 0 and isinstance(sha, str)
            and re.fullmatch(r"[0-9a-f]{64}", sha), "Invalid size/SHA record")
    result = {"bytes": size, "sha256": sha}
    gh = value.get("git_blob", value.get("computed_git_blob"))
    if gh is not None:
        require(isinstance(gh, str) and re.fullmatch(r"[0-9a-f]{40}", gh), "Invalid Git record")
        result["git_blob"] = gh
    return result

def same_pin(observed, expected):
    expected = pin(expected)
    return all(observed.get(k) == v for k, v in expected.items())

def regular(path):
    st = path.lstat()
    require(stat.S_ISREG(st.st_mode) and not path.is_symlink(), "Nonregular input")
    return st

def read_small(path, maximum):
    st = regular(path)
    require(st.st_size <= maximum, "Oversized local input")
    with path.open("rb") as src:
        raw = src.read(maximum + 1)
    require(len(raw) == st.st_size and len(raw) <= maximum, "Local input changed")
    return raw

def directory(path):
    require(path.is_dir() and not path.is_symlink(), "Redirected directory")
    return path.resolve(strict=True)

def new_file(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    require(not path.exists() and not path.is_symlink(), "Output already exists")
    with path.open("xb") as dst:
        dst.write(raw)
        dst.flush()
        os.fsync(dst.fileno())
    return identity(raw)

def with_directory_fsync(path):
    fd = os.open(path, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

class Delivery:
    def __init__(self, spec, activation, root, out):
        self.spec, self.activation, self.root, self.out = spec, activation, root, out
        self.start = time.monotonic()
        self.counts = {"current_attempt_job_metadata": 0, "current337_metadata": 0,
                       "current337_archive_endpoint": 0, "current337_storage_transfer": 0,
                       "original_primary320_endpoint": 0,
                       "historical_metadata": 0, "historical_archive_endpoints": 0}
        self.events = 0
        self.metadata_bytes = 0
        self.console_bytes = 0
        self.routes = []
        self.actual = None
        self.owned = set()
        self.known_files = {}
        self.deleted_archives = []
        self.authenticated_archives = {}
        self.archive_stats = {}
        self.recovery = None
        self.status = "STARTED_NO_DELIVERY"
        self.opener = urllib.request.build_opener(NoRedirect())
        self.token = os.environ.get("GITHUB_TOKEN", "")

    def tick(self):
        require(time.monotonic() - self.start < self.spec["limits"]["work_wall_seconds"],
                "Finite copy deadline exhausted")

    def record(self, member, value):
        safe_relative(member)
        raw = json_bytes(value)
        self.metadata_bytes += len(raw)
        require(self.metadata_bytes <= self.spec["limits"]["metadata_total_bytes"],
                "Metadata budget exceeded")
        rec = new_file(self.out / member, raw)
        self.known_files[member] = rec
        return rec

    def raw_record(self, member, raw):
        safe_relative(member)
        self.metadata_bytes += len(raw)
        require(self.metadata_bytes <= self.spec["limits"]["metadata_total_bytes"],
                "Metadata budget exceeded")
        rec = new_file(self.out / member, raw)
        self.known_files[member] = rec
        return rec

    def event(self, kind, details=None):
        self.events += 1
        return self.record("receipts/event-%03d.json" % self.events,
                           {"kind": kind, "elapsed_seconds": time.monotonic() - self.start,
                            "request_counts": dict(self.counts), "details": details or {}})

    def counted(self, name):
        self.tick()
        require(self.counts[name] == 0 and self.spec["request_policy"][name] == 1,
                "Repeated or unauthorized endpoint")
        self.counts[name] = 1
        self.event("REQUEST_ATTEMPT_RECORDED_BEFORE_OPEN", {"counter": name})

    def api(self, url, counter, maximum, redirect=False):
        self.counted(counter)
        parsed = urllib.parse.urlsplit(url)
        require(parsed.scheme == "https" and parsed.netloc == "api.github.com"
                and parsed.username is None and parsed.password is None
                and parsed.fragment == "", "Wrong authenticated API origin")
        require(bool(self.token), "Missing runtime token")
        request = urllib.request.Request(url, headers={
            "Authorization": "Bearer " + self.token,
            "Accept": "application/vnd.github+json",
            "X-GitHub-Api-Version": "2022-11-28",
            "User-Agent": "p196-historical239-copy-only",
            "Accept-Encoding": "identity"})
        try:
            response = self.opener.open(request, timeout=self.spec["limits"]["http_timeout_seconds"])
        except urllib.error.HTTPError as error:
            if redirect and error.code in (301, 302, 303, 307, 308):
                location = error.headers.get("Location")
                error.close()
                require(isinstance(location, str), "Missing storage redirect")
                return location
            code = error.code
            error.close()
            raise Rejected("GitHub API HTTP status " + str(code)) from None
        except urllib.error.URLError:
            raise Rejected("GitHub API transport failed; no retry") from None
        with response:
            require(not redirect and response.status == 200, "Expected one storage redirect")
            require(response.headers.get("Content-Encoding", "identity") == "identity",
                    "Unexpected API content encoding")
            raw = response.read(maximum + 1)
        require(len(raw) <= maximum, "Oversized API response")
        return raw

    def current_job(self):
        env = os.environ
        require(env.get("GITHUB_REPOSITORY") == self.spec["repository"]
                and env.get("GITHUB_REF") == "refs/heads/" + self.spec["branch"]
                and env.get("GITHUB_EVENT_NAME") == "push"
                and env.get("GITHUB_RUN_ATTEMPT") == "1", "Wrong current workflow context")
        run_id = int(env["GITHUB_RUN_ID"])
        source = env["GITHUB_SHA"]
        require(re.fullmatch(r"[0-9a-f]{40}", source), "Invalid current source identity")
        url = ("https://api.github.com/repos/" + self.spec["repository"] +
               "/actions/runs/" + str(run_id) + "/attempts/1/jobs?per_page=100")
        raw = self.api(url, "current_attempt_job_metadata",
                       self.spec["limits"]["http_metadata_bytes"])
        rec = self.raw_record("receipts/current-jobs.json", raw)
        data = parse_json(raw)
        require(data.get("total_count") == 1 and len(data.get("jobs", [])) == 1,
                "Expected exactly one current job")
        job = data["jobs"][0]
        require(job.get("name") == self.spec["workflow"]["job_name"]
                and job.get("run_id") == run_id and job.get("run_attempt") == 1
                and job.get("head_sha") == source and job.get("status") == "in_progress",
                "Wrong current job/source/attempt")
        self.actual = {"source_commit": source, "base_commit": self.activation["base_commit"],
                       "run_id": run_id, "job_id": job["id"], "attempt": 1,
                       "metadata": rec}
        self.record("receipts/current-execution.json", self.actual)

    def room(self, next_bytes):
        self.tick()
        require(type(next_bytes) is int and 0 <= next_bytes <= self.spec["limits"]["archive_bytes"],
                "Next archive exceeds bound")
        live = sum(regular(p).st_size for p in self.owned if p.exists())
        require(live + next_bytes <= self.spec["limits"]["maximum_live_archive_bytes"],
                "Two-archive live disk bound exceeded")
        require(shutil.disk_usage(self.out).free >=
                next_bytes + self.spec["limits"]["minimum_free_reserve_bytes"],
                "Insufficient measured free disk")

    def stream(self, src, path, expected, crc=None):
        expected = pin(expected)
        self.room(expected["bytes"])
        require(not path.exists() and not path.is_symlink(), "Repeated archive output")
        path.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
        h, g, z, total = hashlib.sha256(), git_digest(expected["bytes"]), 0, 0
        self.owned.add(path)
        with path.open("xb") as dst:
            while True:
                self.tick()
                chunk = src.read(min(self.spec["limits"]["chunk_bytes"], expected["bytes"] - total + 1))
                if not chunk:
                    break
                total += len(chunk)
                require(total <= expected["bytes"], "Stream exceeded exact pinned size")
                h.update(chunk)
                g.update(chunk)
                z = zlib.crc32(chunk, z)
                dst.write(chunk)
            dst.flush()
            os.fsync(dst.fileno())
        observed = {"bytes": total, "sha256": h.hexdigest(), "git_blob": g.hexdigest()}
        require(same_pin(observed, expected), "Whole archive identity mismatch")
        require(crc is None or (z & 0xffffffff) == crc, "Selected ZIP member CRC mismatch")
        return observed

    def parent337(self):
        original = self.spec["current_primary"]
        clearance = self.activation["parent_clearance"]
        require(clearance["artifact_id"] == original["id"] == 17959133028
                and clearance["prior_endpoint_requests"] == 0
                and clearance["task"] == self.spec["task"]["name"]
                and type(clearance["fence"]) is int and clearance["fence"] > 0,
                "Wrong current337 first-intake clearance")
        require(self.activation["delivery_mode"] == "FIRST_COPY337_INTAKE"
                and self.activation["held_parent_path"] is None,
                "Current337 acquisition mode differs")
        self.record("receipts/current337-clearance.json", clearance)
        raw = self.api(original["metadata_endpoint"], "current337_metadata",
                       self.spec["limits"]["http_metadata_bytes"])
        self.raw_record("receipts/current337-metadata.json", raw)
        meta = parse_json(raw)
        wr = meta.get("workflow_run", {})
        require(meta.get("id") == original["id"] and meta.get("name") == original["name"]
                and meta.get("size_in_bytes") == original["bytes"] and meta.get("expired") is False
                and meta.get("digest") == "sha256:" + original["sha256"]
                and meta.get("archive_download_url") == original["archive_endpoint"]
                and wr.get("id") == original["original_run_id"]
                and wr.get("head_sha") == original["original_source_commit"]
                and wr.get("repository_id") == self.spec["repository_id"]
                and wr.get("head_repository_id") == self.spec["repository_id"]
                and wr.get("head_branch") == self.spec["branch"], "Current337 metadata mismatch")
        peak = original["bytes"] + self.spec["original337"]["retained251"]["bytes"]
        require(peak <= self.spec["limits"]["maximum_live_archive_bytes"]
                and shutil.disk_usage(self.out).free >=
                    peak + self.spec["limits"]["minimum_free_reserve_bytes"],
                "Insufficient measured disk for current337 and its retained leaf")
        location = self.api(original["archive_endpoint"], "current337_archive_endpoint", 0, True)
        u = urllib.parse.urlsplit(location)
        host = (u.hostname or "").lower()
        require(u.scheme == "https" and u.username is None and u.password is None
                and u.fragment == "" and u.port in (None, 443)
                and (host.endswith(".blob.core.windows.net") or host.endswith(".actions.githubusercontent.com")
                     or host.endswith(".s3.amazonaws.com") or
                     re.fullmatch(r"[a-z0-9.-]+\.s3\.[a-z0-9-]+\.amazonaws\.com", host)),
                "Unapproved storage origin")
        self.counted("current337_storage_transfer")
        request = urllib.request.Request(location, headers={
            "Accept-Encoding": "identity", "User-Agent": "p196-historical239-copy337-recovery"})
        try:
            response = self.opener.open(request, timeout=self.spec["limits"]["http_timeout_seconds"])
        except (urllib.error.HTTPError, urllib.error.URLError):
            raise Rejected("Storage transfer failed; no retry") from None
        part = self.out / "original/UNVERIFIED-original337.zip"
        with response:
            require(response.status == 200
                    and response.headers.get("Content-Encoding", "identity") == "identity",
                    "Wrong storage response")
            length = response.headers.get("Content-Length")
            require(length is not None and length.isdecimal() and int(length) == original["bytes"],
                    "Storage Content-Length differs")
            observed = self.stream(response, part, original)
        path = self.out / "original/original337.zip"
        require(not path.exists(), "Existing current337 archive")
        os.rename(part, path)
        with_directory_fsync(path.parent)
        self.owned.remove(part)
        self.owned.add(path)
        rel = path.relative_to(self.out).as_posix()
        st = regular(path)
        self.authenticated_archives[rel] = observed
        self.archive_stats[rel] = (st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns)
        self.event("CURRENT337_WHOLE_BYTES_AUTHENTICATED", {"record": observed})
        return path, observed

    def central_bounds(self, handle):
        size = os.fstat(handle.fileno()).st_size
        require(0 < size <= self.spec["limits"]["archive_bytes"], "Archive size bound")
        start = max(0, size - 65557)
        handle.seek(start)
        tail = handle.read(size - start)
        candidates = []
        for i in range(max(0, len(tail) - 21)):
            if tail[i:i+4] == b"PK\x05\x06" and i + 22 <= len(tail):
                values = struct.unpack_from("<4s4H2LH", tail, i)
                if start + i + 22 + values[-1] == size:
                    candidates.append((start + i, values))
        require(len(candidates) == 1, "Ambiguous or missing ZIP EOCD")
        off, values = candidates[0]
        _, disk, cd_disk, per_disk, count, cd_size, cd_offset, _ = values
        require(disk == 0 and cd_disk == 0 and per_disk == count, "Multidisk ZIP")
        end = off
        if count == 0xffff or cd_size == 0xffffffff or cd_offset == 0xffffffff:
            require(off >= 20, "Missing ZIP64 locator")
            handle.seek(off - 20)
            locator = handle.read(20)
            require(len(locator) == 20, "Short ZIP64 locator")
            magic, zip_disk, zip_offset, total_disks = struct.unpack("<4sLQL", locator)
            require(magic == b"PK\x06\x07" and zip_disk == 0 and total_disks == 1,
                    "Wrong ZIP64 locator")
            handle.seek(zip_offset)
            z = handle.read(56)
            require(len(z) == 56, "Short ZIP64 EOCD")
            magic, record_size, _, _, disk, cd_disk, per_disk, count, cd_size, cd_offset = struct.unpack("<4sQ2H2L4Q", z)
            require(magic == b"PK\x06\x06" and 44 <= record_size <= 1024
                    and zip_offset + 12 + record_size == off - 20
                    and disk == 0 and cd_disk == 0 and per_disk == count,
                    "Wrong ZIP64 EOCD")
            end = zip_offset
        require(0 < count <= self.spec["limits"]["zip_entries"]
                and 0 < cd_size <= self.spec["limits"]["zip_central_bytes"]
                and 0 <= cd_offset and cd_offset + cd_size == end,
                "Central directory exceeds bounds or has unsupported gap")
        return count, cd_offset

    def zip_inventory(self, handle, archive):
        count, cd_start = self.central_bounds(handle)
        z = zipfile.ZipFile(handle, "r", allowZip64=True)
        infos = z.infolist()
        require(len(infos) == count, "ZIP entry count differs")
        members, intervals, total = {}, [], 0
        for item in infos:
            self.tick()
            name = item.filename
            safe_relative(name, item.is_dir())
            require(name not in members and item.orig_filename == name, "Duplicate or truncated ZIP member")
            mode = (item.external_attr >> 16) & 0xffff
            typ = stat.S_IFMT(mode)
            require(typ in (0, stat.S_IFREG, stat.S_IFDIR)
                    and (not item.is_dir() or item.file_size == 0)
                    and (not typ == stat.S_IFDIR or item.is_dir()), "Special ZIP member")
            require(item.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED)
                    and item.flag_bits & 1 == 0 and item.flag_bits & 0x40 == 0,
                    "Encrypted or unsupported ZIP member")
            require(0 <= item.file_size <= self.spec["limits"]["zip_member_bytes"]
                    and item.compress_size >= 0
                    and item.file_size <= max(1, item.compress_size) *
                    self.spec["limits"]["zip_expansion_ratio"], "ZIP expansion exceeds bound")
            total += item.file_size
            require(total <= self.spec["limits"]["zip_total_uncompressed_bytes"],
                    "ZIP total expansion exceeds bound")
            handle.seek(item.header_offset)
            header = handle.read(30)
            require(len(header) == 30, "Short local ZIP header")
            h = struct.unpack("<4s5H3L2H", header)
            require(h[0] == b"PK\x03\x04" and h[2] == item.flag_bits
                    and h[3] == item.compress_type, "Local/central ZIP header mismatch")
            name_bytes = handle.read(h[-2])
            require(h[-2] <= self.spec["limits"]["zip_name_bytes"]
                    and name_bytes.decode("utf-8" if item.flag_bits & 0x800 else "cp437") == name,
                    "Local/central ZIP name mismatch")
            require(h[-1] <= 65535, "Oversized local extra")
            data_start = item.header_offset + 30 + h[-2] + h[-1]
            require(0 <= item.header_offset < data_start <= cd_start
                    and data_start + item.compress_size <= cd_start, "ZIP member outside local region")
            if not item.flag_bits & 8:
                require(h[6] == item.CRC and h[7] in (item.compress_size, 0xffffffff)
                        and h[8] in (item.file_size, 0xffffffff), "Local ZIP size/CRC mismatch")
            intervals.append((item.header_offset, data_start + item.compress_size))
            members[name] = item
        intervals.sort()
        require(all(a[1] <= b[0] for a, b in zip(intervals, intervals[1:])),
                "Overlapping ZIP members")
        return z, members, {"archive": archive, "entries": count,
                            "total_uncompressed_bytes": total, "central_offset": cd_start}

    def member_bytes(self, z, item, expected):
        expected = pin(expected)
        require(not item.is_dir() and item.file_size == expected["bytes"]
                and expected["bytes"] <= self.spec["limits"]["binding_bytes"],
                "Selected small member exceeds bound")
        chunks, total, crc = [], 0, 0
        with z.open(item, "r") as src:
            while True:
                self.tick()
                chunk = src.read(min(self.spec["limits"]["chunk_bytes"], expected["bytes"] - total + 1))
                if not chunk:
                    break
                chunks.append(chunk)
                total += len(chunk)
                crc = zlib.crc32(chunk, crc)
                require(total <= expected["bytes"], "Selected member overflow")
        raw = b"".join(chunks)
        require(same_pin(identity(raw), expected) and crc & 0xffffffff == item.CRC,
                "Selected member identity/CRC differs")
        return raw

    def files_map(self, data):
        files = data.get("files")
        require(isinstance(files, dict) and 0 < len(files) <= self.spec["limits"]["zip_entries"],
                "Wrong binding payload map")
        for name, rec in files.items():
            safe_relative(name)
            pin(rec)
        return files

    def logical_root(self, z, members, node):
        bp = node["binding"]
        candidates = [x for x in members.values() if not x.is_dir()
                      and PurePosixPath(x.filename).name == bp["member_basename"]
                      and x.file_size == bp["bytes"]]
        require(0 < len(candidates) <= 16, "Missing or unbounded binding candidates")
        matches = []
        for item in candidates:
            try:
                raw = self.member_bytes(z, item, bp)
            except Rejected:
                continue
            matches.append((item, raw))
        require(len(matches) == 1, "Exact pinned binding is not unique")
        item, raw = matches[0]
        root = item.filename[:-len(bp["member_basename"])]
        if root:
            safe_relative(root, True)
        if node["known_logical_root"] is not None:
            require(root == node["known_logical_root"], "Known logical root differs")
        data = parse_json(raw)
        if bp["expected_schema"] is not None:
            require(data.get("schema") == bp["expected_schema"], "Binding schema differs")
        files = self.files_map(data)
        self.raw_record("route-bindings/" + node["name"] + ".json", raw)
        return root, files, identity(raw)

    def selected(self, members, root, files, relative, expected):
        safe_relative(relative)
        require(relative in files, "Selected relative member is absent from authenticated binding")
        bound, expected = pin(files[relative]), pin(expected)
        require(bound["bytes"] == expected["bytes"] and bound["sha256"] == expected["sha256"],
                "Selected relative member differs from authenticated binding")
        require("git_blob" not in bound or "git_blob" not in expected
                or bound["git_blob"] == expected["git_blob"],
                "Recorded selected Git identities differ")
        merged = dict(bound)
        merged.update(expected)
        name = root + relative
        require(name in members and not members[name].is_dir()
                and members[name].file_size == merged["bytes"],
                "Exact selected member missing")
        return members[name], merged

    def delete_owned(self, path, observed):
        require(path in self.owned and path.parent == self.out / "archives",
                "Refusing to delete a non-owned archive")
        require(regular(path).st_size == observed["bytes"], "Retiring archive changed")
        self.event("RETIRE_DERIVED251_COPY_WHOLE_CURRENT337_REMAINS",
                   {"file": path.relative_to(self.out).as_posix(), "identity": observed})
        path.unlink()
        self.owned.remove(path)
        self.deleted_archives.append(observed)

    def olean_member(self):
        return next(k for k in self.spec["target"]["products"] if k.endswith(".olean"))

    def copy_leaf(self, z, members, root, files):
        for number, level in enumerate(self.spec["expanded_leaf"]["levels"]):
            item, expected = self.selected(members, root, files, level["member"], level["record"])
            raw = self.member_bytes(z, item, expected)
            self.raw_record("route-bindings/expanded-%d.json" % number, raw)
            files = self.files_map(parse_json(raw))
            root += level["logical_root"]
            self.routes.append({"kind": "EXPANDED_BINDING", "logical_root": root,
                                "binding_member": item.filename, "record": identity(raw)})
        t = self.spec["target"]
        delivery, content = {}, {}
        selected = dict(t["products"])
        selected[t["source"]["member"]] = t["source"]
        selected[t["canonical_report"]["member"]] = t["canonical_report"]
        selected[t["historical_ledger"]["member"]] = t["historical_ledger"]
        require(len(selected) == 10, "Wrong exact delivery scope")
        for relative, expected in selected.items():
            item, bound = self.selected(members, root, files, relative, expected)
            raw = self.member_bytes(z, item, bound)
            destination = "delivery/raw/" + relative
            rec = self.raw_record(destination, raw)
            delivery[relative] = {"record": rec, "original_member": item.filename,
                                  "base64": base64.b64encode(raw).decode("ascii")}
            content[relative] = raw
        report = parse_json(content[t["canonical_report"]["member"]])
        kernel = report.get("phases", {}).get("kernel_replay", {})
        require(report.get("status") == "passed"
                and report.get("source_commit") == t["original239"]["source_commit"]
                and report.get("base") == t["original239"]["base"]
                and report.get("toolchain") == t["toolchain"]
                and kernel.get("status") == "passed"
                and kernel.get("module_count") == 18 and kernel.get("requested_replay_count") == 18
                and kernel.get("errors") == []
                and kernel.get("accepted_module_keys", {}).get(t["module"]) == t["accepted_key"]
                and report.get("source_modules_sha256", {}).get(t["module"]) == t["source"]["sha256"],
                "Historical canonical source/key authority differs")
        ledger = parse_json(content[t["historical_ledger"]["member"]])
        require(isinstance(ledger, dict) and ledger.get(t["module"]) == t["accepted_key"],
                "Copied genuine historical ledger key differs")
        trace = next(k for k in t["products"] if k.endswith(".trace"))
        computed_key = hashlib.sha256(t["toolchain"].encode("utf-8") +
                                      content[self.olean_member()] + content[trace]).hexdigest()
        require(computed_key == t["accepted_key"], "Historical replay key recomputation differs")
        capsule = {"schema": "p196-historical239-recovered-original-products-copy-capsule-v1",
                   "status": "EXACT_HISTORICAL_BYTES_COPIED_NO_NEW_ACCEPTANCE",
                   "module": t["module"], "source": t["source"],
                   "accepted_key": t["accepted_key"], "toolchain": t["toolchain"],
                   "original239": t["original239"], "current_copy_execution": self.actual,
                   "original_primary": self.spec["historical_primary320"],
                   "recovery": self.recovery,
                   "route": self.routes, "files": delivery,
                   "ledger_statement": t["ledger_claim"],
                   "new_mathematical_credit": 0, "compile": 0, "replay": 0,
                   "proof_audit": 0, "new_ledger_entries": 0}
        capsule_raw = json_bytes(capsule)
        require(len(capsule_raw) <= self.spec["limits"]["maximum_capsule_bytes"],
                "Capsule exceeds fixed bound")
        cap_record = self.raw_record(self.spec["paths"]["capsule"], capsule_raw)
        self.record("receipts/delivery-manifest.json",
                    {"status": capsule["status"], "capsule": cap_record,
                     "files": {k: v["record"] for k, v in delivery.items()},
                     "accepted_key_recomputed": computed_key,
                     "new_native_acceptance": False, "new_mathematical_credit": 0})
        for member, raw in content.items():
            self.console_file(member, raw)
        self.console_file("historical239-products.json", capsule_raw)
        self.status = "EXACT_HISTORICAL_BYTES_COPIED_NO_NEW_ACCEPTANCE"

    def console_line(self, marker, payload):
        line = marker + " " + json.dumps(payload, sort_keys=True, separators=(",", ":")) + "\n"
        self.console_bytes += len(line.encode("utf-8"))
        require(self.console_bytes <= self.spec["limits"]["console_total_bytes"],
                "Console budget exhausted; complete files remain retained")
        print(line, end="", flush=True)

    def console_file(self, member, raw):
        self.tick()
        rec = identity(raw)
        count = (len(raw) + self.spec["limits"]["console_raw_chunk_bytes"] - 1) // \
                self.spec["limits"]["console_raw_chunk_bytes"]
        self.console_line("HISTORICAL239_RAW_BEGIN",
                          {"member": member, "record": rec, "chunks": count,
                           "qualification": "COPY_ONLY_NO_NEW_ACCEPTANCE"})
        for number in range(count):
            off = number * self.spec["limits"]["console_raw_chunk_bytes"]
            part = raw[off:off + self.spec["limits"]["console_raw_chunk_bytes"]]
            self.console_line("HISTORICAL239_RAW_CHUNK",
                              {"member": member, "index": number, "offset": off,
                               "bytes": len(part), "base64": base64.b64encode(part).decode("ascii")})
        self.console_line("HISTORICAL239_RAW_COMPLETE",
                          {"member": member, "record": rec, "chunks": count})

    def recover(self, path, observed):
        parent = self.spec["original337"]
        require(same_pin(observed, self.spec["current_primary"]), "Wrong recovery carrier")
        st = regular(path)
        with path.open("rb") as handle:
            z, members, inventory = self.zip_inventory(handle, "current337")
            try:
                bp = parent["binding"]
                candidates = [item for item in members.values() if not item.is_dir()
                              and PurePosixPath(item.filename).name == "artifact-bindings.json"
                              and item.file_size == bp["bytes"]]
                require(0 < len(candidates) <= 16, "Missing current337 binding candidates")
                matches = []
                for item in candidates:
                    try:
                        raw = self.member_bytes(z, item, bp)
                    except Rejected:
                        continue
                    matches.append((item, raw))
                require(len(matches) == 1, "Pinned current337 binding is not unique")
                binding_item, binding_raw = matches[0]
                root = binding_item.filename[:-len("artifact-bindings.json")]
                if root:
                    safe_relative(root, True)
                data = parse_json(binding_raw)
                require(data.get("schema") == "p196-historical239-copy-complete-custody-v1"
                        and data.get("status") == "FAILED_COPY_NOT_ACCEPTANCE"
                        and data.get("error") == parent["error"]
                        and data.get("actual") == parent["actual"]
                        and data.get("request_counts") == parent["request_counts"]
                        and data.get("new_native_acceptance") is False
                        and data.get("new_mathematical_credit") == 0
                        and data.get("historical_endpoints") == 0
                        and data.get("partial_bytes_preserved") is True,
                        "Actual337 failed-copy authority differs")
                files = data.get("files")
                require(isinstance(files, dict) and len(files) == parent["payload_files"],
                        "Wrong current337 complete payload count")
                for relative in files:
                    safe_relative(relative)
                regular_names = {name for name, item in members.items() if not item.is_dir()}
                require(regular_names == {root + name for name in files} | {binding_item.filename}
                        and len(regular_names) == parent["regular_zip_files"],
                        "Current337 complete inventory differs")
                leaf_member = parent["retained251_member"]
                require(files.get(leaf_member) ==
                        {"bytes": parent["retained251"]["bytes"],
                         "status": "RETAINED_RAW_NOT_REHASHED_IN_FINALIZATION"},
                        "Retained251 original finalization qualification differs")
                self.raw_record("original337-files/artifact-bindings.json", binding_raw)
                needed = {}
                small_count = 0
                for relative, bound in files.items():
                    item = members[root + relative]
                    require(item.file_size == bound["bytes"], "Original337 member size differs")
                    if relative == leaf_member:
                        continue
                    require(bound.get("status") == "EXACT_SMALL_FILE",
                            "Unexpected non-hashed current337 member")
                    raw = self.member_bytes(z, item, pin(bound))
                    self.raw_record("original337-files/" + relative, raw)
                    small_count += 1
                    if relative.startswith("receipts/route-") or relative.startswith("route-bindings/"):
                        needed[relative] = raw
                require(small_count == parent["payload_files"] - 1,
                        "Original337 bounded original preservation differs")
                nodes, edges = self.spec["historical_route"]["nodes"], self.spec["historical_route"]["edges"]
                require(len(nodes) == 16 and len(edges) == 15,
                        "Historical route metadata scope differs")
                retired = data.get("retired_authenticated_archives")
                require(isinstance(retired, list) and len(retired) == 15,
                        "Original337 retirement history differs")
                history = []
                for number, node in enumerate(nodes):
                    route = parse_json(needed["receipts/route-%02d.json" % number])
                    binding_raw_old = needed["route-bindings/" + node["name"] + ".json"]
                    require(route.get("kind") == "ARCHIVE_ROOT" and route.get("node") == node["name"]
                            and same_pin(pin(route["archive_identity"]), node["artifact"])
                            and same_pin(identity(binding_raw_old), node["binding"])
                            and pin(route["binding"]) == identity(binding_raw_old)
                            and route.get("unselected_members_individually_hashed") is False,
                            "Carried historical route record differs")
                    old_root = route.get("logical_root")
                    require(isinstance(old_root, str), "Historical logical root is absent")
                    if old_root:
                        safe_relative(old_root, True)
                    require(node["known_logical_root"] is None or old_root == node["known_logical_root"],
                            "Carried historical logical root differs")
                    old_files = self.files_map(parse_json(binding_raw_old))
                    if number < 15:
                        edge = edges[number]
                        require(edge["from"] == node["name"] and edge["to"] == nodes[number + 1]["name"]
                                and pin(retired[number]) == pin(route["archive_identity"]),
                                "Historical edge or retirement correspondence differs")
                        relative = edge["member_relative_to_authenticated_logical_root"]
                        require(relative in old_files
                                and same_pin(pin(old_files[relative]), edge["child_record"]),
                                "Carried historical edge size/SHA differs")
                        next_route = parse_json(needed["receipts/route-%02d.json" % (number + 1)])
                        require(same_pin(pin(next_route["archive_identity"]), old_files[relative]),
                                "Carried historical child identity differs")
                    history.append(route)
                self.routes = history
                leaf_identity = pin(history[-1]["archive_identity"])
                require("git_blob" in leaf_identity
                        and same_pin(leaf_identity, parent["retained251"])
                        and same_pin(leaf_identity, nodes[-1]["artifact"]),
                        "Carried route15 full leaf identity differs")
                item = members[root + leaf_member]
                part = self.out / "archives/UNVERIFIED-251.zip"
                with z.open(item, "r") as src:
                    leaf_observed = self.stream(src, part, leaf_identity, item.CRC)
                leaf = self.out / "archives/251.zip"
                require(not leaf.exists(), "Existing derived251 archive")
                os.rename(part, leaf)
                with_directory_fsync(leaf.parent)
                self.owned.remove(part)
                self.owned.add(leaf)
                self.recovery = {
                    "schema": "p196-copy337-retained251-recovery-provenance-v1",
                    "original337": {"actual": data["actual"], "artifact": self.spec["current_primary"],
                                    "binding": identity(binding_raw), "logical_root": root,
                                    "whole_archive": observed, "inventory": inventory},
                    "original337_failure": data["error"],
                    "retained251_original_member": item.filename,
                    "retained251_original_finalization_record": files[leaf_member],
                    "retained251_rehashed": leaf_observed,
                    "historical_route_records": 16, "historical_retired_archives": retired,
                    "historical_route_reexecuted": False,
                    "original_small_files_copied": small_count,
                    "new_archive_chain_walks": 0, "leaf_copy_only": True,
                    "original_primary320_endpoint_requests": 0,
                    "historical_endpoint_requests": 0}
                self.record("receipts/recovery-parent-validation.json", self.recovery)
            finally:
                z.close()
            after = os.fstat(handle.fileno())
            require((st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns) ==
                    (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns),
                    "Current337 carrier changed during recovery")
        leaf_st = regular(leaf)
        with leaf.open("rb") as handle:
            z, members, inventory = self.zip_inventory(handle, "retained251")
            try:
                root, files, binding = self.logical_root(z, members, nodes[-1])
                require(root == history[-1]["logical_root"] and binding == pin(history[-1]["binding"]),
                        "Fresh retained251 binding differs from original337 route15")
                self.record("receipts/recovered251-root.json",
                            {"archive_identity": leaf_observed, "binding": binding,
                             "logical_root": root, "inventory": inventory,
                             "historical_route_reexecuted": False})
                self.copy_leaf(z, members, root, files)
            finally:
                z.close()
            after = os.fstat(handle.fileno())
            require((leaf_st.st_dev, leaf_st.st_ino, leaf_st.st_size, leaf_st.st_mtime_ns,
                     leaf_st.st_ctime_ns) ==
                    (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns),
                    "Derived251 archive changed during leaf copy")
        self.delete_owned(leaf, leaf_observed)
        self.tick()

    def finish(self, error=None):
        # Whole current337 is retained; only its derived251 scratch copy can be retired.
        entries = {}
        for parent, dirs, names in os.walk(self.out, followlinks=False):
            for name in dirs:
                require(not (Path(parent) / name).is_symlink(), "Redirected custody directory")
            for name in names:
                path = Path(parent) / name
                rel = path.relative_to(self.out).as_posix()
                safe_relative(rel)
                st = regular(path)
                if rel in self.authenticated_archives:
                    require((st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns) ==
                            self.archive_stats[rel], "Authenticated whole carrier changed")
                    entries[rel] = {"status": "WHOLE_ARCHIVE_AUTHENTICATED",
                                    **self.authenticated_archives[rel]}
                elif rel in self.known_files:
                    require(st.st_size == self.known_files[rel]["bytes"], "Known custody file changed")
                    entries[rel] = {"status": "EXACT_SMALL_FILE", **self.known_files[rel]}
                else:
                    entries[rel] = {"status": "RETAINED_RAW_NOT_REHASHED_IN_FINALIZATION",
                                    "bytes": st.st_size}
                require(len(entries) <= self.spec["limits"]["retained_files"], "Custody file count")
        value = {"schema": "p196-historical239-copy337-recovery-complete-custody-v1",
                 "status": self.status if error is None else "FAILED_COPY_NOT_ACCEPTANCE",
                 "actual": self.actual, "request_counts": self.counts,
                 "files": entries, "retired_derived_archives": self.deleted_archives,
                 "recovery_provenance": self.recovery,
                 "whole_original337_preserved": "original/original337.zip" in self.authenticated_archives,
                 "error": error, "new_native_acceptance": False, "new_mathematical_credit": 0,
                 "historical_endpoints": 0, "partial_bytes_preserved": True}
        new_file(self.out / self.spec["paths"]["final_binding"], json_bytes(value))

def preflight(root, spec_path, activation_path):
    spec_raw = read_small(spec_path, 2 * 1024 * 1024)
    activation_raw = read_small(activation_path, 128 * 1024)
    spec, activation = parse_json(spec_raw), parse_json(activation_raw)
    require(spec["schema"] == "p196-historical239-copy337-recovery-spec-v1"
            and activation["schema"] == "p196-historical239-copy337-recovery-activation-v1"
            and activation["active"] is True, "Inactive or wrong copy packet")
    require(same_pin(identity(spec_raw), activation["spec"])
            and same_pin(identity(read_small(Path(__file__), 1024 * 1024)), activation["controller"]),
            "Controller/spec pin differs")
    require(re.fullmatch(r"[0-9a-f]{40}", activation["source_peer_git_blob"])
            and re.fullmatch(r"[0-9a-f]{40}", activation["base_commit"]),
            "Missing source peer or clean base")
    require(activation["future_source_commit"] is None and activation["future_run_id"] is None
            and activation["future_job_id"] is None and activation["future_attempt"] is None,
            "Do not guess current execution fields before current-job observation")
    workflow = root / spec["workflow"]["active_path"]
    inactive = spec_path.parent / "workflow.inactive.yml"
    workflow_raw = read_small(workflow, 128 * 1024)
    require(workflow_raw == read_small(inactive, 128 * 1024)
            and same_pin(identity(workflow_raw), activation["workflow"]),
            "Active workflow differs from frozen inactive copy")
    head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=root, check=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=10).stdout.decode().strip()
    require(head == os.environ.get("GITHUB_SHA"), "Checkout source differs")
    changed = subprocess.run(["git", "diff", "--name-only", "-z", activation["base_commit"], head],
                             cwd=root, check=True, stdout=subprocess.PIPE,
                             stderr=subprocess.PIPE, timeout=10).stdout.decode().split("\0")
    changed = sorted(p for p in changed if p)
    expected = sorted([spec["workflow"]["active_path"],
                       spec["workflow"]["packet"] + "/" + spec["workflow"]["activation"]])
    require(changed == expected, "Activation must change exactly its own two paths")
    clearance = activation.get("parent_clearance")
    require(isinstance(clearance, dict)
            and clearance.get("state") == "RESERVED_FIRST_COPY337_INTAKE"
            and isinstance(clearance.get("receipt_git_blob"), str)
            and re.fullmatch(r"[0-9a-f]{40}", clearance["receipt_git_blob"]),
            "Missing current337 sole-intake clearance")
    for field in ("checked_at_unix", "expires_at_unix"):
        require(type(clearance.get(field)) is int, "Clearance time is not exact integer")
    now = int(time.time())
    require(clearance["checked_at_unix"] <= now <= clearance["expires_at_unix"]
            and clearance["expires_at_unix"] - clearance["checked_at_unix"] <= 7200,
            "Fresh current337 clearance expired")
    require(spec["operations"] == {"compile": 0, "replay": 0, "proof_audit": 0,
                                   "refs": 0, "artifact_requests_during_preparation": 0},
            "Unexpected native operation")
    return spec, activation

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--spec", required=True)
    parser.add_argument("--activation", required=True)
    args = parser.parse_args()
    root = directory(Path.cwd())
    spec, activation = preflight(root, Path(args.spec), Path(args.activation))
    tmp = directory(Path(os.environ["RUNNER_TEMP"]))
    out = tmp / spec["paths"]["output_directory"]
    require(not out.exists() and not out.is_symlink(), "Current output already exists")
    out.mkdir(mode=0o700)
    session = Delivery(spec, activation, root, out)
    for sig in (signal.SIGTERM, signal.SIGINT):
        signal.signal(sig, lambda signum, frame: (_ for _ in ()).throw(
            Rejected("External process deadline or interruption " + str(signum))))
    error = None
    try:
        session.raw_record("current-input/spec.json", read_small(Path(args.spec), 2 * 1024 * 1024))
        session.raw_record("current-input/activation.json", read_small(Path(args.activation), 128 * 1024))
        session.raw_record("current-input/copy_delivery.py", read_small(Path(__file__), 1024 * 1024))
        session.current_job()
        path, observed = session.parent337()
        session.recover(path, observed)
    except BaseException as problem:
        error = {"type": type(problem).__name__,
                 "message": str(problem) if isinstance(problem, Rejected) else
                            "Non-policy exception; raw partial files retained"}
        session.status = "FAILED_COPY_NOT_ACCEPTANCE"
    finally:
        try:
            session.finish(error)
        except BaseException as problem:
            sys.stderr.write("Final custody failed: " + type(problem).__name__ + "\n")
            error = error or {"type": "FinalCustodyFailure"}
    if error is not None:
        sys.stderr.write("Historical239 copy failed; retained output is diagnostic only.\n")
        return 1
    print("HISTORICAL239_RECOVERY_STATUS EXACT_HISTORICAL_BYTES_COPIED_NO_NEW_ACCEPTANCE", flush=True)
    return 0

if __name__ == "__main__":
    sys.exit(main())

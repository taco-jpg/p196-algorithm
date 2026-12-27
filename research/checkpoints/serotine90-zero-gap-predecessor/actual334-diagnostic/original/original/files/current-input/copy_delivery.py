#!/usr/bin/env python3
"""Copy authenticated historical239 products; no Lean or acceptance operation."""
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
        self.counts = {"current_attempt_job_metadata": 0, "current_primary_metadata": 0,
                       "current_primary_archive_endpoint": 0, "current_primary_storage_transfer": 0,
                       "historical_metadata": 0, "historical_archive_endpoints": 0}
        self.events = 0
        self.metadata_bytes = 0
        self.console_bytes = 0
        self.routes = []
        self.actual = None
        self.owned = set()
        self.known_files = {}
        self.deleted_archives = []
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

    def primary(self):
        clearance = self.activation["primary_clearance"]
        search = self.activation["held_body_search"]
        require(clearance["artifact_id"] == 17951910982
                and clearance["prior_endpoint_requests"] == 0
                and clearance["task"] == self.spec["task"]["name"]
                and clearance["fence"] == 1, "Wrong primary first-intake clearance")
        require(re.fullmatch(r"[0-9a-f]{40}", search["evidence_git_blob"])
                and search["target_source"] == self.spec["target"]["source"]["git_blob"]
                and search["target_olean_sha256"] ==
                    self.spec["target"]["products"][self.olean_member()]["sha256"],
                "Missing exact held-body search evidence")
        original = self.spec["current_primary"]
        mode = self.activation["delivery_mode"]
        self.record("receipts/held-body-search-and-clearance.json",
                    {"held_body_search": search, "primary_clearance": clearance, "mode": mode})
        require(mode == "FIRST_PRIMARY_INTAKE"
                and search["result"] == "NO_HELD_TARGET_OR_PRIMARY"
                and self.activation["held_primary_path"] is None,
                "Primary acquisition blocked by held-body disposition")
        raw = self.api(original["metadata_endpoint"], "current_primary_metadata",
                       self.spec["limits"]["http_metadata_bytes"])
        self.raw_record("receipts/current-primary-metadata.json", raw)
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
                and wr.get("head_branch") == self.spec["branch"], "Primary metadata mismatch")
        self.room(original["bytes"])
        peak = original["bytes"] + self.spec["route"]["nodes"][1]["artifact"]["bytes"]
        require(peak <= self.spec["limits"]["maximum_live_archive_bytes"]
                and shutil.disk_usage(self.out).free >=
                    peak + self.spec["limits"]["minimum_free_reserve_bytes"],
                "Insufficient measured disk for the first authenticated transition")
        location = self.api(original["archive_endpoint"], "current_primary_archive_endpoint", 0, True)
        u = urllib.parse.urlsplit(location)
        host = (u.hostname or "").lower()
        require(u.scheme == "https" and u.username is None and u.password is None
                and u.fragment == "" and u.port in (None, 443)
                and (host.endswith(".blob.core.windows.net") or host.endswith(".actions.githubusercontent.com")
                     or host.endswith(".s3.amazonaws.com") or
                     re.fullmatch(r"[a-z0-9.-]+\.s3\.[a-z0-9-]+\.amazonaws\.com", host)),
                "Unapproved storage origin")
        self.counted("current_primary_storage_transfer")
        request = urllib.request.Request(location, headers={
            "Accept-Encoding": "identity", "User-Agent": "p196-historical239-copy-only"})
        try:
            response = self.opener.open(request, timeout=self.spec["limits"]["http_timeout_seconds"])
        except (urllib.error.HTTPError, urllib.error.URLError):
            raise Rejected("Storage transfer failed; no retry") from None
        part = self.out / "archives/UNVERIFIED-primary320.zip"
        with response:
            require(response.status == 200
                    and response.headers.get("Content-Encoding", "identity") == "identity",
                    "Wrong storage response")
            length = response.headers.get("Content-Length")
            require(length is not None and length.isdecimal() and int(length) == original["bytes"],
                    "Storage Content-Length differs")
            observed = self.stream(response, part, original)
        path = self.out / "archives/320-primary.zip"
        require(not path.exists(), "Existing primary archive")
        os.rename(part, path)
        with_directory_fsync(path.parent)
        self.owned.remove(part)
        self.owned.add(path)
        self.event("PRIMARY_WHOLE_BYTES_AUTHENTICATED", {"record": observed})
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
        require(relative in files and same_pin(pin(files[relative]), expected),
                "Selected relative member differs from authenticated binding")
        name = root + relative
        require(name in members and not members[name].is_dir()
                and members[name].file_size == pin(expected)["bytes"],
                "Exact selected member missing")
        return members[name], pin(files[relative])

    def delete_owned(self, path, observed):
        require(path in self.owned and path.parent == self.out / "archives",
                "Refusing to delete a non-owned archive")
        require(regular(path).st_size == observed["bytes"], "Retiring archive changed")
        self.event("RETIRE_AUTHENTICATED_OUTER_AFTER_INNER_RETAINED",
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
        trace = next(k for k in t["products"] if k.endswith(".trace"))
        computed_key = hashlib.sha256(t["toolchain"].encode("utf-8") +
                                      content[self.olean_member()] + content[trace]).hexdigest()
        require(computed_key == t["accepted_key"], "Historical replay key recomputation differs")
        capsule = {"schema": "p196-historical239-original-products-copy-capsule-v1",
                   "status": "EXACT_HISTORICAL_BYTES_COPIED_NO_NEW_ACCEPTANCE",
                   "module": t["module"], "source": t["source"],
                   "accepted_key": t["accepted_key"], "toolchain": t["toolchain"],
                   "original239": t["original239"], "current_copy_execution": self.actual,
                   "original_primary": self.spec["current_primary"],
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

    def walk(self, path, observed):
        nodes, edges = self.spec["route"]["nodes"], self.spec["route"]["edges"]
        require(len(nodes) == 16 and len(edges) == 15, "Wrong fixed route length")
        for index, node in enumerate(nodes):
            self.tick()
            require(same_pin(observed, node["artifact"]), "Route archive identity mismatch")
            st = regular(path)
            with path.open("rb") as handle:
                z, members, inventory = self.zip_inventory(handle, node["name"])
                try:
                    root, files, binding = self.logical_root(z, members, node)
                    event = {"kind": "ARCHIVE_ROOT", "node": node["name"],
                             "archive_identity": observed, "binding": binding,
                             "logical_root": root, "inventory": inventory,
                             "unselected_members_individually_hashed": False}
                    self.routes.append(event)
                    self.record("receipts/route-%02d.json" % index, event)
                    if index == 15:
                        self.copy_leaf(z, members, root, files)
                        next_path, next_observed = None, None
                    else:
                        edge = edges[index]
                        require(edge["from"] == node["name"]
                                and edge["to"] == nodes[index+1]["name"], "Route order differs")
                        item, bound = self.selected(members, root, files,
                                                    edge["member_relative_to_authenticated_logical_root"],
                                                    edge["child_record"])
                        part = self.out / ("archives/UNVERIFIED-" + edge["to"] + ".zip")
                        with z.open(item, "r") as src:
                            next_observed = self.stream(src, part, bound, item.CRC)
                        require(same_pin(next_observed, nodes[index+1]["artifact"]),
                                "Inner archive differs from next original pin")
                        next_path = self.out / ("archives/" + edge["to"] + ".zip")
                        require(not next_path.exists(), "Existing authenticated inner")
                        os.rename(part, next_path)
                        with_directory_fsync(next_path.parent)
                        self.owned.remove(part)
                        self.owned.add(next_path)
                        self.event("INNER_ARCHIVE_AUTHENTICATED_AND_RETAINED",
                                   {"from": node["name"], "to": edge["to"],
                                    "member": item.filename, "record": next_observed})
                finally:
                    z.close()
                after = os.fstat(handle.fileno())
                require((st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns) ==
                        (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns),
                        "Outer archive changed during copy")
            if path in self.owned:
                self.delete_owned(path, observed)
            if next_path is not None:
                path, observed = next_path, next_observed

    def finish(self, error=None):
        # No large rehash is required for partial custody: original partial bytes remain untouched.
        entries = {}
        for parent, dirs, names in os.walk(self.out, followlinks=False):
            for name in dirs:
                require(not (Path(parent) / name).is_symlink(), "Redirected custody directory")
            for name in names:
                path = Path(parent) / name
                rel = path.relative_to(self.out).as_posix()
                safe_relative(rel)
                st = regular(path)
                entries[rel] = ({"status": "EXACT_SMALL_FILE", **self.known_files[rel]}
                                if rel in self.known_files else
                                {"status": "RETAINED_RAW_NOT_REHASHED_IN_FINALIZATION",
                                 "bytes": st.st_size})
                require(len(entries) <= self.spec["limits"]["retained_files"], "Custody file count")
        value = {"schema": "p196-historical239-copy-complete-custody-v1",
                 "status": self.status if error is None else "FAILED_COPY_NOT_ACCEPTANCE",
                 "actual": self.actual, "request_counts": self.counts,
                 "files": entries, "retired_authenticated_archives": self.deleted_archives,
                 "error": error, "new_native_acceptance": False, "new_mathematical_credit": 0,
                 "historical_endpoints": 0, "partial_bytes_preserved": True}
        new_file(self.out / self.spec["paths"]["final_binding"], json_bytes(value))

def preflight(root, spec_path, activation_path):
    spec_raw = read_small(spec_path, 2 * 1024 * 1024)
    activation_raw = read_small(activation_path, 128 * 1024)
    spec, activation = parse_json(spec_raw), parse_json(activation_raw)
    require(spec["schema"] == "p196-historical239-primary320-copy-spec-v1"
            and activation["schema"] == "p196-historical239-copy-activation-v1"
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
    clearance = activation.get("primary_clearance")
    search = activation.get("held_body_search")
    require(isinstance(clearance, dict) and isinstance(search, dict)
            and clearance.get("state") == "RESERVED_FIRST_PRIMARY_INTAKE"
            and isinstance(clearance.get("receipt_git_blob"), str)
            and re.fullmatch(r"[0-9a-f]{40}", clearance["receipt_git_blob"]),
            "Missing fresh held-body search and sole-intake clearance")
    for field in ("checked_at_unix", "expires_at_unix"):
        require(type(clearance.get(field)) is int, "Clearance time is not exact integer")
    now = int(time.time())
    require(type(search.get("checked_at_unix")) is int
            and clearance["checked_at_unix"] <= search["checked_at_unix"] <= now,
            "Held-body search does not belong to fresh clearance")
    require(clearance["checked_at_unix"] <= now <= clearance["expires_at_unix"]
            and clearance["expires_at_unix"] - clearance["checked_at_unix"] <= 7200,
            "Fresh primary clearance expired")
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
        path, observed = session.primary()
        session.walk(path, observed)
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
    print("HISTORICAL239_COPY_STATUS EXACT_HISTORICAL_BYTES_COPIED_NO_NEW_ACCEPTANCE", flush=True)
    return 0

if __name__ == "__main__":
    sys.exit(main())

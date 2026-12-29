#!/usr/bin/env python3
"""Exact physical recovery only; no compiler, proof replay, or re-encoding.

Root executes this helper. Preparation tests use synthetic bytes only. Archive
members are read by name; no archive extraction API is used. Original null Git
IDs, locators, native authorities, and context conflicts remain preserved.
"""
from __future__ import annotations
import argparse
import base64
import copy
import hashlib
import io
import ipaddress
import json
import os
import re
import stat
import sys
import tarfile
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile
import zlib
from pathlib import Path


class RecoveryError(Exception):
    def __init__(self, code):
        super().__init__(code)
        self.code = code


def require(condition, code):
    if not condition:
        raise RecoveryError(code)


def canonical_json(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode("utf-8")


def parse_json(data):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, "DUPLICATE_JSON_KEY")
            result[key] = value
        return result
    def nonfinite(_):
        raise RecoveryError("NONFINITE_JSON_NUMBER")
    try:
        return json.loads(data.decode("utf-8"), object_pairs_hook=unique, parse_constant=nonfinite)
    except (ValueError, UnicodeError):
        raise RecoveryError("INVALID_JSON") from None


def pin(data):
    return {"blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
            "sha256": hashlib.sha256(data).hexdigest(), "bytes": len(data)}


def validate_pin(expected, allow_null=True):
    require(isinstance(expected, dict), "PIN_NOT_OBJECT")
    require(isinstance(expected.get("bytes"), int) and not isinstance(expected["bytes"], bool)
            and expected["bytes"] >= 0, "INVALID_PIN_SIZE")
    require(isinstance(expected.get("sha256"), str)
            and re.fullmatch(r"[0-9a-f]{64}", expected["sha256"]) is not None, "INVALID_SHA256")
    blob = expected.get("blob")
    require((allow_null and blob is None) or (isinstance(blob, str)
            and re.fullmatch(r"[0-9a-f]{40}", blob) is not None), "INVALID_GIT_ID")


def exact(data, expected):
    validate_pin(expected)
    actual = pin(data)
    require(actual["bytes"] == expected["bytes"], "SIZE_MISMATCH")
    require(actual["sha256"] == expected["sha256"], "SHA256_MISMATCH")
    require(expected.get("blob") is None or actual["blob"] == expected["blob"], "GIT_ID_MISMATCH")
    return actual


def regular(path, independent=False, readonly=False):
    info = path.lstat()
    require(stat.S_ISREG(info.st_mode), "NONREGULAR_FILE")
    require(not independent or info.st_nlink == 1, "NONINDEPENDENT_FILE")
    require(not readonly or stat.S_IMODE(info.st_mode) == 0o444, "FILE_NOT_READONLY_0444")
    return info


def file_pin(path, expected=None):
    info = regular(path)
    if expected is not None:
        validate_pin(expected)
        require(info.st_size == expected["bytes"], "SIZE_MISMATCH")
    h1 = hashlib.sha1(b"blob " + str(info.st_size).encode() + b"\0")
    h256, count = hashlib.sha256(), 0
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
    with os.fdopen(os.open(path, flags), "rb") as stream:
        current = os.fstat(stream.fileno())
        require((current.st_dev, current.st_ino, current.st_size)
                == (info.st_dev, info.st_ino, info.st_size), "FILE_CHANGED_DURING_OPEN")
        while chunk := stream.read(1024 * 1024):
            count += len(chunk)
            require(count <= info.st_size, "FILE_GREW_DURING_READ")
            h1.update(chunk)
            h256.update(chunk)
    require(count == info.st_size, "FILE_CHANGED_DURING_READ")
    result = {"blob": h1.hexdigest(), "sha256": h256.hexdigest(), "bytes": count}
    if expected is not None:
        require(result["sha256"] == expected["sha256"], "SHA256_MISMATCH")
        require(expected.get("blob") is None or result["blob"] == expected["blob"], "GIT_ID_MISMATCH")
    return result


def write_new(path, data, expected=None):
    if expected is not None:
        exact(data, expected)
    path.parent.mkdir(parents=True, exist_ok=True)
    require(not path.exists() and not path.is_symlink(), "OUTPUT_ALREADY_EXISTS")
    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0)
    with os.fdopen(os.open(path, flags, 0o600), "wb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    path.chmod(0o444)
    regular(path, independent=True, readonly=True)
    return pin(data)


def module_path(module):
    require(isinstance(module, str) and len(module) <= 240
            and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", module)
            is not None, "INVALID_MODULE")
    return module.replace(".", "/")


def member_name(name, directory=False):
    require(isinstance(name, str) and len(name) <= 4096, "INVALID_MEMBER_NAME")
    require("\\" not in name and "\0" not in name and ":" not in name, "UNSAFE_MEMBER_NAME")
    require(not name.startswith("/"), "ABSOLUTE_MEMBER_NAME")
    while name.startswith("./"):
        name = name[2:]
    if directory:
        name = name.rstrip("/")
        if name in ("", "."):
            return ""
    require(bool(name), "EMPTY_MEMBER_NAME")
    require(all(part not in ("", ".", "..") for part in name.split("/")), "TRAVERSAL_MEMBER_NAME")
    require(all(ord(c) >= 32 and ord(c) != 127 for c in name), "CONTROL_IN_MEMBER_NAME")
    return name


def lean_imports(raw):
    try:
        text = raw.decode("utf-8")
    except UnicodeError:
        raise RecoveryError("SOURCE_NOT_UTF8") from None
    return re.findall(r"^import\s+(\S+)\s*$", text, re.M)


def selected_bytes(stream, expected_size):
    pieces, count = [], 0
    while True:
        chunk = stream.read(min(1024 * 1024, expected_size - count + 1))
        if not chunk:
            break
        count += len(chunk)
        require(count <= expected_size, "MEMBER_EXCEEDS_DECLARED_SIZE")
        pieces.append(chunk)
    require(count == expected_size, "MEMBER_SIZE_MISMATCH")
    return b"".join(pieces)


class BoundedReader:
    def __init__(self, stream, maximum):
        self.stream, self.maximum, self.count = stream, maximum, 0
    def read(self, size=-1):
        if size < 0:
            size = self.maximum - self.count + 1
        data = self.stream.read(min(size, self.maximum - self.count + 1))
        self.count += len(data)
        require(self.count <= self.maximum, "TAR_DECOMPRESSED_BUDGET_EXCEEDED")
        return data


def zip_index(archive, limits):
    infos = archive.infolist()
    require(len(infos) <= limits["max_archive_entries"], "ARCHIVE_ENTRY_BUDGET_EXCEEDED")
    indexed, total = {}, 0
    for info in infos:
        name = member_name(info.filename, info.is_dir())
        if not name:
            continue
        require(name not in indexed, "DUPLICATE_ARCHIVE_MEMBER")
        indexed[name] = info
        total += info.file_size
        require(total <= limits["max_archive_uncompressed_bytes"], "ZIP_DECLARED_BUDGET_EXCEEDED")
    return indexed


def zip_regular(info):
    mode = (info.external_attr >> 16) & 0xFFFF
    require(not info.is_dir() and stat.S_IFMT(mode) in (0, stat.S_IFREG), "SELECTED_ZIP_MEMBER_NOT_REGULAR")
    require(not info.flag_bits & 1, "ENCRYPTED_ZIP_MEMBER")


def select_zip(path, requests, limits):
    wanted = {member_name(n): p for n, p in requests.items()}
    require(len(wanted) == len(requests), "DUPLICATE_SELECTED_MEMBER")
    result = {}
    with zipfile.ZipFile(path) as archive:
        indexed = zip_index(archive, limits)
        for name, expected in wanted.items():
            require(name in indexed, "SELECTED_MEMBER_MISSING")
            info = indexed[name]
            zip_regular(info)
            require(info.file_size == expected["bytes"], "MEMBER_SIZE_MISMATCH")
            require(info.file_size <= limits["max_member_bytes"], "MEMBER_BUDGET_EXCEEDED")
            with archive.open(info, "r") as stream:
                raw = selected_bytes(stream, expected["bytes"])
            exact(raw, expected)
            result[name] = raw
    return result


def zip_metadata(path, suffix, maximum, limits):
    suffix = member_name(suffix)
    with zipfile.ZipFile(path) as archive:
        indexed = zip_index(archive, limits)
        candidates = [(n, i) for n, i in indexed.items() if n == suffix or n.endswith("/" + suffix)]
        require(len(candidates) == 1, "DONOR_REPORT_NOT_UNIQUE")
        name, info = candidates[0]
        zip_regular(info)
        require(info.file_size <= maximum, "DONOR_REPORT_BUDGET_EXCEEDED")
        with archive.open(info) as stream:
            raw = selected_bytes(stream, info.file_size)
        return name[:-len(suffix)], raw


def select_tar(path, requests, limits):
    wanted = {member_name(n): p for n, p in requests.items()}
    require(len(wanted) == len(requests), "DUPLICATE_SELECTED_MEMBER")
    result, names, count = {}, set(), 0
    with path.open("rb") as original:
        header = original.read(2)
        original.seek(0)
        if header == b"\x1f\x8b":
            import gzip
            decoded = gzip.GzipFile(fileobj=original, mode="rb")
        else:
            decoded = original
        bounded = BoundedReader(decoded, limits["max_archive_uncompressed_bytes"])
        with tarfile.open(fileobj=bounded, mode="r|") as archive:
            for info in archive:
                count += 1
                require(count <= limits["max_archive_entries"], "ARCHIVE_ENTRY_BUDGET_EXCEEDED")
                name = member_name(info.name, info.isdir())
                if not name:
                    continue
                require(name not in names, "DUPLICATE_ARCHIVE_MEMBER")
                names.add(name)
                require(info.size >= 0 and info.size <= limits["max_archive_uncompressed_bytes"], "TAR_MEMBER_BUDGET_EXCEEDED")
                if name in wanted:
                    require(info.isfile() and not info.issym() and not info.islnk()
                            and info.sparse is None, "SELECTED_TAR_MEMBER_NOT_REGULAR")
                    expected = wanted[name]
                    require(info.size == expected["bytes"], "MEMBER_SIZE_MISMATCH")
                    require(info.size <= limits["max_member_bytes"], "MEMBER_BUDGET_EXCEEDED")
                    stream = archive.extractfile(info)
                    require(stream is not None, "SELECTED_TAR_MEMBER_UNREADABLE")
                    with stream:
                        raw = selected_bytes(stream, expected["bytes"])
                    exact(raw, expected)
                    result[name] = raw
        while bounded.read(1024 * 1024):
            pass
        if decoded is not original:
            decoded.close()
    require(set(result) == set(wanted), "SELECTED_MEMBER_MISSING")
    return result


def decode_existing_gzip_base64(text, expected, maximum):
    require(len(text) <= maximum, "OPAQUE_BUDGET_EXCEEDED")
    try:
        compressed = base64.b64decode(re.sub(rb"[ \t\r\n]", b"", text), validate=True)
        inflater = zlib.decompressobj(31)
        raw = inflater.decompress(compressed, expected["bytes"] + 1)
        require(len(raw) <= expected["bytes"], "INFLATE_BUDGET_EXCEEDED")
        require(inflater.eof and not inflater.unconsumed_tail and not inflater.unused_data,
                "GZIP_NOT_SINGLE_COMPLETE_STREAM")
    except (ValueError, zlib.error):
        raise RecoveryError("INVALID_EXISTING_GZIP_TRANSPORT") from None
    exact(raw, expected)
    return raw


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


class HttpClient:
    """GET-only, bounded, no retries, manual anonymous redirect following."""
    def __init__(self, repository, limits, token=None, opener=None, clock=time.monotonic):
        require(re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repository) is not None, "INVALID_REPOSITORY")
        self.repository, self.limits, self.token = repository, limits, token
        self.open = opener or urllib.request.build_opener(NoRedirect()).open
        self.clock, self.started = clock, clock()
        self.requests, self.bytes, self.events = 0, 0, []

    def deadline(self):
        require(self.clock() - self.started <= self.limits["total_seconds"], "REQUEST_DEADLINE_EXCEEDED")

    @staticmethod
    def checked_url(url, initial=False):
        try:
            parts = urllib.parse.urlsplit(url)
            port = parts.port
        except ValueError:
            raise RecoveryError("INVALID_REQUEST_URL") from None
        require(parts.scheme == "https" and parts.hostname and port in (None, 443)
                and parts.username is None and parts.password is None and not parts.fragment,
                "UNSAFE_REQUEST_URL")
        host = parts.hostname.lower()
        require(host == parts.hostname and not host.endswith("."), "INVALID_REQUEST_HOST")
        try:
            ipaddress.ip_address(host)
        except ValueError:
            pass
        else:
            raise RecoveryError("IP_LITERAL_REQUEST_HOST")
        if initial:
            require(host == "api.github.com", "INITIAL_REQUEST_NOT_GITHUB_API")
        else:
            allowed = host in ("api.github.com", "github.com", "raw.githubusercontent.com",
                               "objects.githubusercontent.com", "release-assets.githubusercontent.com")
            allowed = allowed or any(host.endswith(suffix) for suffix in (
                ".blob.core.windows.net", ".githubusercontent.com", ".amazonaws.com"))
            require(allowed, "REDIRECT_HOST_NOT_ALLOWED")
        return parts, host

    def get(self, url, destination, maximum, accept="application/vnd.github+json"):
        self.checked_url(url, initial=True)
        require(url.startswith("https://api.github.com/repos/" + self.repository + "/"), "INITIAL_REPOSITORY_MISMATCH")
        require(not destination.exists(), "DOWNLOAD_DESTINATION_EXISTS")
        for hop in range(self.limits["max_redirects"] + 1):
            self.deadline()
            _, host = self.checked_url(url, initial=(hop == 0))
            self.requests += 1
            require(self.requests <= self.limits["max_requests"], "REQUEST_COUNT_EXCEEDED")
            headers = {"User-Agent": "p196-physical-recovery195", "Accept": accept}
            if hop == 0:
                headers["X-GitHub-Api-Version"] = "2022-11-28"
                if self.token:
                    headers["Authorization"] = "Bearer " + self.token
            request = urllib.request.Request(url, headers=headers, method="GET")
            response = None
            try:
                try:
                    response = self.open(request, timeout=self.limits["request_timeout_seconds"])
                except urllib.error.HTTPError as error:
                    response = error
                status = response.status if hasattr(response, "status") else response.code
                self.events.append({"request": self.requests, "hop": hop, "host": host,
                                    "status": status, "authorization_sent": hop == 0 and bool(self.token)})
                if status in (301, 302, 303, 307, 308):
                    require(hop < self.limits["max_redirects"], "REDIRECT_COUNT_EXCEEDED")
                    location = response.headers.get("Location")
                    require(isinstance(location, str) and bool(location), "REDIRECT_LOCATION_MISSING")
                    url = urllib.parse.urljoin(url, location)
                    self.checked_url(url, initial=False)
                    continue
                require(status == 200, "HTTP_STATUS_" + str(status))
                encoding = response.headers.get("Content-Encoding", "identity")
                require(encoding in ("", "identity"), "HTTP_CONTENT_ENCODING_NOT_IDENTITY")
                length = response.headers.get("Content-Length")
                if length is not None:
                    require(length.isdigit() and int(length) <= maximum, "HTTP_CONTENT_LENGTH_EXCEEDED")
                count = 0
                destination.parent.mkdir(parents=True, exist_ok=True)
                with destination.open("xb") as stream:
                    while True:
                        self.deadline()
                        chunk = response.read(min(1024 * 1024, maximum - count + 1))
                        if not chunk:
                            break
                        count += len(chunk)
                        self.bytes += len(chunk)
                        require(count <= maximum, "HTTP_BODY_BUDGET_EXCEEDED")
                        require(self.bytes <= self.limits["max_download_bytes"], "TOTAL_DOWNLOAD_BUDGET_EXCEEDED")
                        stream.write(chunk)
                if length is not None:
                    require(count == int(length), "HTTP_CONTENT_LENGTH_MISMATCH")
                self.events[-1]["bytes"] = count
                return
            except (urllib.error.URLError, TimeoutError, OSError):
                raise RecoveryError("HTTP_TRANSPORT_FAILED") from None
            finally:
                if response is not None:
                    response.close()
        raise RecoveryError("REDIRECT_COUNT_EXCEEDED")


class ResourceStore:
    def __init__(self, root, spec, client, cache=None):
        self.root, self.spec, self.client = root, spec, client
        self.cache = Path(cache) if cache is not None else None
        self.observations, self.memo = [], {}

    def cache_file(self, expected):
        if self.cache is None:
            return None
        path = self.cache / expected["sha256"]
        if path.exists() or path.is_symlink():
            file_pin(path, expected)
            self.observations.append({"kind": "exact_local_cache", "pin": expected})
            return path
        return None

    def git_blob(self, expected):
        validate_pin(expected, allow_null=False)
        if expected["blob"] in self.memo:
            raw = self.memo[expected["blob"]]
            exact(raw, expected)
            return raw
        cached = self.cache_file(expected)
        if cached is not None:
            raw = cached.read_bytes()
        else:
            response = self.root / "wire" / ("git-" + expected["blob"] + ".json")
            url = "https://api.github.com/repos/" + self.spec["repository"] + "/git/blobs/" + expected["blob"]
            self.client.get(url, response, expected["bytes"] * 2 + 65536)
            body = parse_json(response.read_bytes())
            require(body.get("sha") == expected["blob"] and body.get("size") == expected["bytes"]
                    and body.get("encoding") == "base64", "GIT_RESPONSE_IDENTITY_MISMATCH")
            content = body.get("content")
            require(isinstance(content, str), "GIT_CONTENT_MISSING")
            try:
                raw = base64.b64decode(re.sub(r"[ \t\r\n]", "", content), validate=True)
            except (ValueError, UnicodeError):
                raise RecoveryError("INVALID_GIT_BASE64") from None
        exact(raw, expected)
        self.memo[expected["blob"]] = raw
        self.observations.append({"kind": "existing_git_blob", "pin": expected})
        return raw

    def opaque_object(self, locator, expected):
        opaque, parts, offset = locator["opaque"], [], 0
        validate_pin(opaque, allow_null=False)
        require(opaque["bytes"] <= self.spec["limits"]["max_opaque_bytes"], "OPAQUE_BUDGET_EXCEEDED")
        for part in locator["literal_parts"]:
            require(part["start"] == offset and part["end_exclusive"] - offset == part["pin"]["bytes"],
                    "LITERAL_PART_OFFSETS_MISMATCH")
            parts.append(self.git_blob(part["pin"]))
            offset = part["end_exclusive"]
        require(offset == opaque["bytes"], "LITERAL_PART_TOTAL_MISMATCH")
        text = b"".join(parts)
        exact(text, opaque)
        if "raw" in locator:
            require(locator["raw"]["sha256"] == expected["sha256"]
                    and locator["raw"]["bytes"] == expected["bytes"], "OPAQUE_RAW_BINDING_MISMATCH")
        return decode_existing_gzip_base64(text, expected, self.spec["limits"]["max_opaque_bytes"])

    def archive(self, entry):
        declaration, expected = entry["declaration"], entry["identity"]
        validate_pin(expected)
        key = "archive:" + expected["sha256"]
        if key in self.memo:
            return self.memo[key]
        require(declaration.get("sha256") == expected["sha256"], "ARCHIVE_DECLARATION_HASH_MISMATCH")
        require(expected["bytes"] <= declaration.get("download_limit_bytes", expected["bytes"]),
                "ARCHIVE_DECLARATION_LIMIT_EXCEEDED")
        cached = self.cache_file(expected)
        if cached is not None:
            path = cached
        else:
            path = self.root / "wire" / (expected["sha256"] + ".archive")
            kind = declaration["kind"]
            if kind == "artifact":
                artifact = declaration["artifact_id"]
                require(isinstance(artifact, int) and artifact > 0, "INVALID_ARTIFACT_ID")
                url = "https://api.github.com/repos/" + self.spec["repository"] + "/actions/artifacts/" + str(artifact) + "/zip"
            elif kind == "repository_file":
                commit = declaration["commit"]
                require(re.fullmatch(r"[0-9a-f]{40}", commit) is not None, "INVALID_ARCHIVE_COMMIT")
                member = member_name(declaration["path"])
                url = "https://api.github.com/repos/" + self.spec["repository"] + "/contents/" + urllib.parse.quote(member, safe="/") + "?ref=" + commit
            else:
                raise RecoveryError("UNSUPPORTED_ARCHIVE_ROUTE")
            self.client.get(url, path, expected["bytes"], accept="application/vnd.github.raw+json")
        actual = file_pin(path, expected)
        self.observations.append({"kind": "verified_original_archive", "declared": declaration,
                                  "expected": expected, "computed": actual})
        self.memo[key] = path
        return path


def same_complete_pair(left, right):
    return left["imports"] == right["imports"] and all(
        all(left[k][f] == right[k][f] for f in ("sha256", "bytes")) for k in ("source", "object"))


def compare_reuse(rows, current_rows):
    current = {r["module"]: r for r in current_rows}
    require(len(current) == len(current_rows), "DUPLICATE_CURRENT_MODULE")
    matched, absent, conflict = [], [], []
    for row in rows:
        name = row["module"]
        if name not in current:
            absent.append(name)
        elif same_complete_pair(row, current[name]):
            matched.append(name)
        else:
            conflict.append(name)
    return {"matching_modules": matched, "unshared_modules": absent, "conflicting_modules": conflict}


def validate_metadata(declared, template, spec, current=None):
    rows, seen = declared["parents"], set()
    require(len(rows) == spec["expected"]["parents"], "PARENT_COUNT_MISMATCH")
    require(template["parents"] == rows, "TEMPLATE_DECLARED_PARENTS_MISMATCH")
    require("parent_reuse" not in template, "TEMPLATE_HAS_UNBOUND_REUSE")
    project_edges, standard_edges = 0, 0
    for row in rows:
        require(set(row) == {"module", "source", "object", "imports", "locators", "native_authority"}, "PARENT_ROW_SHAPE_MISMATCH")
        name = row["module"]
        module_path(name)
        require(name not in seen, "DUPLICATE_DECLARED_MODULE")
        require(isinstance(row["imports"], list) and len(set(row["imports"])) == len(row["imports"]), "DUPLICATE_IMPORT")
        for dep in row["imports"]:
            module_path(dep)
            standard = dep in ("Std", "Lean", "Init") or dep.startswith("Init.")
            require(standard or dep in seen, "PARENT_GRAPH_NOT_TOPOLOGICAL")
            standard_edges += int(standard)
            project_edges += int(not standard)
        for kind in ("source", "object"):
            validate_pin(row[kind])
            require(row[kind]["bytes"] <= spec["limits"]["max_member_bytes"], "MEMBER_BUDGET_EXCEEDED")
            locator = row["locators"][kind]
            require(locator["kind"] in ("archive_member", "literal_utf8", "public_git_utf8_source_blob",
                                        "existing_gzip_base64_literal_parts"), "UNSUPPORTED_LOCATOR")
            if locator["kind"] == "archive_member":
                member_name(locator["member"])
                entry = spec["archives"].get(locator["archive_id"])
                require(entry is not None and entry["declaration"] == locator["archive"], "ARCHIVE_DECLARATION_CHANGED")
                validate_pin(entry["identity"])
                require(entry["identity"]["sha256"] == locator["archive"]["sha256"], "ARCHIVE_IDENTITY_CHANGED")
                require(locator["expected_member"] == row[kind], "MEMBER_IDENTITY_CHANGED")
            elif locator["kind"] == "literal_utf8":
                require(kind == "source", "LITERAL_OBJECT_FORBIDDEN")
                exact(locator["text"].encode("utf-8"), row[kind])
        require(bool(row["native_authority"]), "ORIGINAL_NATIVE_AUTHORITY_MISSING")
        seen.add(name)
    require(project_edges == spec["expected"]["project_edges"]
            and standard_edges == spec["expected"]["standard_edges"], "EDGE_COUNT_MISMATCH")
    for kind in ("source", "object"):
        require(sum(r[kind]["bytes"] for r in rows) == spec["expected"][kind + "_bytes"], "TOTAL_BYTES_MISMATCH")
    targets = template["targets"]
    require(len(targets) == 1 and targets[0]["module"] == declared["target"]
            and targets[0]["source"] == declared["target_source"]
            and targets[0]["imports"] == declared["required_imports"], "TARGET_IDENTITY_CHANGED")
    require(all(n in seen for n in declared["required_imports"]), "TARGET_IMPORT_UNBOUND")
    comparison = None
    if current is not None:
        comparison = compare_reuse(rows, current["parents"])
        require(comparison == spec["reuse"]["comparison"], "CURRENT_REUSE_COMPARISON_CHANGED")
    return comparison


def git_tree(files):
    """Compute Git tree IDs with mode100644 for readonly physical files."""
    root = {}
    for path, identity in files.items():
        pieces, node = member_name(path).split("/"), root
        for part in pieces[:-1]:
            require(part not in node or isinstance(node[part], dict), "TREE_FILE_DIRECTORY_COLLISION")
            node = node.setdefault(part, {})
        require(pieces[-1] not in node, "TREE_DUPLICATE_PATH")
        node[pieces[-1]] = identity["blob"]
    records = []
    def build(node, prefix):
        entries = []
        for name in sorted(node, key=lambda n: (n + ("/" if isinstance(node[n], dict) else "")).encode("utf-8")):
            value = node[name]
            directory = isinstance(value, dict)
            identity = build(value, prefix + name + "/") if directory else value
            mode = "40000" if directory else "100644"
            entries.append(mode.encode() + b" " + name.encode("utf-8") + b"\0" + bytes.fromhex(identity))
        raw = b"".join(entries)
        identity = hashlib.sha1(b"tree " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        records.append({"path": prefix.rstrip("/"), "tree": identity, "entries": len(entries)})
        return identity
    identity = build(root, "")
    return {"root": identity, "directories": records, "files": len(files)}


class Recovery:
    def __init__(self, root, spec, declared, template, current, store):
        self.root, self.spec, self.declared, self.template = root, spec, declared, template
        self.current, self.store = current, store
        self.bound = copy.deepcopy(declared["parents"])
        self.observed, self.bindings, self.member_events = {}, [], []
        self.phase = "metadata"

    def consume(self, index, kind, raw, provenance):
        row = self.declared["parents"][index]
        key = (row["module"], kind)
        require(key not in self.observed, "DUPLICATE_PHYSICAL_RESTORATION")
        actual = exact(raw, row[kind])
        if kind == "source":
            require(lean_imports(raw) == row["imports"], "SOURCE_IMPORT_GRAPH_CHANGED")
        relative = ("sources/" if kind == "source" else "lib/") + module_path(row["module"]) + (".lean" if kind == "source" else ".olean")
        write_new(self.root / "parents" / relative, raw, row[kind])
        self.observed[key] = actual
        self.bound[index][kind] = actual
        self.bindings.append({"module": row["module"], "kind": kind, "path": "parents/" + relative,
                              "declared": row[kind], "computed": actual,
                              "git_id_status": "NEWLY_BOUND_FROM_VERIFIED_ORIGINAL_BYTES" if row[kind].get("blob") is None else "DECLARED_IDENTITY_VERIFIED",
                              "provenance": provenance})

    def restore_reuse(self, comparison):
        if self.current is None:
            return set()
        self.phase = "exact_current_reuse"
        reuse = self.spec["reuse"]
        path = self.store.archive(reuse["archive"])
        prefix, raw_report = zip_metadata(path, "evidence/materialization.json",
                                           self.spec["limits"]["max_metadata_bytes"], self.spec["limits"])
        report = parse_json(raw_report)
        require(report["status"] == "PASSED", "CURRENT_DONOR_NOT_PASSED")
        require(report["configuration"] == self.spec["inputs"]["current_provider_config"], "CURRENT_DONOR_CONFIGURATION_CHANGED")
        expected_rows = [{k: r[k] for k in ("module", "source", "object", "imports")} for r in self.current["parents"]]
        require(report["rows"] == expected_rows, "CURRENT_DONOR_ROWS_CHANGED")
        write_new(self.root / "evidence" / "current-original-materialization.json", raw_report)
        chosen = set(comparison["matching_modules"])
        requests, destinations = {}, {}
        for index, row in enumerate(self.declared["parents"]):
            if row["module"] not in chosen:
                continue
            for kind, folder, suffix in (("source", "sources", ".lean"), ("object", "lib", ".olean")):
                name = prefix + "parents/" + folder + "/" + module_path(row["module"]) + suffix
                requests[name] = row[kind]
                destinations[name] = (index, kind)
        selected = select_zip(path, requests, self.spec["limits"])
        for name, raw in selected.items():
            index, kind = destinations[name]
            self.consume(index, kind, raw, {"kind": "EXACT_COMPLETE_PAIR_AND_IMPORT_REUSE",
                         "archive": reuse["archive"]["identity"], "member": name,
                         "original_materialization": pin(raw_report),
                         "original_configuration": self.spec["inputs"]["current_provider_config"]})
        return chosen

    def restore_originals(self, chosen):
        self.phase = "original_selected_members"
        groups, direct = {}, []
        for index, row in enumerate(self.declared["parents"]):
            if row["module"] in chosen:
                continue
            for kind in ("source", "object"):
                locator = row["locators"][kind]
                if locator["kind"] == "archive_member":
                    group = groups.setdefault(locator["archive_id"], {})
                    name = member_name(locator["member"])
                    if name in group:
                        require(group[name]["expected"]["sha256"] == row[kind]["sha256"]
                                and group[name]["expected"]["bytes"] == row[kind]["bytes"], "SHARED_MEMBER_IDENTITY_CONFLICT")
                        group[name]["consumers"].append((index, kind))
                    else:
                        group[name] = {"expected": row[kind], "consumers": [(index, kind)]}
                else:
                    direct.append((index, kind))
        for archive_id, members in groups.items():
            entry = self.spec["archives"][archive_id]
            path = self.store.archive(entry)
            requests = {name: value["expected"] for name, value in members.items()}
            format_name = entry["declaration"]["format"]
            if format_name == "zip":
                selected = select_zip(path, requests, self.spec["limits"])
            elif format_name in ("tar", "tar.gz"):
                selected = select_tar(path, requests, self.spec["limits"])
            else:
                raise RecoveryError("UNSUPPORTED_ARCHIVE_FORMAT")
            for name, raw in selected.items():
                for index, kind in members[name]["consumers"]:
                    self.consume(index, kind, raw, {"kind": "ORIGINAL_ARCHIVE_SELECTED_MEMBER",
                                 "archive_id": archive_id, "archive": entry["identity"], "member": name,
                                 "archive_size_authority": entry.get("size_authority")})
            self.member_events.append({"archive_id": archive_id, "selected_members": len(selected),
                                       "selected_bytes": sum(len(r) for r in selected.values())})
        self.phase = "original_literal_transports"
        for index, kind in direct:
            row = self.declared["parents"][index]
            locator = row["locators"][kind]
            route = locator["kind"]
            if route == "literal_utf8":
                raw = locator["text"].encode("utf-8")
            elif route == "public_git_utf8_source_blob":
                raw = self.store.git_blob(locator["pin"])
            elif route == "existing_gzip_base64_literal_parts":
                raw = self.store.opaque_object(locator, row[kind])
            else:
                raise RecoveryError("UNSUPPORTED_DIRECT_ROUTE")
            self.consume(index, kind, raw, {"kind": route, "original_locator_preserved_in_declared_map": True})

    def finalize(self, comparison):
        self.phase = "complete_donor_binding"
        expected_files = {}
        for index, row in enumerate(self.bound):
            for kind, folder, suffix in (("source", "sources", ".lean"), ("object", "lib", ".olean")):
                require((row["module"], kind) in self.observed, "INCOMPLETE_PHYSICAL_CONTEXT")
                path = folder + "/" + module_path(row["module"]) + suffix
                expected_files[path] = row[kind]
                actual_path = self.root / "parents" / path
                regular(actual_path, independent=True, readonly=True)
                file_pin(actual_path, row[kind])
            original = self.declared["parents"][index]
            require(all(row[k] == original[k] for k in ("module", "imports", "locators", "native_authority")),
                    "HISTORICAL_AUTHORITY_CHANGED")
        found = set()
        for path in (self.root / "parents").rglob("*"):
            if path.is_symlink():
                raise RecoveryError("DONOR_SYMLINK")
            if path.is_file():
                found.add(path.relative_to(self.root / "parents").as_posix())
            else:
                require(path.is_dir(), "DONOR_SPECIAL_FILE")
        require(found == set(expected_files), "DONOR_TREE_HAS_MISSING_OR_EXTRA_FILES")
        bound_map = copy.deepcopy(self.declared)
        bound_map["parents"] = self.bound
        bound_map["physical_binding"] = {"status": "EXACT_ORIGINAL_BYTES_BOUND_NO_PROOF_EXECUTION",
                                         "declared_map": self.spec["inputs"]["declared_map"]}
        map_pin = write_new(self.root / "evidence" / "bound-parent-map.json", canonical_json(bound_map))
        delta = []
        for index, (old, new) in enumerate(zip(self.declared["parents"], self.bound)):
            for kind in ("source", "object"):
                require(old[kind]["sha256"] == new[kind]["sha256"] and old[kind]["bytes"] == new[kind]["bytes"],
                        "DECLARED_CONTENT_IDENTITY_CHANGED")
                if old[kind].get("blob") is None:
                    delta.append({"path": "/parents/" + str(index) + "/" + kind + "/blob",
                                  "module": old["module"], "before": None, "after": new[kind]["blob"],
                                  "basis": "SHA256_AND_SIZE_VERIFIED_ORIGINAL_BYTES"})
                else:
                    require(old[kind]["blob"] == new[kind]["blob"], "DECLARED_GIT_ID_CHANGED")
        binding_pin = write_new(self.root / "evidence" / "physical-bindings.json", canonical_json(self.bindings))
        delta_pin = write_new(self.root / "evidence" / "declared-to-bound-delta.json", canonical_json({
            "schema": "p196.recovery195.declared_to_bound.v1", "changes": delta,
            "unchanged": ["all SHA256 values", "all byte sizes", "all nonnull Git IDs", "all module order",
                          "all imports", "all original locators", "all native authorities", "all target fields"],
            "declared_map": self.spec["inputs"]["declared_map"]}))
        tree = git_tree(expected_files)
        tree_pin = write_new(self.root / "evidence" / "donor-tree.json", canonical_json({
            "schema": "p196.recovery195.physical_tree.v1", "root": "parents", "git": tree,
            "files": [{"path": p, "mode": "100644", "filesystem_mode": "0444", "nlink": 1,
                       "pin": identity} for p, identity in sorted(expected_files.items())]}))
        base = copy.deepcopy(self.template)
        base["parents"] = self.bound
        require(all(base[k] == self.template[k] for k in self.template if k != "parents"), "TARGET_TEMPLATE_CHANGED")
        config_pin = write_new(self.root / "bound-donor-inputs.json", canonical_json(base))
        report = {"schema": "p196.recovery195.physical_materialization.v1", "status": "PASSED",
                  "qualification": "PHYSICAL_RECOVERY_ONLY_ORIGINAL_NATIVE_AUTHORITIES_RETAINED",
                  "configuration": config_pin, "declared_configuration": self.spec["inputs"]["target_template"],
                  "declared_map": self.spec["inputs"]["declared_map"],
                  "rows": [{k: r[k] for k in ("module", "source", "object", "imports")} for r in self.bound],
                  "bound_map": map_pin, "physical_bindings": binding_pin, "field_delta": delta_pin,
                  "donor_tree": tree_pin, "parents": len(self.bound), "files": len(expected_files),
                  "newly_bound_git_ids": len(delta), "current_comparison": comparison,
                  "archive_observations": self.store.observations, "selected_archive_members": self.member_events,
                  "http_events": self.store.client.events,
                  "historical_context_conflicts": self.declared.get("explicit_context_conflicts", []),
                  "provider_compilations": 0, "provider_replays": 0, "proof_invocations": 0,
                  "new_object_encodings": 0, "archive_recompressions": 0, "actual196_resolved": False}
        report_pin = write_new(self.root / "evidence" / "materialization.json", canonical_json(report))
        final = copy.deepcopy(base)
        final["parent_reuse"] = {"materialization": report_pin, "configuration": config_pin,
                                 "original_materialization_status": "PASSED", "accepted_parent_pairs": len(self.bound),
                                 "qualification": "Exact physical donor; original provider native authorities unchanged. No provider proof executed by this helper."}
        final_pin = write_new(self.root / "bound-native-inputs.json", canonical_json(final))
        completion = {"schema": "p196.recovery195.completion.v1", "status": "PHYSICAL_RECOVERY_PASSED_TARGET_NOT_EXECUTED",
                      "donor_root": str(self.root), "configuration": final_pin, "materialization": report_pin,
                      "bound_donor_configuration": config_pin, "declared_map": self.spec["inputs"]["declared_map"],
                      "unchanged_driver": self.spec["unchanged_driver"], "pairs": len(self.bound),
                      "proof_invocations": 0, "new_object_encodings": 0, "target_native_status": "NOT_EXECUTED"}
        write_new(self.root / "evidence" / "completion.json", canonical_json(completion))
        return completion

    def run(self):
        comparison = validate_metadata(self.declared, self.template, self.spec, self.current)
        chosen = self.restore_reuse(comparison)
        self.restore_originals(chosen)
        return self.finalize(comparison)


def load_input(path, expected):
    regular(path)
    raw = path.read_bytes()
    exact(raw, expected)
    return raw, parse_json(raw)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--spec", type=Path, required=True)
    parser.add_argument("--spec-sha256", required=True)
    parser.add_argument("--declared-map", type=Path, required=True)
    parser.add_argument("--target-template", type=Path, required=True)
    parser.add_argument("--current-provider-config", type=Path)
    parser.add_argument("--cache-dir", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--root-authorized-restoration", action="store_true")
    args = parser.parse_args(argv)
    require(args.root_authorized_restoration, "ROOT_RESTORATION_AUTHORIZATION_FLAG_REQUIRED")
    require(args.output.is_absolute(), "OUTPUT_MUST_BE_ABSOLUTE")
    require(not args.output.exists() and not args.output.is_symlink(), "OUTPUT_ALREADY_EXISTS")
    raw_spec = args.spec.read_bytes()
    require(hashlib.sha256(raw_spec).hexdigest() == args.spec_sha256, "SPEC_SHA256_MISMATCH")
    spec = parse_json(raw_spec)
    require(spec["schema"] == "p196.cap195.physical_recovery_spec.v1", "SPEC_SCHEMA_MISMATCH")
    declared_raw, declared = load_input(args.declared_map, spec["inputs"]["declared_map"])
    template_raw, template = load_input(args.target_template, spec["inputs"]["target_template"])
    current_raw, current = None, None
    if args.current_provider_config is not None:
        current_raw, current = load_input(args.current_provider_config, spec["inputs"]["current_provider_config"])
    validate_metadata(declared, template, spec, current)
    args.output.mkdir(parents=True, exist_ok=False)
    client = HttpClient(spec["repository"], spec["limits"], token=os.environ.get("GH_TOKEN"))
    store = ResourceStore(args.output, spec, client, args.cache_dir)
    recovery = Recovery(args.output, spec, declared, template, current, store)
    try:
        write_new(args.output / "declared" / "recovery-spec.json", raw_spec)
        write_new(args.output / "declared" / "parent-map.json", declared_raw)
        write_new(args.output / "declared" / "target-template.json", template_raw)
        if current_raw is not None:
            write_new(args.output / "declared" / "current-provider-config.json", current_raw)
        result = recovery.run()
        print(json.dumps(result, ensure_ascii=False))
        return 0
    except Exception as error:
        code = error.code if isinstance(error, RecoveryError) else type(error).__name__
        failure = {"schema": "p196.recovery195.failure.v1", "status": "FAILED_PHYSICAL_RECOVERY",
                   "phase": recovery.phase, "error_code": code, "completed_files": len(recovery.observed),
                   "http_events": client.events, "proof_invocations": 0, "new_object_encodings": 0,
                   "partial_files_retained": True, "accepted_success_manifest": False}
        path = args.output / "evidence" / "failure.json"
        if not path.exists():
            write_new(path, canonical_json(failure))
        print(json.dumps(failure), file=sys.stderr)
        return 1


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except RecoveryError as error:
        print(json.dumps({"status": "FAILED_PREFLIGHT", "error_code": error.code}), file=sys.stderr)
        raise SystemExit(2)

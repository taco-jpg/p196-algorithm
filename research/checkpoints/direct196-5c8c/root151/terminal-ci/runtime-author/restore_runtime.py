#!/usr/bin/env python3
"""Restore only the exact exported Lean 4.19.0 runtime; execute no binaries."""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import posixpath
import re
import ssl
import stat
import tarfile
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile
import zlib

import native_common as common
from native_common import require, identity, unique_json, atomic_json, safe_member

REPOSITORY = "taco-jpg/p196-algorithm"
ARTIFACT_ID = 17786433755
RUN_ID = 51633588102
ARTIFACT_NAME = "p196-native-runtime-51633588102-1"
EXPORT_HEAD = "f4f212529c90473e67ab365a992af37a9d9d5df9"
ZIP_BYTES = 563141676
ZIP_SHA256 = "5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8"
EXPORTER_GIT = "c89380bda834ac4ea01b81a28ca712642d964e1d"
OFFICIAL_PIN = {
    "bytes": 998707,
    "sha256": "0731067ccc520c6882651ddc8386d1dbb8b9f34634a991a0192d4a3a3ee80283",
    "git_blob": "d392341c9f9b15cef158bac0b339345a934ddbd8"}
OFFICIAL_CANONICAL_SHA256 = "7252991ee8d094c81d794a07b8f5e2aa6cc83f795416d84df1ef306f4e0bdb12"
COMMON_PIN = {"bytes":14539,"sha256":"9aa2e7a90c548e6366eeea0be427d490fdc200244f8e4d7aa3bd81029dc1b160","git_blob":"f11b611f6815f44ae6f966712e0df0a22e49fc83"}
LEAN_SHA256 = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_SHA256 = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
CHECKER_BYTES = 154840392
CHECKER_REVISION = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
TOOLCHAIN = "leanprover/lean4:v4.19.0"
CHECKER_MEMBER = "runtime/checker/.lake/build/bin/lean4checker"
MAX_COMPRESSED_TAR = 1024**3
MAX_UNCOMPRESSED_TAR = 8 * 1024**3
MAX_MEMBERS = 20000
MAX_MANIFEST = 32 * 1024**2
MAX_RECEIPT = 1024**2
MAX_API_JSON = 2 * 1024**2
CHUNK = 1024**2
HEX64 = re.compile(r"[0-9a-f]{64}\Z")
HISTORICAL_QUALIFICATION = (
    "The original overall workflow failed a catalog check after its successful "
    "PASS_TOOL_EXPORT runtime export. This restoration supplies no proof acceptance.")

class Budget:
    def __init__(self, deadline):
        require(type(deadline) is int, "Tooling deadline must be monotonic nanoseconds")
        now = time.monotonic_ns()
        require(deadline > now, "Tooling deadline already expired")
        self.deadline = min(deadline, now + 1200 * 10**9)

    def tick(self):
        require(time.monotonic_ns() < self.deadline, "Runtime restoration tooling deadline exceeded")

    def timeout(self):
        self.tick()
        return max(0.001, min(30.0, (self.deadline - time.monotonic_ns()) / 10**9))

def _integer(value, low, high, label):
    require(type(value) is int and low <= value <= high, "Invalid " + label)
    return value

def _sha(value, label):
    require(isinstance(value, str) and HEX64.fullmatch(value), "Invalid " + label)
    return value

def _path(name):
    require(isinstance(name, str) and name not in ("", ".")
            and not any(ord(c) < 32 or ord(c) == 127 for c in name),
            "Invalid runtime archive path")
    value = safe_member(name)
    require(all(p != ".git" and not p.startswith("P196") for p in value.parts),
            "Excluded project or Git metadata path in runtime archive")
    return value

def _inside_link(name, target):
    require(isinstance(target, str) and target and "\\" not in target
            and "\0" not in target and not target.startswith("/")
            and not any(ord(c) < 32 or ord(c) == 127 for c in target),
            "Invalid relative runtime symlink")
    joined = posixpath.normpath(posixpath.join(posixpath.dirname(name), target))
    _path(joined)
    return joined

def _root(value):
    value = Path(value).absolute()
    require(value.is_dir() and not value.is_symlink()
            and value.resolve(strict=True) == value, "Runtime input root is not a real directory")
    return value

def _new_directory(path):
    path.mkdir(mode=0o700)
    require(path.is_dir() and not path.is_symlink(), "Runtime directory creation failed")
    return path

def _parents(path, root):
    relative = path.relative_to(root)
    current = root
    for part in relative.parts[:-1]:
        current = current / part
        if current.exists():
            require(current.is_dir() and not current.is_symlink(), "Unsafe runtime destination parent")
        else:
            current.mkdir(mode=0o755)

def _read_regular(path, maximum, budget):
    budget.tick()
    info = path.lstat()
    require(stat.S_ISREG(info.st_mode) and info.st_size <= maximum, "Invalid bounded metadata file")
    pieces, total = [], 0
    with path.open("rb") as stream:
        while True:
            budget.tick()
            block = stream.read(min(CHUNK, maximum + 1 - total))
            if not block:
                break
            total += len(block)
            require(total <= maximum, "Metadata size limit exceeded")
            pieces.append(block)
    require(total == info.st_size, "Metadata changed while reading")
    return b"".join(pieces)

def _fingerprint(path, budget):
    info = path.lstat()
    require(stat.S_ISREG(info.st_mode), "Runtime file is not regular")
    digest, count = hashlib.sha256(), 0
    with path.open("rb") as stream:
        while True:
            budget.tick()
            block = stream.read(CHUNK)
            if not block:
                break
            digest.update(block)
            count += len(block)
            require(count <= info.st_size, "Runtime file grew while hashing")
    after = path.lstat()
    require(count == info.st_size and (after.st_dev, after.st_ino, after.st_size,
            after.st_mtime_ns, after.st_ctime_ns) ==
            (info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns),
            "Runtime file changed while hashing")
    return {"bytes": count, "sha256": digest.hexdigest(),
            "permissions": stat.S_IMODE(info.st_mode)}

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def _open_once(opener, url, headers, budget):
    budget.tick()
    request = urllib.request.Request(url, headers=headers, method="GET")
    try:
        return opener.open(request, timeout=budget.timeout())
    except urllib.error.HTTPError as error:
        return error
    except Exception:
        raise RuntimeError("Runtime artifact request failed; URL and credentials withheld") from None

def _network_chunk(response, budget):
    budget.tick()
    # Standard urllib HTTPResponse transports expose this socket. Updating the
    # per-read timeout prevents a late read from inheriting an earlier budget.
    socket = getattr(getattr(getattr(response, "fp", None), "raw", None), "_sock", None)
    if socket is not None:
        socket.settimeout(budget.timeout())
    try:
        block = response.read1(CHUNK)
    except Exception:
        raise RuntimeError("Runtime artifact read failed; transport details withheld") from None
    budget.tick()
    return block

def _response_bytes(response, maximum, budget):
    pieces, count = [], 0
    while True:
        block = _network_chunk(response, budget)
        if not block:
            break
        count += len(block)
        require(count <= maximum, "Runtime API response exceeds bound")
        pieces.append(block)
    return b"".join(pieces)

def _storage_url(url):
    parsed = urllib.parse.urlsplit(url)
    require(parsed.scheme == "https" and parsed.hostname and parsed.port in (None, 443)
            and parsed.username is None and parsed.password is None and not parsed.fragment,
            "Unsafe artifact redirect")
    host = parsed.hostname.lower()
    allowed = (host.endswith(".blob.core.windows.net")
               or host.endswith(".actions.githubusercontent.com")
               or host.endswith(".githubusercontent.com")
               or host.endswith(".s3.amazonaws.com")
               or re.fullmatch(r"[a-z0-9.-]+\.s3[.-][a-z0-9-]+\.amazonaws\.com", host))
    require(bool(allowed), "Unapproved artifact storage origin")
    return url

def _download(destination, budget):
    token = os.environ.get("TERMINAL_ACTIONS_TOKEN")
    require(isinstance(token, str) and token and token == token.strip()
            and all(32 < ord(c) < 127 for c in token),
            "Readonly TERMINAL_ACTIONS_TOKEN is unavailable")
    opener = urllib.request.build_opener(
        urllib.request.ProxyHandler({}), NoRedirect(),
        urllib.request.HTTPSHandler(context=ssl.create_default_context()))
    common_headers = {"User-Agent": "p196-exact-runtime-restorer",
                      "Accept-Encoding": "identity"}
    api_headers = {**common_headers, "Authorization": "Bearer " + token,
                   "Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28"}
    base = "https://api.github.com/repos/" + REPOSITORY + "/actions/artifacts/" + str(ARTIFACT_ID)
    response = _open_once(opener, base, api_headers, budget)
    try:
        require(response.status == 200, "Pinned runtime artifact metadata is unavailable")
        require(response.headers.get("Content-Encoding", "identity") == "identity",
                "Unexpected API content encoding")
        raw_metadata = _response_bytes(response, MAX_API_JSON, budget)
    finally:
        response.close()
    metadata = unique_json(raw_metadata)
    require(isinstance(metadata, dict), "Runtime artifact metadata is not an object")
    require(metadata.get("id") == ARTIFACT_ID and metadata.get("name") == ARTIFACT_NAME
            and metadata.get("size_in_bytes") == ZIP_BYTES and metadata.get("expired") is False,
            "Pinned runtime artifact identity or availability mismatch")
    run = metadata.get("workflow_run")
    require(isinstance(run, dict) and run.get("id") == RUN_ID
            and run.get("head_sha") == EXPORT_HEAD, "Pinned export run or head mismatch")
    declared = metadata.get("digest")
    require(declared is None or declared == "sha256:" + ZIP_SHA256,
            "Artifact API digest differs from exact ZIP pin")
    observed = {
        "artifact_id": ARTIFACT_ID, "name": ARTIFACT_NAME, "bytes": ZIP_BYTES,
        "expired": False, "digest": declared, "run_id": RUN_ID, "head_sha": EXPORT_HEAD,
        "metadata_identity": identity(raw_metadata),
        "created_at": metadata.get("created_at"), "expires_at": metadata.get("expires_at"),
        "historical_workflow_qualification": HISTORICAL_QUALIFICATION}
    url, headers, response, redirects = base + "/zip", api_headers, None, 0
    try:
        while True:
            response = _open_once(opener, url, headers, budget)
            if response.status in (301, 302, 303, 307, 308):
                location = response.headers.get("Location")
                require(isinstance(location, str) and location, "Artifact redirect lacks destination")
                require(redirects < 5, "Too many artifact redirects")
                next_url = _storage_url(urllib.parse.urljoin(url, location))
                response.close()
                response = None
                url = next_url
                # Authorization is removed permanently at the first redirect.
                headers = common_headers
                redirects += 1
                continue
            require(response.status == 200, "Exact runtime artifact download failed")
            require(response.headers.get("Content-Encoding", "identity") == "identity",
                    "Unexpected artifact content encoding")
            declared_length = response.headers.get("Content-Length")
            if declared_length is not None:
                require(declared_length.isdecimal() and int(declared_length) == ZIP_BYTES,
                        "Runtime artifact Content-Length mismatch")
            digest, count = hashlib.sha256(), 0
            with destination.open("xb") as stream:
                while True:
                    block = _network_chunk(response, budget)
                    if not block:
                        break
                    count += len(block)
                    require(count <= ZIP_BYTES, "Runtime ZIP exceeds its exact byte pin")
                    digest.update(block)
                    stream.write(block)
                stream.flush()
                os.fsync(stream.fileno())
            require(count == ZIP_BYTES and digest.hexdigest() == ZIP_SHA256,
                    "Runtime artifact ZIP identity mismatch")
            destination.chmod(0o400)
            observed["download"] = {"bytes": count, "sha256": digest.hexdigest(),
                                    "redirect_count": redirects,
                                    "cross_origin_authorization_forwarded": False}
            budget.tick()
            return observed
    finally:
        if response is not None:
            response.close()
        # Never include authentication or signed URLs in any receipt or exception.
        token = None


def _official_inventory(official):
    require(isinstance(official, dict), "Official runtime manifest is not an object")
    canonical = json.dumps(official, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("ascii")
    require(hashlib.sha256(canonical).hexdigest() == OFFICIAL_CANONICAL_SHA256,
            "Official runtime manifest semantic identity changed")
    require(official.get("schema") == "p196-official-lean419-runtime-archive-v1"
            and official.get("status") == "PASS_FIXED_RELEASE_BINARY_AND_FILE_INVENTORY"
            and official.get("release") == "v4.19.0", "Unexpected official runtime manifest")
    files = official.get("files")
    require(isinstance(files, list) and len(files) == 4617, "Official runtime file count mismatch")
    rows = {}
    for row in files:
        require(isinstance(row, dict), "Invalid official runtime row")
        name = row.get("path")
        _path(name)
        require(name not in rows, "Duplicate official runtime path")
        require(row.get("type") in ("file", "symlink"), "Invalid official runtime row type")
        if row["type"] == "file":
            _integer(row.get("bytes"), 0, MAX_UNCOMPRESSED_TAR, "official file size")
            _integer(row.get("mode"), 0, 0o777, "official file mode")
            _sha(row.get("sha256"), "official file hash")
        else:
            _inside_link(name, row.get("target"))
        rows[name] = row
    require(sum(x["type"] == "file" for x in rows.values()) == 4605
            and sum(x["type"] == "symlink" for x in rows.values()) == 12,
            "Official regular-file or symlink count mismatch")
    require(rows["bin/lean"]["sha256"] == LEAN_SHA256
            and official["pinned_executables"]["bin/lean"] == LEAN_SHA256,
            "Official compiler pin mismatch")
    return rows

def _official_link(name, rows):
    visited, current = [], name
    while True:
        require(current in rows and current not in visited, "Dangling or cyclic official symlink")
        visited.append(current)
        row = rows[current]
        if row["type"] == "file":
            return current, visited
        require(len(visited) <= 13, "Official symlink chain exceeds fixed inventory")
        current = _inside_link(current, row["target"])

def _zip_metadata(archive, downloads, evidence, budget):
    require(not archive.is_symlink(), "Runtime ZIP became a symlink")
    archive_identity = _fingerprint(archive, budget)
    require(archive_identity["bytes"] == ZIP_BYTES and archive_identity["sha256"] == ZIP_SHA256,
            "Runtime ZIP changed before inspection")
    expected = {"runtime_manifest.json": MAX_MANIFEST,
                "export_receipt.json": MAX_RECEIPT,
                "runtime.tar.gz": MAX_COMPRESSED_TAR}
    saved = {}
    with zipfile.ZipFile(archive, "r") as reader:
        entries = reader.infolist()
        require(len(entries) == 3 and {r.filename for r in entries} == set(expected),
                "Runtime ZIP must contain exactly the three exporter leaves")
        for row in entries:
            _path(row.filename)
            require(not row.is_dir() and not row.flag_bits & 1
                    and row.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                    "Unsupported runtime ZIP member")
            mode = row.external_attr >> 16
            require(stat.S_IFMT(mode) in (0, stat.S_IFREG), "Nonregular runtime ZIP member")
            _integer(row.file_size, 0, expected[row.filename], "runtime ZIP member size")
            _integer(row.compress_size, 0, ZIP_BYTES, "runtime ZIP compressed size")
        infos = {r.filename: r for r in entries}
        for name in ("export_receipt.json", "runtime_manifest.json", "runtime.tar.gz"):
            destination = (evidence if name.endswith(".json") else downloads) / name
            digest, count = hashlib.sha256(), 0
            with reader.open(infos[name], "r") as inp, destination.open("xb") as out:
                while True:
                    budget.tick()
                    block = inp.read(CHUNK)
                    if not block:
                        break
                    count += len(block)
                    require(count <= infos[name].file_size and count <= expected[name],
                            "Runtime ZIP member expanded beyond declared bound")
                    digest.update(block)
                    out.write(block)
                out.flush()
                os.fsync(out.fileno())
            require(count == infos[name].file_size, "Truncated runtime ZIP member")
            destination.chmod(0o400)
            saved[name] = {"path": str(destination), "bytes": count,
                           "sha256": digest.hexdigest(), "zip_crc32": infos[name].CRC}
    receipt = unique_json(_read_regular(evidence / "export_receipt.json", MAX_RECEIPT, budget))
    manifest = unique_json(_read_regular(evidence / "runtime_manifest.json", MAX_MANIFEST, budget))
    require(isinstance(receipt, dict) and isinstance(manifest, dict), "Invalid exported runtime metadata")
    require(receipt.get("status") == "PASS_TOOL_EXPORT"
            and receipt.get("p196_compilations") == 0 and receipt.get("p196_replays") == 0
            and receipt.get("proof_acceptance_credit") == 0,
            "Original runtime export is not the required proof-free successful capture")
    for obj in (receipt, manifest):
        require(obj.get("toolchain") == TOOLCHAIN and obj.get("checker_commit") == CHECKER_REVISION
                and obj.get("lean_sha256") == LEAN_SHA256
                and obj.get("checker_sha256") == CHECKER_SHA256, "Exported runtime provenance mismatch")
    require(receipt.get("manifest_sha256") == saved["runtime_manifest.json"]["sha256"]
            and receipt.get("bundle_sha256") == saved["runtime.tar.gz"]["sha256"]
            and receipt.get("bundle_bytes") == saved["runtime.tar.gz"]["bytes"],
            "Export receipt does not bind the exact manifest and bundle")
    require(manifest.get("schema") == "p196-runtime-export-v1"
            and manifest.get("purpose") == "TOOL_RECOVERY_ONLY"
            and manifest.get("lean_path") == "runtime/toolchain/bin/lean"
            and manifest.get("checker_path") == CHECKER_MEMBER
            and manifest.get("p196_compilations") == 0 and manifest.get("p196_replays") == 0
            and manifest.get("git_metadata_excluded") is True
            and manifest.get("source_checkout") == {"commit": CHECKER_REVISION, "tracked_changes": []}
            and manifest.get("host_libraries_policy") ==
                "preserved for provenance; no host-library substitution",
            "Export manifest scope or checker source provenance mismatch")
    host = manifest.get("host")
    require(isinstance(host, dict) and host.get("system") == "Linux"
            and host.get("machine") == "x86_64", "Exported runtime platform mismatch")
    _sha(manifest.get("control_sha256"), "original export control hash")
    return receipt, manifest, saved

def _export_inventory(receipt, manifest, official_rows):
    files = manifest.get("files")
    require(isinstance(files, list) and 0 < len(files) <= MAX_MEMBERS,
            "Runtime export member count exceeds bound")
    rows, regular_total = {}, 0
    prefixes = ("runtime/toolchain/", "runtime/checker/", "runtime/system-libraries/")
    for row in files:
        require(isinstance(row, dict), "Runtime export row is not an object")
        name = row.get("path")
        _path(name)
        require(name not in rows and name.startswith(prefixes), "Duplicate or out-of-scope runtime member")
        kind = row.get("type")
        require(kind in ("file", "directory", "symlink"), "Unsupported exported runtime type")
        if kind in ("file", "directory"):
            _integer(row.get("mode"), 0, 0o777, "exported member mode")
        if kind == "file":
            regular_total += _integer(row.get("bytes"), 0, MAX_UNCOMPRESSED_TAR, "exported file size")
            require(regular_total <= MAX_UNCOMPRESSED_TAR, "Exported regular bytes exceed bound")
            _sha(row.get("sha256"), "exported file hash")
        elif kind == "symlink":
            target = _inside_link(name, row.get("target"))
            area = next(prefix[:-1] for prefix in prefixes if name.startswith(prefix))
            require(target == area or target.startswith(area + "/"),
                    "Exported symlink escapes its runtime area")
        rows[name] = row
    require(receipt.get("file_records") == len(rows)
            and receipt.get("regular_files") == sum(r["type"] == "file" for r in rows.values())
            and receipt.get("uncompressed_regular_bytes") == regular_total,
            "Export receipt inventory totals mismatch")
    for name, row in rows.items():
        parent = posixpath.dirname(name)
        while parent.startswith("runtime/"):
            require(parent not in rows or rows[parent]["type"] == "directory",
                    "Runtime file or symlink used as another member's parent")
            parent = posixpath.dirname(parent)
        if row["type"] == "symlink":
            target = _inside_link(name, row["target"])
            require(target in ("runtime/toolchain", "runtime/checker", "runtime/system-libraries")
                    or target in rows and rows[target]["type"] in ("file", "directory"),
                    "Exported flattened link does not resolve directly to an inventoried target")
    tool_rows = {name[len("runtime/toolchain/"):]: row for name, row in rows.items()
                 if name.startswith("runtime/toolchain/") and row["type"] != "directory"}
    require(set(tool_rows) == set(official_rows),
            "Exported toolchain is not exactly the official regular-and-link inventory")
    links = []
    for name, official in official_rows.items():
        row = tool_rows[name]
        require(row["type"] == official["type"], "Official/exported member type mismatch")
        if official["type"] == "file":
            require(all(row[k] == official[k] for k in ("bytes", "sha256", "mode")),
                    "Exported file differs from its exact official pin")
        else:
            terminal, chain = _official_link(name, official_rows)
            expected_flat = posixpath.relpath(terminal, posixpath.dirname(name))
            require(row.get("source_target") == official["target"] and row["target"] == expected_flat,
                    "Exported link is not the resolved equivalent of the original official link")
            links.append({"path": name, "official_target": official["target"],
                          "exported_target": row["target"], "resolved_path": terminal,
                          "official_chain": chain, "resolved_file": {
                              k: official_rows[terminal][k] for k in ("bytes", "sha256")}})
    checker = rows.get(CHECKER_MEMBER)
    require(isinstance(checker, dict) and checker.get("type") == "file"
            and checker.get("bytes") == CHECKER_BYTES and checker.get("sha256") == CHECKER_SHA256
            and checker.get("mode") == 0o755, "Official same-object checker pin or mode mismatch")
    return rows, links

def _inflate(bundle, destination, budget):
    decoder = zlib.decompressobj(31)
    total, compressed, digest = 0, 0, hashlib.sha256()
    with bundle.open("rb") as inp, destination.open("xb") as out:
        while True:
            budget.tick()
            block = inp.read(CHUNK)
            if not block:
                break
            compressed += len(block)
            require(compressed <= MAX_COMPRESSED_TAR, "Compressed runtime TAR exceeds bound")
            require(not decoder.eof, "Trailing bytes after runtime gzip stream")
            pending = block
            while True:
                budget.tick()
                data = decoder.decompress(pending, CHUNK)
                pending = decoder.unconsumed_tail
                total += len(data)
                require(total <= MAX_UNCOMPRESSED_TAR, "Uncompressed runtime TAR exceeds bound")
                digest.update(data)
                out.write(data)
                if decoder.eof:
                    require(not decoder.unused_data and not pending,
                            "Concatenated or trailing runtime gzip data")
                    break
                if not pending and len(data) < CHUNK:
                    break
                # Drain a bounded amount of internally buffered output even
                # when the final input byte was consumed at the output limit.
        require(decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail,
                "Truncated or noncanonical runtime gzip stream")
        out.flush()
        os.fsync(out.fileno())
    destination.chmod(0o400)
    return {"bytes": total, "sha256": digest.hexdigest(), "compressed_bytes": compressed}

def _consume_file(inp, size, expected_sha, output, budget):
    digest, count = hashlib.sha256(), 0
    while True:
        budget.tick()
        block = inp.read(CHUNK)
        if not block:
            break
        count += len(block)
        require(count <= size, "Runtime TAR file exceeds declared size")
        digest.update(block)
        if output is not None:
            output.write(block)
    require(count == size and digest.hexdigest() == expected_sha,
            "Runtime TAR file does not match its exact manifest pin")
    return {"bytes": count, "sha256": digest.hexdigest()}


def _extract(tar_path, tar_identity, exported, official_rows, restored, budget):
    selected = {"runtime/toolchain/" + name: row for name, row in official_rows.items()
                if row["type"] == "file"}
    selected[CHECKER_MEMBER] = exported[CHECKER_MEMBER]
    seen, observations, regular_total, last_end = set(), [], 0, 0
    with tarfile.open(tar_path, mode="r:", errorlevel=2) as archive:
        for member in archive:
            budget.tick()
            _path(member.name)
            require(member.name not in seen and member.name in exported,
                    "Unlisted or duplicate runtime TAR member")
            seen.add(member.name)
            require(len(seen) <= MAX_MEMBERS, "Runtime TAR member count exceeds bound")
            row = exported[member.name]
            require(member.uid == 0 and member.gid == 0 and member.uname == ""
                    and member.gname == "" and member.mtime == 0,
                    "Runtime TAR metadata differs from the pinned exporter format")
            require(set(member.pax_headers) <= {"path", "linkpath"} and not member.sparse,
                    "Unsupported runtime TAR extension")
            require(0 <= member.offset <= member.offset_data <= tar_identity["bytes"],
                    "Invalid runtime TAR member offset")
            end = member.offset_data + ((member.size + 511) // 512) * 512
            require(end <= tar_identity["bytes"], "Runtime TAR member crosses archive bound")
            last_end = max(last_end, end)
            observation = {"path": member.name, "type": row["type"], "extracted": False}
            if row["type"] == "file":
                require(member.type in (tarfile.REGTYPE, tarfile.AREGTYPE)
                        and member.size == row["bytes"] and member.mode == row["mode"],
                        "Runtime TAR regular-file header mismatch")
                regular_total += member.size
                require(regular_total <= MAX_UNCOMPRESSED_TAR, "Runtime file total exceeds bound")
                stream = archive.extractfile(member)
                require(stream is not None, "Runtime TAR file has no data stream")
                with stream:
                    if member.name in selected:
                        destination = restored / member.name
                        _parents(destination, restored)
                        with destination.open("xb") as out:
                            got = _consume_file(stream, member.size, row["sha256"], out, budget)
                            out.flush()
                            os.fsync(out.fileno())
                        destination.chmod(selected[member.name]["mode"])
                        observation["extracted"] = True
                    else:
                        got = _consume_file(stream, member.size, row["sha256"], None, budget)
                observation.update(got)
                observation["mode"] = member.mode
            elif row["type"] == "directory":
                require(member.isdir() and member.size == 0 and member.mode == row["mode"],
                        "Runtime TAR directory header mismatch")
                observation["mode"] = member.mode
            else:
                require(member.issym() and member.size == 0 and member.mode == 0o777
                        and member.linkname == row["target"], "Runtime TAR symlink header mismatch")
                # The TAR symlink is verified, never extracted. Original official
                # symlink text is restored only after all regular files pass.
                observation["target"] = member.linkname
            observations.append(observation)
    require(seen == set(exported), "Runtime TAR lacks an exported manifest member")
    require(tar_identity["bytes"] >= last_end + 1024, "Runtime TAR lacks canonical end markers")
    with tar_path.open("rb") as stream:
        stream.seek(last_end)
        while True:
            budget.tick()
            block = stream.read(CHUNK)
            if not block:
                break
            require(not any(block), "Nonzero trailing runtime TAR data")
    toolchain = restored / "runtime/toolchain"
    checker = restored / CHECKER_MEMBER
    for name, row in official_rows.items():
        if row["type"] == "symlink":
            destination = toolchain / name
            _parents(destination, toolchain)
            require(not destination.exists() and not destination.is_symlink(),
                    "Official symlink destination already exists")
            os.symlink(row["target"], destination)
    return toolchain, checker, observations

def _expected_directories(names):
    result = set()
    for name in names:
        parent = posixpath.dirname(name)
        while parent:
            result.add(parent)
            parent = posixpath.dirname(parent)
    return result

def _walk_exact(root, expected, budget):
    directories, leaves = set(), set()
    for directory, names, files in os.walk(root, topdown=True, followlinks=False):
        budget.tick()
        for name in sorted(names + files):
            path = Path(directory) / name
            relative = path.relative_to(root).as_posix()
            _path(relative)
            info = path.lstat()
            if stat.S_ISDIR(info.st_mode):
                directories.add(relative)
            else:
                require(stat.S_ISREG(info.st_mode) or stat.S_ISLNK(info.st_mode),
                        "Unexpected special file in restored runtime")
                leaves.add(relative)
    require(leaves == set(expected), "Restored runtime leaf inventory differs from exact manifest")
    require(directories == _expected_directories(expected),
            "Restored runtime contains an unexpected or missing directory")

def _verify_runtime(toolchain, checker, official, budget):
    toolchain = _root(toolchain)
    checker = Path(checker).absolute()
    require(checker.name == "lean4checker" and
            tuple(checker.parts[-4:]) == (".lake", "build", "bin", "lean4checker"),
            "Checker path differs from the owned runtime layout")
    checker_root = _root(checker.parents[3])
    rows = _official_inventory(official)
    _walk_exact(toolchain, rows, budget)
    _walk_exact(checker_root, {".lake/build/bin/lean4checker"}, budget)
    records = []
    for name in sorted(rows):
        budget.tick()
        row, path = rows[name], toolchain / name
        if row["type"] == "file":
            actual = _fingerprint(path, budget)
            require(actual["bytes"] == row["bytes"] and actual["sha256"] == row["sha256"]
                    and actual["permissions"] == row["mode"], "Restored official file identity mismatch")
            records.append({"role": "toolchain", "path": str(path), "relative_path": name,
                            "type": "file", **actual})
        else:
            require(path.is_symlink() and os.readlink(path) == row["target"],
                    "Restored official link text mismatch")
            terminal, chain = _official_link(name, rows)
            require(path.resolve(strict=True) == toolchain / terminal,
                    "Restored official link does not resolve to its pinned terminal file")
            records.append({"role": "toolchain", "path": str(path), "relative_path": name,
                            "type": "symlink", "target": row["target"],
                            "resolved_relative_path": terminal, "official_chain": chain})
    actual_checker = _fingerprint(checker, budget)
    require(actual_checker["bytes"] == CHECKER_BYTES
            and actual_checker["sha256"] == CHECKER_SHA256
            and actual_checker["permissions"] == 0o755,
            "Restored checker differs from the exact official same-object executable")
    records.append({"role": "official_checker", "path": str(checker),
                    "relative_path": ".lake/build/bin/lean4checker", "type": "file",
                    "source_commit": CHECKER_REVISION, **actual_checker})
    require(len(records) == 4618, "Final runtime record count mismatch")
    budget.tick()
    return records

def verify_runtime(toolchain, checker, official):
    """Recheck all 4,617 official entries and the exact checker, without executing them."""
    return _verify_runtime(toolchain, checker, official,
                           Budget(time.monotonic_ns() + 1200 * 10**9))

def restore(packet, work, evidence, deadline):
    """Restore the pinned artifact into a fresh owned child of work.

    deadline is an absolute monotonic_ns tooling deadline, capped again at 20
    minutes here. Returns (Path toolchain, Path checker, original official dict,
    exhaustive runtime identity records). This function never executes binaries.
    """
    budget = Budget(deadline)
    packet, work, evidence = _root(packet), _root(work), _root(evidence)
    common_raw = _read_regular(Path(common.__file__), COMMON_PIN["bytes"], budget)
    require(identity(common_raw) == COMMON_PIN, "The exact shared common helper changed")
    official_path = packet / "runtime/OFFICIAL_LEAN_MANIFEST.json"
    require(official_path.parent.resolve(strict=True) == official_path.parent,
            "Official manifest has a symlink parent")
    official_raw = _read_regular(official_path, OFFICIAL_PIN["bytes"], budget)
    require(identity(official_raw) == OFFICIAL_PIN, "Official runtime manifest byte identity mismatch")
    official = unique_json(official_raw)
    official_rows = _official_inventory(official)
    owned = _new_directory(work / "exact_runtime_restore")
    downloads = _new_directory(owned / "downloads")
    restored = _new_directory(owned / "restored")
    runtime_evidence = _new_directory(evidence / "runtime_restore")
    official_copy = runtime_evidence / "OFFICIAL_LEAN_MANIFEST.json"
    with official_copy.open("xb") as stream:
        stream.write(official_raw)
        stream.flush()
        os.fsync(stream.fileno())
    official_copy.chmod(0o400)
    report_path = runtime_evidence / "RESTORATION_RECEIPT.json"
    report = {
        "schema": "p196-terminal-exact-runtime-restoration-v1", "status": "INCOMPLETE",
        "artifact_id": ARTIFACT_ID, "artifact_run": RUN_ID, "artifact_head": EXPORT_HEAD,
        "artifact_name": ARTIFACT_NAME, "zip": {"bytes": ZIP_BYTES, "sha256": ZIP_SHA256},
        "exporter_source_git_blob": EXPORTER_GIT, "official_manifest": OFFICIAL_PIN,
        "common_helper": COMMON_PIN, "checker_commit": CHECKER_REVISION,
        "historical_workflow_qualification": HISTORICAL_QUALIFICATION,
        "toolchain_version": TOOLCHAIN, "owned_root": str(owned),
        "tooling_deadline_monotonic_ns": budget.deadline,
        "tooling_wall_cap_seconds": 1200,
        "P196_paths_restored": 0, "provider_compilations": 0, "provider_replays": 0,
        "runtime_binary_executions": 0, "checker_builds": 0,
        "host_library_substitutions": 0, "proof_acceptance_credit": 0,
        "phase": "PINNED_OFFICIAL_MANIFEST", "runtime_records": [], "cleanup": []}
    atomic_json(report_path, report)
    try:
        archive = downloads / "artifact.zip"
        report["artifact_observation"] = _download(archive, budget)
        report["phase"] = "EXACT_ZIP_VERIFIED"
        atomic_json(report_path, report)
        receipt, manifest, saved = _zip_metadata(archive, downloads, runtime_evidence, budget)
        exported, links = _export_inventory(receipt, manifest, official_rows)
        report["exported_files"] = len(exported)
        report["exported_regular_bytes"] = receipt["uncompressed_regular_bytes"]
        report["export_metadata_files"] = saved
        report["official_symlink_equivalence"] = links
        report["original_export_status"] = receipt["status"]
        report["phase"] = "EXPORT_METADATA_AND_OFFICIAL_EQUIVALENCE_VERIFIED"
        atomic_json(report_path, report)
        tar_path = downloads / "runtime.tar"
        tar_identity = _inflate(downloads / "runtime.tar.gz", tar_path, budget)
        require(tar_identity["compressed_bytes"] == saved["runtime.tar.gz"]["bytes"],
                "Runtime gzip byte count changed")
        report["uncompressed_tar"] = tar_identity
        report["phase"] = "BOUNDED_GZIP_VERIFIED"
        atomic_json(report_path, report)
        toolchain, checker, observations = _extract(
            tar_path, tar_identity, exported, official_rows, restored, budget)
        atomic_json(runtime_evidence / "TAR_MEMBER_VERIFICATION.json", {
            "schema": "p196-runtime-all-tar-members-verified-v1",
            "members": observations, "member_count": len(observations),
            "all_regular_members_hashed": True,
            "extracted_regular_count": sum(r["extracted"] for r in observations),
            "restored_original_symlinks": links,
            "unselected_checker_and_system_files": "VERIFIED_PROVENANCE_ONLY_NOT_EXTRACTED"})
        report["phase"] = "EXACT_FILES_RESTORED"
        atomic_json(report_path, report)
        runtime_records = _verify_runtime(toolchain, checker, official, budget)
        report["runtime_records"] = runtime_records
        report["toolchain_path"], report["checker_path"] = str(toolchain), str(checker)
        report["verified_regular_files"] = 4606
        report["verified_original_symlinks"] = 12
        report["phase"] = "FULL_RUNTIME_IDENTITY_VERIFIED"
        atomic_json(report_path, report)
        # Only redundant downloads created by this invocation are removed.
        # All exact manifests, the original export receipt, complete verification
        # inventory and final per-file runtime records remain in evidence.
        for name in ("artifact.zip", "runtime.tar.gz", "runtime.tar"):
            path = downloads / name
            require(path.is_file() and not path.is_symlink()
                    and path.parent == downloads, "Cleanup scope is not an owned download")
            path.unlink()
            report["cleanup"].append({"owned_download": name, "removed_after_full_verification": True})
        downloads.rmdir()
        budget.tick()
        report["status"] = "PASS_EXACT_RUNTIME_RESTORATION_NO_EXECUTION"
        report["phase"] = "COMPLETE"
        report["completed_monotonic_ns"] = time.monotonic_ns()
        atomic_json(report_path, report)
        return toolchain, checker, official, runtime_records
    except BaseException as error:
        report["status"] = "FAILED_RUNTIME_RESTORATION"
        report["failure_type"] = type(error).__name__
        report["failure_reason"] = (str(error) if isinstance(error, common.VerificationError)
                                    else "Transport or archive failure; sensitive transport details withheld")
        report["native_execution_authorized_by_this_helper"] = False
        try:
            atomic_json(report_path, report)
        finally:
            raise RuntimeError("Runtime restoration failed; inspect the owned restoration receipt") from None

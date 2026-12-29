"""Source-only bounded archive and immutable-part primitives. No CLI or automatic invocation."""
import base64
import hashlib
import json
import os
from pathlib import Path
import stat
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile

COMMON_SHA = "6f9464dfed9793cdc98772ba259a7de023c6c1ffca90b8a104c1100be5461e1c"
if hashlib.sha256((Path(__file__).parent / "cohort_common.py").read_bytes()).hexdigest() != COMMON_SHA:
    raise RuntimeError("COMMON_SOURCE_IDENTITY")
from cohort_common import (CohortError, HEX40, HEX64, need, integer, relative, parse,
                           encode, pin, file_pin, compare, read, regular, write_new, save)
REPOSITORY = REPO = "taco-jpg/p196-algorithm"
ZIP_CAP = 576 * 1024 * 1024
EXPANDED_CAP = 576 * 1024 * 1024
ENTRY_CAP = 4096
FILE_CAP = 3393
API_CAP = MAX_API_RESPONSE = 4 * 1024 * 1024
CHUNK = 1024 * 1024
PART_BYTES = 256 * 1024
MAX_BLOB_POSTS = 3393
LEDGER_CAP = 32 * 1024 * 1024
RESULT_PREFIX = "reproduction/actual196_candidate110_split21_41ada/original196_sparse_sink_constructor_0001/observed_fragment_completion_0001/recurrent_permutation_factor_0001/current_base_product_0001/marker_1_3_11_15_parity_refinement_0001/hosted_fresh_trial_0001/result_publication_0001"

def whole(raw):
    q = pin(raw)
    return {"bytes": q["bytes"], "sha256": q["sha256"],
            "computed_git_blob": q["git_blob"]}


def file_whole(path):
    q = file_pin(path)
    return {"bytes": q["bytes"], "sha256": q["sha256"],
            "computed_git_blob": q["git_blob"]}


def canonical_name(name):
    relative(name)
    need(len(name.encode("utf-8")) <= 4096 and
         not any(ord(c) < 32 or ord(c) == 127 or c == ":" for c in name),
         "UNSAFE_MEMBER_NAME")
    return name


def absolute_plain(value):
    need(isinstance(value, (str, Path)), "PATH_TYPE")
    path = Path(value)
    need(path.is_absolute() and str(value) == path.as_posix() and
         all(x not in (".", "..") for x in path.parts), "CANONICAL_ABSOLUTE_PATH")
    for ancestor in [path, *path.parents]:
        need(not ancestor.is_symlink(), "PATH_SYMLINK")
    return path


def new_directory(path):
    path = absolute_plain(path)
    need(not path.exists(), "DESTINATION_ALREADY_EXISTS_NO_REENTRY")
    path.parent.mkdir(parents=True, exist_ok=True)
    absolute_plain(path.parent)
    path.mkdir()
    return path


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def api_request(path, token):
    need(type(token) is str and token and "\n" not in token and "\r" not in token,
         "TOKEN_REQUIRED")
    return urllib.request.Request("https://api.github.com/repos/" + REPOSITORY + path,
        headers={"Authorization": "Bearer " + token,
                 "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28",
                 "Accept-Encoding": "identity"})


def preserve_http_error(error, destination, name):
    raw = error.read(API_CAP + 1)
    write_new(destination / (name + ".raw"), raw)
    save(destination / (name + ".json"), {
        "http_status": error.code, "retained_response": whole(raw),
        "bounded_response_complete": len(raw) <= API_CAP,
        "request_url_and_token_retained": False, "retry_authorized": False})


def fetch_metadata_once(opener, binding, selector, destination, token, counters):
    counters["metadata_GET"] += 1
    save(destination / "metadata_attempt.json", {
        "state": "ATTEMPTED_CLOSED_NO_RETRY", "binding": binding,
        "artifact_id": selector["id"], "ordinal": counters["metadata_GET"]})
    request = api_request("/actions/artifacts/" + str(selector["id"]), token)
    try:
        with opener.open(request, timeout=60) as response:
            raw = response.read(API_CAP + 1)
            status = response.status
    except urllib.error.HTTPError as error:
        try:
            preserve_http_error(error, destination, "artifact_metadata_HTTP_error")
        finally:
            error.close()
        raise
    need(status == 200, "ARTIFACT_METADATA_HTTP_STATUS")
    write_new(destination / "artifact_metadata.raw.json", raw)
    need(len(raw) <= API_CAP, "METADATA_CAP")
    m = parse(raw)
    need(type(m) is dict and m.get("id") == selector["id"] and
         m.get("name") == selector["name"] and m.get("expired") is False,
         "ARTIFACT_METADATA_IDENTITY")
    need(integer(m.get("size_in_bytes"), 1) and m["size_in_bytes"] <= ZIP_CAP and
         m.get("digest") == "sha256:" + selector["sha256"], "ARTIFACT_METADATA_SIZE_DIGEST")
    run = m.get("workflow_run")
    need(type(run) is dict and run.get("id") == binding["run_id"] and
         run.get("head_sha") == binding["candidate_sha"] and
         run.get("head_branch") == binding["branch"], "ARTIFACT_METADATA_RUN")
    if selector["bytes"] is not None:
        need(selector["bytes"] == m["size_in_bytes"], "EXPECTED_ARTIFACT_BYTES")
    frozen = dict(selector, bytes=m["size_in_bytes"])
    save(destination / "artifact_selector_frozen.json", {
        "binding": binding, "selector": frozen, "metadata": whole(raw),
        "size_source": "SOLE_VERIFIED_ARTIFACT_METADATA_RESPONSE",
        "attempt_bound_by_exact_name_result_and_runtime": True,
        "numeric_job_ids_bound_by_current_provider_and_Root_runtime_policy": True})
    return frozen


def checked_signed_location(location):
    need(type(location) is str and not any(c.isspace() for c in location),
         "SIGNED_LOCATION_FORMAT")
    u = urllib.parse.urlsplit(location)
    host = u.hostname or ""
    allowed = (host.endswith(".blob.core.windows.net") or
               host.endswith(".githubusercontent.com") or
               host.endswith(".s3.amazonaws.com") or
               (".s3." in host and host.endswith(".amazonaws.com")))
    need(u.scheme == "https" and allowed and u.port in (None, 443) and
         not u.username and not u.password and not u.fragment, "SIGNED_LOCATION_HOST")
    return location


def download_once(opener, binding, selector, destination, token, counters):
    counters["archive_API_GET"] += 1
    save(destination / "archive_API_attempt.json", {
        "state": "ATTEMPTED_CLOSED_NO_RETRY", "binding": binding,
        "artifact_id": selector["id"], "ordinal": counters["archive_API_GET"]})
    request = api_request("/actions/artifacts/" + str(selector["id"]) + "/zip", token)
    try:
        response = opener.open(request, timeout=60)
    except urllib.error.HTTPError as error:
        try:
            if error.code not in (301, 302, 303, 307, 308):
                preserve_http_error(error, destination, "archive_API_HTTP_error")
                raise CohortError("ARCHIVE_API_HTTP_STATUS")
            location = checked_signed_location(error.headers.get("Location", ""))
        finally:
            error.close()
    else:
        response.close()
        raise CohortError("ARCHIVE_API_EXPECTED_SINGLE_REDIRECT")
    counters["signed_redirect_GET"] += 1
    save(destination / "signed_redirect_attempt.json", {
        "state": "ATTEMPTED_CLOSED_NO_RETRY", "binding": binding,
        "artifact_id": selector["id"], "authorization_sent": False,
        "location_retained": False, "ordinal": counters["signed_redirect_GET"]})
    # A fresh request has no token, cookies, or Authorization header.
    signed = urllib.request.Request(location, headers={"Accept-Encoding": "identity"})
    temporary = destination / "artifact.zip.partial"
    count, digest = 0, hashlib.sha256()
    try:
        signed_response = opener.open(signed, timeout=60)
    except urllib.error.HTTPError as error:
        try:
            preserve_http_error(error, destination, "signed_download_HTTP_error")
        finally:
            error.close()
        raise
    with signed_response as response, temporary.open("xb") as output:
        need(response.status == 200, "SIGNED_RESPONSE_HTTP_STATUS")
        encoding = response.headers.get("Content-Encoding")
        need(encoding in (None, "", "identity"), "ARCHIVE_CONTENT_ENCODING")
        length = response.headers.get("Content-Length")
        if length is not None:
            need(length.isdigit() and int(length) == selector["bytes"], "ARCHIVE_CONTENT_LENGTH")
        while True:
            block = response.read(CHUNK)
            if not block:
                break
            count += len(block)
            need(count <= selector["bytes"] and count <= ZIP_CAP, "ARCHIVE_BYTE_CAP")
            output.write(block)
            digest.update(block)
        output.flush()
        os.fsync(output.fileno())
    need(count == selector["bytes"] and digest.hexdigest() == selector["sha256"],
         "WHOLE_ARCHIVE_IDENTITY")
    archive = destination / "artifact.zip"
    os.link(temporary, archive, follow_symlinks=False)
    temporary.unlink()
    q = file_whole(archive)
    compare(q | {"git_blob": q["computed_git_blob"]}, selector)
    save(destination / "whole_archive_verified.json", {
        "binding": binding, "artifact": selector, "archive": q,
        "whole_identity_before_ZIP_open": True, "subject_calls": 0})
    return archive


def zip_inventory(zf):
    members, seen, records = {}, set(), []
    total, regular_count = 0, 0
    infos = zf.infolist()
    need(len(infos) <= ENTRY_CAP, "ZIP_ENTRY_CAP")
    for info in infos:
        name = info.filename
        need(info.orig_filename == name and "\0" not in name and
             name not in seen, "ZIP_DUPLICATE_OR_NUL_NAME")
        seen.add(name)
        is_dir = info.is_dir()
        plain = name[:-1] if is_dir else name
        canonical_name(plain)
        mode = (info.external_attr >> 16) & 0xFFFF
        kind = stat.S_IFMT(mode)
        need(kind in ((0, stat.S_IFDIR) if is_dir else (0, stat.S_IFREG)),
             "ZIP_SYMLINK_OR_SPECIAL_FILE")
        need(not (info.flag_bits & 1) and
             info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
             "ZIP_ENCRYPTED_OR_UNSUPPORTED_COMPRESSION")
        need(not ((info.external_attr & 0x10) and not is_dir), "ZIP_DIRECTORY_FLAG")
        need(plain not in members, "ZIP_FILE_DIRECTORY_ALIAS")
        if is_dir:
            need(info.file_size == 0, "ZIP_DIRECTORY_BYTES")
        else:
            regular_count += 1
            total += info.file_size
        need(regular_count <= FILE_CAP and total <= EXPANDED_CAP, "ZIP_EXPANDED_CAP")
        members[plain] = info
        records.append({"member": name, "directory": is_dir,
                        "bytes": info.file_size, "compressed_bytes": info.compress_size,
                        "compression": info.compress_type, "crc32": info.CRC,
                        "mode": mode})
    return members, records


def copy_member(zf, info, destination, expected, temporary):
    destination = absolute_plain(destination)
    need(not destination.exists(), "MEMBER_DESTINATION_EXISTS")
    destination.parent.mkdir(parents=True, exist_ok=True)
    absolute_plain(destination.parent)
    count, a = 0, hashlib.sha256()
    b = hashlib.sha1(("blob " + str(expected["bytes"]) + "\0").encode("ascii"))
    fd = os.open(temporary, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    with os.fdopen(fd, "wb") as output:
        with zf.open(info, "r") as source:
            while True:
                block = source.read(CHUNK)
                if not block:
                    break
                count += len(block)
                need(count <= expected["bytes"] and count <= EXPANDED_CAP, "MEMBER_BYTE_CAP")
                a.update(block)
                b.update(block)
                output.write(block)
        output.flush()
        os.fsync(output.fileno())
    compare({"bytes": count, "sha256": a.hexdigest(), "git_blob": b.hexdigest()}, expected)
    os.link(temporary, destination, follow_symlinks=False)
    temporary.unlink()
    return compare(file_pin(destination), expected)



def safe_error(error):
    """Bounded class/errno only: never retain a token, signed URL or exception text."""
    reason = getattr(error, "reason", None)
    errno = getattr(reason, "errno", getattr(error, "errno", None))
    return {"error_class": type(error).__name__,
            "reason_class": None if reason is None else type(reason).__name__,
            "errno": errno if type(errno) is int else None,
            "internal_code": str(error) if isinstance(error, CohortError) else None,
            "exception_text_or_URL_retained": False}


def copy_verified_zip_member(zf, info, destination):
    """Copy one inventoried regular member after the caller verified the complete ZIP."""
    need(info is not None and not info.is_dir() and
         integer(info.file_size) and info.file_size <= EXPANDED_CAP,
         "COMPLETE_RESCUE_MEMBER_SIZE")
    destination = absolute_plain(destination)
    need(not destination.exists(), "RESCUE_MEMBER_DESTINATION_EXISTS")
    destination.parent.mkdir(parents=True, exist_ok=True)
    absolute_plain(destination.parent)
    temporary = destination.with_name(destination.name + ".partial")
    count, a = 0, hashlib.sha256()
    g = hashlib.sha1(("blob " + str(info.file_size) + "\0").encode("ascii"))
    fd = os.open(temporary, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    with os.fdopen(fd, "wb") as output, zf.open(info, "r") as source:
        while True:
            block = source.read(CHUNK)
            if not block:
                break
            count += len(block)
            need(count <= info.file_size and count <= EXPANDED_CAP,
                 "RESCUE_MEMBER_BYTE_CAP")
            output.write(block)
            a.update(block)
            g.update(block)
        output.flush()
        os.fsync(output.fileno())
    need(count == info.file_size, "COMPLETE_RESCUE_MEMBER_REQUIRED")
    expected = {"bytes": count, "sha256": a.hexdigest(), "git_blob": g.hexdigest()}
    compare(file_pin(temporary), expected)
    os.link(temporary, destination, follow_symlinks=False)
    temporary.unlink()
    fd = os.open(destination.parent, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)
    return compare(file_pin(destination), expected)


class PartsPublisher:
    def __init__(self, evidence, token, candidate):
        self.evidence = new_directory(evidence)
        need(type(token) is str and token and "\n" not in token and "\r" not in token,
             "PUBLICATION_TOKEN")
        need(type(candidate) is str and HEX40.fullmatch(candidate), "PUBLICATION_CANDIDATE")
        self.token, self.candidate = token, candidate
        self.sequence = 0
        self.calls = {"GET": 0, "blob": 0, "tree": 0, "commit": 0}
        self.deadline = time.monotonic() + 900
        self.last_request = None
        self.last_response = None
        self.ledger_bytes = 0
        self.opener = urllib.request.build_opener(NoRedirect())

    def ledger_write(self, path, raw):
        need(type(raw) is bytes and self.ledger_bytes + len(raw) <= LEDGER_CAP,
             "PUBLICATION_LEDGER_AGGREGATE_CAP")
        value = write_new(path, raw)
        self.ledger_bytes += len(raw)
        return value

    def ledger_save(self, path, value):
        return self.ledger_write(path, encode(value))

    def api(self, method, suffix, payload=None, context=None):
        need(time.monotonic() < self.deadline, "PUBLISHER_TIME_BOUND")
        if method == "GET":
            need(suffix.startswith("/git/commits/") or suffix.startswith("/git/trees/"),
                 "GET_ENDPOINT_SCOPE")
            identifier = suffix.rsplit("/", 1)[1]
            need(HEX40.fullmatch(identifier), "GET_EXACT_OBJECT_ID")
            category, cap = "GET", 16
        else:
            need(method == "POST" and suffix in ("/git/blobs", "/git/trees", "/git/commits"),
                 "MUTATION_ENDPOINT_SCOPE")
            category = {"/git/blobs": "blob", "/git/trees": "tree",
                        "/git/commits": "commit"}[suffix]
            cap = MAX_BLOB_POSTS if category == "blob" else 1
        response_cap = 8192 if category == "blob" else (65536 if category == "commit" else 1048576)
        need(self.ledger_bytes + response_cap + 65536 <= LEDGER_CAP,
             "PUBLICATION_LEDGER_RESERVE_BEFORE_REQUEST")
        need(self.calls[category] < cap, "PUBLISHER_CALL_CAP")
        self.calls[category] += 1
        self.sequence += 1
        directory = self.evidence / "requests" / ("%04d" % self.sequence)
        directory.mkdir(parents=True, exist_ok=False)
        body = None if payload is None else json.dumps(payload, separators=(",", ":")).encode("utf-8")
        need(context is None or type(context) is dict, "REQUEST_CONTEXT_METADATA")
        self.last_request = {
            "method": method, "endpoint": suffix, "category": category,
            "request_body_identity": None if body is None else pin(body),
            "context": context, "allowance_closed": True, "retry_budget": 0,
            "ordinal": self.sequence}
        self.ledger_save(directory / "intent.json", self.last_request)
        request = urllib.request.Request(
            "https://api.github.com/repos/" + REPO + suffix, data=body, method=method,
            headers={"Authorization": "Bearer " + self.token,
                     "Accept": "application/vnd.github+json",
                     "X-GitHub-Api-Version": "2022-11-28",
                     "Content-Type": "application/json"})
        response_raw = None
        code = None
        try:
            with self.opener.open(request, timeout=min(30, max(1, self.deadline-time.monotonic()))) as response:
                code = response.status
                response_raw = response.read(response_cap + 1)
        except urllib.error.HTTPError as error:
            try:
                code = error.code
                response_raw = error.read(response_cap + 1)
            finally:
                error.close()
        except BaseException as error:
            self.ledger_save(directory / "unknown_closed.json", {
                **safe_error(error), "retry_authorized": False,
                "outcome": "UNKNOWN_CLOSED", "calls": dict(self.calls),
                "request": self.last_request, "last_complete_response": self.last_response})
            raise
        self.ledger_write(directory / "response.raw", response_raw)
        self.last_response = {
            "ordinal": self.sequence, "http_status": code,
            "response": pin(response_raw), "complete_within_cap": len(response_raw) <= response_cap,
            "response_cap": response_cap, "retry_authorized": False}
        self.ledger_save(directory / "response_receipt.json", self.last_response)
        need(code in (200, 201) and len(response_raw) <= response_cap,
             "PUBLISHER_HTTP_FAILURE_OR_OVERSIZE_CLOSED")
        return parse(response_raw)

    def target_absent(self, tree):
        current = tree
        for name in RESULT_PREFIX.split("/"):
            data = self.api("GET", "/git/trees/" + current)
            need(data["sha"] == current and data.get("truncated") is not True, "TREE_IDENTITY")
            matches = [x for x in data["tree"] if x["path"] == name]
            if not matches:
                return
            need(len(matches) == 1 and matches[0]["type"] == "tree", "RESULT_PREFIX_COLLISION")
            current = matches[0]["sha"]
        raise RuntimeError("RESULT_PREFIX_ALREADY_EXISTS_NO_RETRY")

    def capture_parts(self, rows):
        cache = {}
        files = []
        for row in rows:
            path = regular(Path(row["absolute"]))
            before = file_pin(path)
            compare(before, row)
            chunks = []
            offset = 0
            h = hashlib.sha256()
            g = hashlib.sha1(("blob " + str(row["bytes"]) + "\0").encode("ascii"))
            fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
            with os.fdopen(fd, "rb") as stream:
                while True:
                    data = stream.read(PART_BYTES)
                    if not data and chunks:
                        break
                    item = pin(data)
                    h.update(data)
                    g.update(data)
                    git = item["git_blob"]
                    cached = self.evidence / "part_cache" / (git + ".raw")
                    if git not in cache:
                        write_new(cached, data)
                        cache[git] = {"local_path": str(cached), **item}
                    else:
                        compare(cache[git], item)
                    chunks.append({"ordinal": len(chunks) + 1, "offset": offset, **item,
                                   "path": "parts/" + git + ".raw"})
                    offset += len(data)
                    if len(data) < PART_BYTES:
                        break
            need(offset == row["bytes"] and h.hexdigest() == row["sha256"] and
                 g.hexdigest() == row["git_blob"], "CAPTURE_WHOLE_IDENTITY")
            compare(file_pin(path), before)
            files.append({
                "path": row["path"], "bytes": row["bytes"], "sha256": row["sha256"],
                "computed_git_blob": row["git_blob"],
                "git_blob": chunks[0]["git_blob"] if len(chunks) == 1 else None,
                "representation": "WHOLE_GIT_BLOB" if len(chunks) == 1 else "ORDERED_GIT_PARTS",
                "parts": chunks, "semantic_acceptance": False})
        need(len(cache) + 1 <= MAX_BLOB_POSTS, "PUBLISHER_UNIQUE_BLOB_BOUND")
        return files, cache


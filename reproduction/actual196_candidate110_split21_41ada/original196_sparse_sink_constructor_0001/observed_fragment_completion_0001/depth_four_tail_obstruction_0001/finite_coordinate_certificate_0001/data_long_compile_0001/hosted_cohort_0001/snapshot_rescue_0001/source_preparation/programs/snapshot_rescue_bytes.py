#!/usr/bin/env python3
"""Frozen snapshot byte routines extracted for a distinct saved-artifact rescue."""
import hashlib
import os
from pathlib import Path
import stat
import urllib.error
import urllib.parse
import urllib.request
import zipfile
from cohort_common import (CohortError, HEX40, HEX64, need, integer, relative,
                           parse, encode, pin, file_pin, compare, read,
                           write_new, save, copy_new)

REPOSITORY = "taco-jpg/p196-algorithm"
SCOPE = "original196_finite_data_long_compile0001"
ROOT = Path("/workspace/scratch/41adaf5a294f")
PACKAGE = Path("/home/runner/work/p196-algorithm/p196-algorithm") / "reproduction/actual196_candidate110_split21_41ada/original196_sparse_sink_constructor_0001/observed_fragment_completion_0001/depth_four_tail_obstruction_0001/finite_coordinate_certificate_0001/data_long_compile_0001/hosted_cohort_0001"
OWNED_ROOTS = {
    "work": Path("/tmp/p196_original196_finite_data_long_compile0001"),
    "wrapper": PACKAGE / "execution_evidence/subject",
    "restoration": ROOT / "original196_finite_data_external_restore_0001/evidence",
}
MANIFEST_MEMBER = "snapshot_manifest.json"
ZIP_CAP = 1152 * 1024 * 1024
EXPANDED_CAP = 1088 * 1024 * 1024
ENTRY_CAP = 8192
FILE_CAP = 2048
MANIFEST_CAP = 4 * 1024 * 1024
API_CAP = 4 * 1024 * 1024
CHUNK = 1024 * 1024
ROOT_LABELS = ("work", "wrapper", "restoration")
BINDING_FIELDS = {
    "schema", "scope", "repository", "candidate_sha", "source_parent_sha",
    "run_id", "run_attempt", "event", "branch", "workflow_path",
    "control_index_sha256", "subject_job_key", "export_job_key",
}


ORIGINAL_BINDING = {
    "schema": "p196.third.staged.snapshot_binding.v1",
    "scope": "original196_finite_data_long_compile0001",
    "repository": "taco-jpg/p196-algorithm",
    "candidate_sha": "a1be8abf795690213b9aac9c291b9f4244c11cbd",
    "source_parent_sha": "c07f47d5efc0979deccf97337af4896e50a7956f",
    "run_id": 52459575873,
    "run_attempt": 1,
    "event": "push",
    "branch": "research/41ada-original196-finite-data-long-compile0001",
    "workflow_path": ".github/workflows/research-41ada-original196-finite-data-long-compile0001.yml",
    "control_index_sha256": "7477fb55b5ad1b0428967c2a5d9a59e8785e5b371f835e382ef3adf197774272",
    "subject_job_key": "finite-stages",
    "export_job_key": "publish-custody"
}


def checked_original_binding(value):
    need(type(value) is dict and value == ORIGINAL_BINDING, "EXACT_ORIGINAL_SNAPSHOT_BINDING")
    return dict(value)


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


def artifact_name(binding):
    return "p196-original196-finite-data-long-compile0001-snapshot-" + str(binding["run_id"]) + "-" + str(binding["run_attempt"])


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


def validate_artifact_selector(a, binding):
    need(type(a) is dict and set(a) ==
         {"id", "name", "bytes", "sha256", "snapshot_manifest"}, "ARTIFACT_SELECTOR_FIELDS")
    need(integer(a["id"], 1) and a["name"] == artifact_name(binding),
         "ARTIFACT_ID_NAME")
    need(a["bytes"] is None or (integer(a["bytes"], 1) and a["bytes"] <= ZIP_CAP),
         "ARTIFACT_EXPECTED_SIZE")
    need(type(a["sha256"]) is str and HEX64.fullmatch(a["sha256"]), "ARTIFACT_DIGEST")
    q = a["snapshot_manifest"]
    need(type(q) is dict and set(q) == {"bytes", "sha256", "computed_git_blob"} and
         integer(q["bytes"], 1) and q["bytes"] <= MANIFEST_CAP and
         type(q["sha256"]) is str and HEX64.fullmatch(q["sha256"]) and
         type(q["computed_git_blob"]) is str and HEX40.fullmatch(q["computed_git_blob"]),
         "EXACT_SUBJECT_MANIFEST_PIN_REQUIRED")
    return dict(a)


def fetch_metadata_once(opener, binding, selector, destination, token, counters):
    counters["metadata_GET"] += 1
    save(destination / "metadata_attempt.json", {
        "state": "ATTEMPTED_CLOSED_NO_RETRY", "binding": binding,
        "artifact_id": selector["id"], "ordinal": counters["metadata_GET"]})
    request = api_request("/actions/artifacts/" + str(selector["id"]), token)
    with opener.open(request, timeout=60) as response:
        need(response.status == 200, "ARTIFACT_METADATA_HTTP_STATUS")
        raw = response.read(API_CAP + 1)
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
        "attempt_bound_by_exact_name_manifest_and_runtime": True,
        "numeric_job_ids_pending_Root_provider_binding": True})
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
            need(error.code in (301, 302, 303, 307, 308), "ARCHIVE_API_HTTP_STATUS")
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
    with opener.open(signed, timeout=60) as response, temporary.open("xb") as output:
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
    need(MANIFEST_MEMBER in members and not members[MANIFEST_MEMBER].is_dir() and
         members[MANIFEST_MEMBER].file_size <= MANIFEST_CAP, "EXACT_MANIFEST_MEMBER")
    return members, records


def validate_manifest(m, raw, binding, selector, members):
    need(type(m) is dict and m.get("schema") == "p196.third.staged.exact_snapshot_manifest.v1" and
         m.get("status") == "COMPLETE_STABLE_OPAQUE_SNAPSHOT" and
         m.get("binding") == binding and m.get("artifact_name") == selector["name"] and
         m.get("manifest_member") == MANIFEST_MEMBER, "SNAPSHOT_MANIFEST_BINDING")
    checked_original_binding(m["binding"])
    need(m.get("root_absence_does_not_infer_stage_outcome") is True and
         m.get("computed_git_identities_are_not_uploaded_git_blobs") is True and
         type(m.get("subject_calls")) is int and m["subject_calls"] == 0,
         "SNAPSHOT_SEMANTIC_BOUNDARY")
    roots, dirs, rows = m.get("roots"), m.get("directories"), m.get("files")
    need(type(roots) is list and len(roots) == 3 and
         type(dirs) is list and type(rows) is list, "SNAPSHOT_LISTS")
    states = {}
    for label, entry in zip(ROOT_LABELS, roots):
        need(type(entry) is dict and set(entry) == {"label", "source_path", "state"} and
             entry["label"] == label and entry["source_path"] == str(OWNED_ROOTS[label]) and
             entry["state"] in ("PRESENT", "ABSENT_AT_CAPTURE"), "SNAPSHOT_ROOT")
        states[label] = entry["state"]
    need(all(type(x) is str for x in dirs) and dirs == sorted(set(dirs)),
         "SNAPSHOT_DIRECTORY_ORDER")
    for name in dirs:
        canonical_name(name)
        need(name.split("/")[0] in ROOT_LABELS, "DIRECTORY_LABEL")
    directory_set, files = set(dirs), {}
    total = 0
    for row in rows:
        need(type(row) is dict and set(row) ==
             {"member", "label", "relative_path", "bytes", "sha256", "computed_git_blob"},
             "SNAPSHOT_FILE_FIELDS")
        label = row["label"]
        need(label in ROOT_LABELS and states[label] == "PRESENT", "SNAPSHOT_FILE_ROOT")
        canonical_name(row["relative_path"])
        member = canonical_name(row["member"])
        need(member == label + "/" + row["relative_path"] and member not in files and
             member not in directory_set, "SNAPSHOT_FILE_PATH")
        need(integer(row["bytes"]) and type(row["sha256"]) is str and
             HEX64.fullmatch(row["sha256"]) and
             type(row["computed_git_blob"]) is str and HEX40.fullmatch(row["computed_git_blob"]),
             "SNAPSHOT_WHOLE_PIN")
        files[member] = row
        total += row["bytes"]
    need([r["member"] for r in rows] == sorted(files), "SNAPSHOT_FILE_ORDER")
    for name in [*directory_set, *files]:
        for parent in Path(name).parents:
            if str(parent) != ".":
                need(parent.as_posix() in directory_set, "MISSING_PARENT_DIRECTORY")
    for label in ROOT_LABELS:
        matching = [x for x in [*directory_set, *files] if x.split("/")[0] == label]
        need((label in directory_set) if states[label] == "PRESENT" else not matching,
             "ABSENT_ROOT_HAS_MEMBERS")
    need(type(m.get("payload_files")) is int and m["payload_files"] == len(files) and
         type(m.get("payload_bytes")) is int and m["payload_bytes"] == total and
         len(files) + 1 <= FILE_CAP and len(files) + len(dirs) + 1 <= ENTRY_CAP and
         total + len(raw) <= EXPANDED_CAP, "MANIFEST_TOTALS")
    actual_files = {name for name, info in members.items() if not info.is_dir()}
    actual_dirs = {name for name, info in members.items() if info.is_dir()}
    need(actual_files == set(files) | {MANIFEST_MEMBER} and actual_dirs <= directory_set,
         "EXACT_ZIP_MEMBER_MAP_NO_LAYOUT_GUESSES")
    for name, row in files.items():
        need(members[name].file_size == row["bytes"], "ZIP_MANIFEST_MEMBER_SIZE")
    return files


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


def stat_identity(value):
    return (value.st_dev, value.st_ino, value.st_size, value.st_mtime_ns, value.st_ctime_ns)



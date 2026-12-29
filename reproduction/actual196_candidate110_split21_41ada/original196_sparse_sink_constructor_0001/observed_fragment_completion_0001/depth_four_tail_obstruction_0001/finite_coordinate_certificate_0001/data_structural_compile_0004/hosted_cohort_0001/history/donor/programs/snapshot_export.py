#!/usr/bin/env python3
"""Opaque finite-tail cohort snapshot/import; no subject execution or Git writes."""
import argparse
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
SCOPE = "original196_finite_data_resource_options_compile0003"
ROOT = Path("/workspace/scratch/41adaf5a294f")
PACKAGE = Path("/home/runner/work/p196-algorithm/p196-algorithm") / "reproduction/actual196_candidate110_split21_41ada/original196_sparse_sink_constructor_0001/observed_fragment_completion_0001/depth_four_tail_obstruction_0001/finite_coordinate_certificate_0001/data_resource_options_compile_0003/hosted_cohort_0001"
OWNED_ROOTS = {
    "work": Path("/tmp/p196_original196_finite_data_resource_options_compile0003"),
    "wrapper": PACKAGE / "execution_evidence/subject",
    "restoration": ROOT / "original196_finite_data_resource_options_external_restore_0003/evidence",
}
SNAPSHOT_OUTPUT = Path("/tmp/p196_original196_finite_data_resource_options_compile0003_snapshot_export")
IMPORT_OUTPUT = Path("/tmp/p196_original196_finite_data_resource_options_compile0003_snapshot_import")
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


def outside_owned(destination):
    destination = absolute_plain(destination)
    for root in OWNED_ROOTS.values():
        need(not destination.is_relative_to(root) and
             not root.is_relative_to(destination), "DESTINATION_OVERLAPS_INPUT")
    return destination


def new_directory(path):
    path = absolute_plain(path)
    need(not path.exists(), "DESTINATION_ALREADY_EXISTS_NO_REENTRY")
    path.parent.mkdir(parents=True, exist_ok=True)
    absolute_plain(path.parent)
    path.mkdir()
    return path


def artifact_name(binding):
    return "p196-original196-finite-data-resource-options-compile0003-snapshot-" + str(binding["run_id"]) + "-" + str(binding["run_attempt"])


def checked_binding(value, job_kind):
    need(type(value) is dict and set(value) == BINDING_FIELDS, "BINDING_FIELDS")
    b = dict(value)
    need(b["schema"] == "p196.third.staged.snapshot_binding.v1" and
         b["scope"] == SCOPE and b["repository"] == REPOSITORY, "BINDING_SCOPE")
    need(all(type(b[k]) is str and HEX40.fullmatch(b[k])
             for k in ("candidate_sha", "source_parent_sha")), "BINDING_COMMITS")
    need(type(b["control_index_sha256"]) is str and
         HEX64.fullmatch(b["control_index_sha256"]), "BINDING_CONTROL_INDEX")
    need(integer(b["run_id"], 1) and integer(b["run_attempt"], 1), "BINDING_RUN")
    need(b["event"] == "push" and type(b["branch"]) is str and
         b["branch"].startswith("research/41ada-") and
         not any(c.isspace() for c in b["branch"]), "BINDING_BRANCH_EVENT")
    canonical_name(b["workflow_path"])
    need(b["workflow_path"].startswith(".github/workflows/") and
         b["workflow_path"].endswith(".yml"), "BINDING_WORKFLOW")
    need(b["subject_job_key"] == "finite-stages" and
         b["export_job_key"] == "publish-custody", "BINDING_JOB_KEYS")
    expected = {
        "GITHUB_REPOSITORY": REPOSITORY,
        "GITHUB_SHA": b["candidate_sha"],
        "GITHUB_RUN_ID": str(b["run_id"]),
        "GITHUB_RUN_ATTEMPT": str(b["run_attempt"]),
        "GITHUB_EVENT_NAME": b["event"],
        "GITHUB_REF": "refs/heads/" + b["branch"],
        "GITHUB_WORKFLOW_REF": REPOSITORY + "/" + b["workflow_path"] +
                               "@refs/heads/" + b["branch"],
        "GITHUB_JOB": b["subject_job_key" if job_kind == "subject" else "export_job_key"],
    }
    need(all(os.environ.get(k) == v for k, v in expected.items()), "ACTUAL_RUNTIME_BINDING")
    return b


def exact_roots(value):
    need(type(value) is dict and set(value) == set(ROOT_LABELS), "OWNED_ROOT_LABELS")
    for label in ROOT_LABELS:
        need(type(value[label]) is str and value[label] == str(OWNED_ROOTS[label]),
             "OWNED_ROOT_PATH")
        absolute_plain(value[label])
    return {label: Path(value[label]) for label in ROOT_LABELS}


def durable_line(stream, record):
    stream.write(encode(record).replace(b"\n", b" ") + b"\n")
    stream.flush()
    os.fsync(stream.fileno())


def walk_error(_error):
    raise CohortError("INVENTORY_UNREADABLE_DIRECTORY") from None


def inventory(roots, journal):
    rows, directories, root_states = [], [], []
    count, total, entries = 0, 0, 0
    with journal.open("xb") as trace:
        for label in ROOT_LABELS:
            root = roots[label]
            absolute_plain(root)
            present = root.exists()
            record = {"label": label, "source_path": str(root),
                      "state": "PRESENT" if present else "ABSENT_AT_CAPTURE"}
            root_states.append(record)
            durable_line(trace, {"root": record})
            if not present:
                continue
            need(root.is_dir() and stat.S_ISDIR(root.lstat().st_mode), "OWNED_ROOT_NOT_DIRECTORY")
            for directory, dirs, files in os.walk(root, followlinks=False, onerror=walk_error):
                dirs.sort()
                files.sort()
                current = absolute_plain(directory)
                need(stat.S_ISDIR(current.lstat().st_mode), "NON_DIRECTORY")
                rel = current.relative_to(root).as_posix()
                member = label if rel == "." else label + "/" + rel
                canonical_name(member)
                directories.append(member)
                entries += 1
                durable_line(trace, {"directory": member})
                need(entries + 1 <= ENTRY_CAP, "INVENTORY_ENTRY_CAP")
                for name in dirs:
                    child = current / name
                    need(not child.is_symlink() and stat.S_ISDIR(child.lstat().st_mode),
                         "DIRECTORY_SYMLINK_OR_SPECIAL")
                for name in files:
                    source = current / name
                    member = canonical_name(label + "/" + source.relative_to(root).as_posix())
                    size = source.lstat().st_size
                    if size > EXPANDED_CAP - total:
                        durable_line(trace, {"overflow_file": member, "bytes": size,
                                             "whole_hash_not_computed": True})
                        raise CohortError("INVENTORY_BYTE_CAP_BEFORE_HASH")
                    q = file_whole(source)
                    row = {"member": member, "label": label,
                           "relative_path": source.relative_to(root).as_posix(), **q}
                    rows.append(row)
                    count += 1
                    total += q["bytes"]
                    entries += 1
                    durable_line(trace, {"file": row})
                    need(count + 1 <= FILE_CAP and entries + 1 <= ENTRY_CAP,
                         "INVENTORY_COUNT_CAP")
                    need(total <= EXPANDED_CAP, "INVENTORY_BYTE_CAP")
    return {"roots": root_states, "directories": sorted(directories),
            "files": sorted(rows, key=lambda r: r["member"]),
            "payload_files": count, "payload_bytes": total}


def safe_error_code(error):
    value = str(error) if isinstance(error, CohortError) else ""
    return value if (0 < len(value) <= 128 and
                     all(c in "ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_" for c in value)) else None


def emit_snapshot_outputs(receipt):
    output = absolute_plain(os.environ.get("GITHUB_OUTPUT", ""))
    need(output.is_file() and stat.S_ISREG(output.lstat().st_mode), "GITHUB_OUTPUT_FILE")
    q = receipt["snapshot_manifest"]
    values = {
        "snapshot_ready": "true",
        "snapshot_artifact_name": receipt["artifact_name"],
        "snapshot_upload_directory": receipt["upload_directory"],
        "snapshot_manifest_bytes": str(q["bytes"]),
        "snapshot_manifest_sha256": q["sha256"],
        "snapshot_manifest_computed_git": q["computed_git_blob"],
    }
    need(all("\n" not in v and "\r" not in v for v in values.values()), "OUTPUT_NEWLINE")
    raw = "".join(k + "=" + v + "\n" for k, v in values.items()).encode("ascii")
    need(len(raw) <= 8192, "OUTPUT_CAP")
    fd = os.open(output, os.O_WRONLY | os.O_APPEND | os.O_NOFOLLOW)
    try:
        need(stat.S_ISREG(os.fstat(fd).st_mode), "GITHUB_OUTPUT_NOT_REGULAR")
        need(os.write(fd, raw) == len(raw), "OUTPUT_SHORT_WRITE")
        os.fsync(fd)
    finally:
        os.close(fd)


def snapshot(binding, roots, destination):
    """Caller stops subject writers first; no subject process is invoked here."""
    b = checked_binding(binding, "subject")
    owned = exact_roots(roots)
    need(str(destination) == str(SNAPSHOT_OUTPUT), "SNAPSHOT_DESTINATION")
    destination = new_directory(outside_owned(destination))
    save(destination / "attempt.json", {"state": "ENTERED_ONCE", "binding": b,
         "artifact_name": artifact_name(b), "subject_calls": 0})
    try:
        before = inventory(owned, destination / "inventory_before.jsonl")
        manifest = {
            "schema": "p196.third.staged.exact_snapshot_manifest.v1",
            "status": "COMPLETE_STABLE_OPAQUE_SNAPSHOT",
            "binding": b, "artifact_name": artifact_name(b),
            "manifest_member": MANIFEST_MEMBER, **before,
            "root_absence_does_not_infer_stage_outcome": True,
            "computed_git_identities_are_not_uploaded_git_blobs": True,
            "subject_calls": 0,
        }
        raw = encode(manifest)
        need(len(raw) <= MANIFEST_CAP and
             before["payload_bytes"] + len(raw) <= EXPANDED_CAP,
             "SNAPSHOT_MANIFEST_OR_TOTAL_CAP")
        payload = new_directory(destination / "snapshot")
        for name in before["directories"]:
            (payload / canonical_name(name)).mkdir(parents=True, exist_ok=True)
        for row in before["files"]:
            source = owned[row["label"]] / canonical_name(row["relative_path"])
            copy_new(source, payload / row["member"], row, EXPANDED_CAP)
        after = inventory(owned, destination / "inventory_after.jsonl")
        need(before == after, "INPUT_CHANGED_DURING_SNAPSHOT")
        write_new(payload / MANIFEST_MEMBER, raw)
        receipt = {
            "schema": "p196.third.staged.snapshot_receipt.v1",
            "status": "BYTE_SNAPSHOT_READY_NO_PROOF_ACCEPTANCE",
            "binding": b, "artifact_name": artifact_name(b),
            "upload_directory": str(payload),
            "required_upload_include_hidden_files": True,
            "required_manifest_member": MANIFEST_MEMBER,
            "snapshot_manifest": whole(raw),
            "payload_files": before["payload_files"],
            "archive_regular_files_including_manifest": before["payload_files"] + 1,
            "expanded_bytes_including_manifest": before["payload_bytes"] + len(raw),
            "roots": before["roots"], "subject_calls": 0,
            "requires_separate_export_reservation": True,
        }
        save(destination / "snapshot_receipt.json", receipt)
        emit_snapshot_outputs(receipt)
        return receipt
    except Exception as error:
        save(destination / "snapshot_failure.json", {
            "status": "CUSTODY_INCOMPLETE_NO_SEMANTIC_ACCEPTANCE",
            "error_class": type(error).__name__, "error_code": safe_error_code(error), "binding": b,
            "inventories_may_be_partial": True, "original_owned_roots_untouched": True,
            "rescue_upload_required": [str(x) for x in OWNED_ROOTS.values()] + [str(destination)],
            "subject_calls": 0,
        })
        raise CohortError("SNAPSHOT_FAILED_RETAIN_RAW_ROOTS_AND_LEDGER") from None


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
    checked_binding(m["binding"], "export")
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


def import_snapshot(binding, artifact, destination, token):
    """Publisher validates its separate Root reservation before this call."""
    b = checked_binding(binding, "export")
    a = validate_artifact_selector(artifact, b)
    need(type(token) is str and token and "\n" not in token and "\r" not in token,
         "TOKEN_REQUIRED")
    need(str(destination) == str(IMPORT_OUTPUT), "IMPORT_DESTINATION")
    destination = new_directory(outside_owned(destination))
    counters = {"metadata_GET": 0, "archive_API_GET": 0, "signed_redirect_GET": 0}
    save(destination / "attempt.json", {
        "state": "ENTERED_ONCE_NO_REENTRY", "binding": b, "artifact": a,
        "Root_reservation_validation_owned_by_caller": True, "subject_calls": 0})
    try:
        opener = urllib.request.build_opener(NoRedirect)
        frozen = fetch_metadata_once(opener, b, a, destination, token, counters)
        archive = download_once(opener, b, frozen, destination, token, counters)
        before = archive.lstat()
        fd = os.open(archive, os.O_RDONLY | os.O_NOFOLLOW)
        with os.fdopen(fd, "rb") as archived:
            need(stat_identity(os.fstat(archived.fileno())) == stat_identity(before),
                 "ARCHIVE_CHANGED_BEFORE_MEMBER_READS")
            with zipfile.ZipFile(archived, "r") as zf:
                members, entries = zip_inventory(zf)
                save(destination / "ZIP_inventory.json", {
                    "binding": b, "artifact": frozen, "entries": entries,
                    "member_payloads_read": 0, "whole_ZIP_verified": True})
                info = members[MANIFEST_MEMBER]
                need(info.file_size == frozen["snapshot_manifest"]["bytes"],
                     "SNAPSHOT_MANIFEST_SIZE")
                with zf.open(info, "r") as stream:
                    raw = stream.read(MANIFEST_CAP + 1)
                compare(pin(raw), frozen["snapshot_manifest"])
                write_new(destination / "subject_snapshot_manifest.json", raw)
                manifest = parse(raw)
                files = validate_manifest(manifest, raw, b, frozen, members)
                output = new_directory(destination / "materialized")
                staging = new_directory(destination / "member_staging")
                for name in manifest["directories"]:
                    (output / name).mkdir(parents=True, exist_ok=True)
                for ordinal, name in enumerate(sorted(files)):
                    copy_member(zf, members[name], output / name, files[name],
                                staging / (str(ordinal).zfill(4) + ".partial"))
                write_new(output / MANIFEST_MEMBER, raw)
            need(stat_identity(os.fstat(archived.fileno())) == stat_identity(before) ==
                 stat_identity(archive.lstat()), "ARCHIVE_CHANGED_DURING_IMPORT")
        roots = {label: output / label for label in ROOT_LABELS}
        actual = inventory(roots, destination / "materialized_inventory.jsonl")
        need(actual["files"] == manifest["files"] and
             actual["directories"] == manifest["directories"] and
             actual["payload_files"] == manifest["payload_files"] and
             actual["payload_bytes"] == manifest["payload_bytes"], "MATERIALIZED_INVENTORY")
        need([(x["label"], x["state"]) for x in actual["roots"]] ==
             [(x["label"], x["state"]) for x in manifest["roots"]], "MATERIALIZED_ROOT_STATES")
        receipt = {
            "schema": "p196.third.staged.snapshot_import_receipt.v1",
            "status": "COMPLETE_OPAQUE_BYTE_CUSTODY_NO_PROOF_ACCEPTANCE",
            "binding": b, "artifact": frozen, "snapshot_manifest": whole(raw),
            "archive_path": str(archive),
            "materialized_directory": str(output),
            "logical_roots": {label: str(roots[label]) for label in ROOT_LABELS},
            "root_states": manifest["roots"], "files": manifest["payload_files"],
            "payload_bytes": manifest["payload_bytes"], "attempted_GETs": counters,
            "whole_archive_retained": True, "subject_calls": 0,
            "Git_mutations": 0, "numeric_job_ids_pending_Root_provider_binding": True,
        }
        save(destination / "import_receipt.json", receipt)
        return receipt
    except Exception as error:
        save(destination / "import_failure.json", {
            "status": "CUSTODY_INCOMPLETE_NO_SEMANTIC_ACCEPTANCE",
            "binding": b, "artifact": a, "attempted_GETs": counters,
            "error_class": type(error).__name__, "error_code": safe_error_code(error),
            "signed_URL_or_credentials_recorded": False,
            "retain_complete_import_directory": str(destination),
            "whole_archive_verified": (destination / "whole_archive_verified.json").exists(),
            "archive_partial_may_exist": True, "subject_calls": 0,
            "Git_mutations": 0, "retry_allowed": False,
        })
        raise CohortError("SNAPSHOT_IMPORT_FAILED_RETAIN_ARCHIVE_AND_LEDGER") from None


def read_argument(path):
    path = absolute_plain(path)
    q = file_pin(path)
    need(q["bytes"] <= MANIFEST_CAP, "ARGUMENT_CAP")
    return parse(read(path, q, MANIFEST_CAP))


def main():
    need(__debug__, "PYTHON_OPTIMIZATION_FORBIDDEN")
    parser = argparse.ArgumentParser(description="Opaque finite-tail cohort snapshot/import only")
    sub = parser.add_subparsers(dest="mode", required=True)
    snapshot_parser = sub.add_parser("snapshot")
    snapshot_parser.add_argument("--binding", type=Path, required=True)
    import_parser = sub.add_parser("import")
    import_parser.add_argument("--binding", type=Path, required=True)
    import_parser.add_argument("--artifact", type=Path, required=True)
    args = parser.parse_args()
    binding = read_argument(args.binding)
    if args.mode == "snapshot":
        result = snapshot(binding, {k: str(v) for k, v in OWNED_ROOTS.items()}, SNAPSHOT_OUTPUT)
    else:
        # The caller must already have checked the separate Root export reservation.
        result = import_snapshot(binding, read_argument(args.artifact), IMPORT_OUTPUT,
                                 os.environ.get("GH_TOKEN", ""))
    print(encode(result).decode("utf-8"), end="", flush=True)


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""One exact original-object transport. No proof/compiler/checker subprocesses."""
import base64
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import resource
import signal
import ssl
import sys
import tarfile
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile
import zlib

REPO = "taco-jpg/p196-algorithm"
PREFIX = "research/checkpoints/original196-quiet-gap-joint-parent-source-kernel-object-once-zlib-data01"
WORKFLOW = ".github/workflows/original196-quiet-gap-joint-parent-source-kernel-object-once-zlib-data01.yml"
ORIGINAL_RUN = 53327476343
ORIGINAL_HEAD = "ec90be2982d73992b6061a9bd5ab70eb935bbc2c"
ARTIFACT_ID = 18476914149
ARTIFACT_NAME = "original196-quiet-gap-family-repair02-four-source-current32-artifact-only-53327476343-target002-compile"
OUTER = {"bytes":391451,"sha256":"4db14b35d15d2f27766c6a2c99d118e46da4a214b2e18c85cf1deb47b9b058db"}
PACKAGE = {"bytes":391289,"sha256":"8c91a0d7def52832e6374518bee82b0d1e952010fda80cfea578f059a72fc0ff","git_blob":"61625fb599fe9557dbebdfb75e6ec8a5c04ed39a"}
OBJECT = {"bytes":1263080,"sha256":"d288e983bafe09b05699c40bb58c4726414cc3bac55bb9c4d8ab349c1636a98d","git_blob":"0bff0d40ec67d7be9c095fe48e161fe468d49246"}
SOURCE = {"bytes":62517,"sha256":"542835cbf2926949e724b3164f7250515ee2f60decf52f7c9f8cb61ecee37dbb","git_blob":"c41e3172ca2f2e0df5b23d9ebc7ed01612d0146a"}
ORIGINAL_RECEIPT = {"bytes":110275,"sha256":"2dee4b622bfc3fde15eb8e2f866e098567f9ecacfa7ea12f79abd9a852cb1522","git_blob":"dd4c8bf05efd889aa8f8f4460a48f3b1bb2aec41"}
ROOT_ADOPTION = {"bytes":7107,"sha256":"cc554d6d56eff95e3c65b4516d044f970970eb5ad4e3a7fe0288184f50bd9d25","git_blob":"6225549cfd4bf0afcf41f31596a50a5c91f4a873"}
PACKAGE_MEMBER = "target002-compile.tar.gz"
OBJECT_MEMBER = "object/P196/OriginalCountObserver/QuietGapJointParentGuardObstruction.olean"
SOURCE_MEMBER = "source/P196/OriginalCountObserver/QuietGapJointParentGuardObstruction.lean"
MEMBER_NAMES = {SOURCE_MEMBER, "compile_receipt.json", "compile.stdout.txt", "compile.stderr.txt", OBJECT_MEMBER}
LIMITS = {"http_requests":4,"signed_redirects":1,"http_seconds":20,"wall_seconds":180,"cpu_seconds":60,"address_space_bytes":536870912,"metadata_bytes":1048576,"tar_bytes":16777216,"members":16,"chunk_bytes":16384,"maximum_chunks":256}
OUTPUT_TRANSPORT = {"kind":"BOUNDED_ZLIB_GIT","algorithm":"zlib","level":9,"wbits":15,"maximum_payload_bytes":4194304,"maximum_decoded_bytes":1263081}
FRAME_PREFIX = "P196_EXACT_OBJECT_TRANSPORT "
REQUESTS = []
START = time.monotonic()

class Stop(Exception):
    pass

def require(test, label):
    if not test:
        raise Stop(label)

def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}

def exact(raw, expected, label):
    found = identity(raw)
    require(all(found[k] == value for k, value in expected.items()), label)
    return found

def check_time():
    require(time.monotonic() - START < LIMITS["wall_seconds"], "wall_deadline")

def stop_alarm(signum, frame):
    raise Stop("wall_deadline")

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def json_bytes(value):
    return (json.dumps(value, ensure_ascii=True, sort_keys=True, indent=2) + "\n").encode("utf-8")

def frame(value):
    check_time()
    print(FRAME_PREFIX + json.dumps(value, ensure_ascii=True, sort_keys=True, separators=(",", ":")), flush=True)

def safe_member(name):
    require(isinstance(name, str) and 0 < len(name) <= 256 and "\\" not in name and "\0" not in name, "unsafe_member_name")
    p = PurePosixPath(name)
    require(not p.is_absolute() and str(p) == name and all(x not in ("", ".", "..") for x in p.parts), "unsafe_member_path")

def signed_url(value):
    require(isinstance(value, str) and 0 < len(value) <= 16384, "signed_location_size")
    u = urllib.parse.urlsplit(value)
    host = (u.hostname or "").lower()
    require(u.scheme == "https" and u.username is None and u.password is None and u.port in (None, 443)
            and not u.fragment and bool(u.query)
            and any(host.endswith(s) and host != s[1:] for s in
                    (".blob.core.windows.net", ".githubusercontent.com", ".amazonaws.com")),
            "signed_location_not_allowed")
    return value

def request_once(url, label, cap, authenticated, redirect=False):
    check_time()
    require(len(REQUESTS) < LIMITS["http_requests"], "request_budget")
    require(label in ("activation_commit", "artifact_metadata", "artifact_zip", "signed_artifact_zip"), "request_label")
    if authenticated:
        base = "https://api.github.com/repos/" + REPO
        routes = {"activation_commit": base + "/commits/" + os.environ.get("GITHUB_SHA", ""),
                  "artifact_metadata": base + "/actions/artifacts/" + str(ARTIFACT_ID),
                  "artifact_zip": base + "/actions/artifacts/" + str(ARTIFACT_ID) + "/zip"}
        require(label in routes and url == routes[label], "authenticated_route")
    else:
        require(label == "signed_artifact_zip" and signed_url(url) == url, "unauthenticated_route")
    headers = {"User-Agent": "P196-exact-original-object-transport", "Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28"}
    if authenticated:
        token = os.environ.get("GITHUB_TOKEN", "")
        require(bool(token), "missing_actions_token")
        headers["Authorization"] = "Bearer " + token
    else:
        require("Authorization" not in headers, "authorization_on_signed_host")
    request = urllib.request.Request(url, headers=headers, method="GET")
    opener = urllib.request.build_opener(NoRedirect(), urllib.request.HTTPSHandler(context=ssl.create_default_context()))
    row = {"label": label, "method": "GET", "authorization_attached": authenticated}
    REQUESTS.append(row)
    try:
        response = opener.open(request, timeout=min(LIMITS["http_seconds"], max(1, LIMITS["wall_seconds"] - (time.monotonic() - START))))
    except urllib.error.HTTPError as exc:
        row["status"] = exc.code
        location = exc.headers.get("Location")
        if redirect and exc.code in (301, 302, 303, 307, 308):
            exc.close()
            require(label == "artifact_zip" and isinstance(location, str), "unexpected_redirect")
            return None, signed_url(urllib.parse.urljoin(url, location))
        exc.close()
        raise Stop("http_stop_" + str(row["status"]))
    with response:
        row["status"] = response.status
        require(response.status == 200, "unexpected_http_status")
        declared = response.headers.get("Content-Length")
        if declared is not None:
            require(declared.isdecimal() and int(declared) <= cap, "declared_response_oversize")
        raw = response.read(cap + 1)
        check_time()
        require(len(raw) <= cap, "response_oversize")
        row["bytes"] = len(raw)
        return raw, None

def metadata(url, label):
    raw, location = request_once(url, label, LIMITS["metadata_bytes"], True)
    require(location is None, "metadata_redirect")
    return json.loads(raw)

def verify_activation(folder):
    require(os.environ.get("GITHUB_REPOSITORY") == REPO
            and os.environ.get("GITHUB_EVENT_NAME") == "push"
            and os.environ.get("GITHUB_REF") == "refs/heads/main"
            and os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "not_original_main_push")
    head = os.environ.get("GITHUB_SHA", "")
    run = os.environ.get("GITHUB_RUN_ID", "")
    require(re.fullmatch(r"[0-9a-f]{40}", head) and run.isdecimal()
            and int(run) > 0 and int(run) != ORIGINAL_RUN, "current_run_identity")
    event_path = Path(os.environ["GITHUB_EVENT_PATH"])
    require(event_path.is_file() and event_path.stat().st_size <= 2097152, "event_file_bounds")
    event = json.loads(event_path.read_bytes())
    manifest_path, activate_path = folder / "MANIFEST.json", folder / "ACTIVATE.json"
    require(manifest_path.is_file() and activate_path.is_file()
            and not manifest_path.is_symlink() and not activate_path.is_symlink()
            and manifest_path.stat().st_size <= 65536 and activate_path.stat().st_size <= 16384, "static_file_bounds")
    raw_m, raw_a = manifest_path.read_bytes(), activate_path.read_bytes()
    m, a = json.loads(raw_m), json.loads(raw_a)
    require(set(a) == {"schema", "repository", "branch", "static_parent", "manifest", "max_attempts", "read_original_artifact_once", "object"},
            "activation_field_set")
    require(a["schema"] == "P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_ACTIVATE_V1"
            and a["repository"] == REPO and a["branch"] == "main"
            and type(a["max_attempts"]) is int and a["max_attempts"] == 1
            and a["read_original_artifact_once"] is True and a["object"] == OBJECT
            and a["manifest"] == identity(raw_m)
            and re.fullmatch(r"[0-9a-f]{40}", a["static_parent"])
            and event.get("before") == a["static_parent"] and event.get("after") == head
            and event.get("ref") == "refs/heads/main"
            and event.get("deleted") is False and event.get("forced") is False,
            "activation_values")
    require(set(m) == {"schema", "status", "repository", "prefix", "workflow_path", "controller", "workflow", "original_run", "original_head", "artifact_id", "artifact_name", "outer_archive", "package", "package_member", "object", "object_member", "source", "original_receipt", "root_adoption", "limits", "allowed_members", "distinct_root_review", "no_proof_execution", "output_transport"},
            "manifest_field_set")
    require(m["schema"] == "P196_EXACT_ORIGINAL_OBJECT_ZLIB_TRANSPORT_MANIFEST_V1"
            and m["status"] == "ROOT_FROZEN_FOR_ONE_TRANSPORT" and m["repository"] == REPO
            and m["prefix"] == PREFIX and m["workflow_path"] == WORKFLOW
            and m["original_run"] == ORIGINAL_RUN and m["original_head"] == ORIGINAL_HEAD
            and m["artifact_id"] == ARTIFACT_ID and m["artifact_name"] == ARTIFACT_NAME
            and m["outer_archive"] == OUTER and m["package"] == PACKAGE
            and m["package_member"] == PACKAGE_MEMBER and m["object"] == OBJECT
            and m["object_member"] == OBJECT_MEMBER and m["source"] == SOURCE
            and m["original_receipt"] == ORIGINAL_RECEIPT and m["root_adoption"] == ROOT_ADOPTION
            and m["limits"] == LIMITS and m["allowed_members"] == sorted(MEMBER_NAMES)
            and m["output_transport"] == OUTPUT_TRANSPORT
            and m["no_proof_execution"] is True, "manifest_values")
    review = m["distinct_root_review"]
    require(isinstance(review, dict) and set(review) == {"git_blob", "bytes", "sha256"}
            and re.fullmatch(r"[0-9a-f]{40}", review["git_blob"])
            and re.fullmatch(r"[0-9a-f]{64}", review["sha256"])
            and type(review["bytes"]) is int and 0 < review["bytes"] < 1048576, "missing_distinct_root_review")
    exact(Path(__file__).read_bytes(), m["controller"], "controller_identity")
    workflow_path = Path(os.environ["GITHUB_WORKSPACE"]) / WORKFLOW
    require(workflow_path.is_file() and not workflow_path.is_symlink(), "workflow_file")
    exact(workflow_path.read_bytes(), m["workflow"], "workflow_identity")
    commit = metadata("https://api.github.com/repos/" + REPO + "/commits/" + head, "activation_commit")
    files = commit.get("files", [])
    require(commit.get("sha") == head and [x.get("sha") for x in commit.get("parents", [])] == [a["static_parent"]]
            and len(files) == 1 and files[0].get("filename") == PREFIX + "/ACTIVATE.json"
            and files[0].get("status") == "added" and files[0].get("sha") == identity(raw_a)["git_blob"],
            "not_sole_activate_child")
    return m, a, run, head

def recover():
    resource.setrlimit(resource.RLIMIT_AS, (LIMITS["address_space_bytes"], LIMITS["address_space_bytes"]))
    resource.setrlimit(resource.RLIMIT_CPU, (LIMITS["cpu_seconds"], LIMITS["cpu_seconds"]))
    resource.setrlimit(resource.RLIMIT_FSIZE, (0, 0))
    signal.signal(signal.SIGALRM, stop_alarm)
    signal.alarm(LIMITS["wall_seconds"])
    folder = Path(__file__).resolve().parent
    manifest, activate, current_run, current_head = verify_activation(folder)
    url = "https://api.github.com/repos/" + REPO + "/actions/artifacts/" + str(ARTIFACT_ID)
    artifact = metadata(url, "artifact_metadata")
    wr = artifact.get("workflow_run", {})
    require(type(artifact.get("id")) is int and artifact["id"] == ARTIFACT_ID
            and artifact.get("name") == ARTIFACT_NAME and artifact.get("expired") is False
            and artifact.get("size_in_bytes") == OUTER["bytes"]
            and artifact.get("digest") == "sha256:" + OUTER["sha256"]
            and wr.get("id") == ORIGINAL_RUN and wr.get("head_sha") == ORIGINAL_HEAD
            and artifact.get("archive_download_url") == url + "/zip", "original_artifact_identity")
    outer, location = request_once(url + "/zip", "artifact_zip", OUTER["bytes"], True, redirect=True)
    if location is not None:
        outer, second = request_once(location, "signed_artifact_zip", OUTER["bytes"], False)
        require(second is None, "second_signed_redirect_forbidden")
    exact(outer, OUTER, "outer_zip_identity")
    with zipfile.ZipFile(io.BytesIO(outer), "r") as z:
        entries = z.infolist()
        require(len(entries) == 1, "zip_member_count")
        entry = entries[0]
        safe_member(entry.filename)
        require(entry.filename == PACKAGE_MEMBER and not entry.is_dir()
                and entry.file_size == PACKAGE["bytes"] and not (entry.flag_bits & 1)
                and entry.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED)
                and ((entry.external_attr >> 16) & 0o170000) not in (0o120000, 0o060000, 0o020000),
                "zip_package_metadata")
        with z.open(entry, "r") as stream:
            package = stream.read(PACKAGE["bytes"] + 1)
        exact(package, PACKAGE, "package_identity")
    decoder = zlib.decompressobj(31)
    tar_raw = decoder.decompress(package, LIMITS["tar_bytes"] + 1)
    require(len(tar_raw) <= LIMITS["tar_bytes"] and decoder.eof
            and decoder.unused_data == b"" and decoder.unconsumed_tail == b"", "gzip_bound_or_trailing_data")
    extra = decoder.flush()
    require(extra == b"", "gzip_flush_output")
    members = []
    with tarfile.open(fileobj=io.BytesIO(tar_raw), mode="r:") as archive:
        for item in archive:
            check_time()
            require(len(members) < LIMITS["members"], "tar_member_limit")
            safe_member(item.name)
            require(item.isfile() and not item.issym() and not item.islnk()
                    and 0 <= item.size <= LIMITS["tar_bytes"], "tar_member_type_or_size")
            members.append(item)
        require(len(members) == 5 and len({x.name for x in members}) == 5
                and {x.name for x in members} == MEMBER_NAMES, "tar_exact_member_set")
        match = [x for x in members if x.name == OBJECT_MEMBER]
        require(len(match) == 1 and match[0].size == OBJECT["bytes"], "object_member_identity")
        require(next(x for x in members if x.name == SOURCE_MEMBER).size == SOURCE["bytes"], "source_member_size")
        stream = archive.extractfile(match[0])
        require(stream is not None, "object_member_unreadable")
        with stream:
            raw = stream.read(OBJECT["bytes"] + 1)
    exact(raw, OBJECT, "raw_object_identity")
    payload = zlib.compress(raw, level=OUTPUT_TRANSPORT["level"])
    require(0 < len(payload) <= OUTPUT_TRANSPORT["maximum_payload_bytes"], "compressed_payload_bound")
    payload_identity = identity(payload)
    check_time()
    verify_decoder = zlib.decompressobj(OUTPUT_TRANSPORT["wbits"])
    decoded = verify_decoder.decompress(payload, OUTPUT_TRANSPORT["maximum_decoded_bytes"])
    require(len(decoded) == OBJECT["bytes"] and verify_decoder.eof
            and verify_decoder.unused_data == b"" and verify_decoder.unconsumed_tail == b"",
            "compressed_roundtrip_bound_or_trailing_data")
    require(verify_decoder.flush() == b"", "compressed_roundtrip_flush_output")
    exact(decoded, OBJECT, "compressed_roundtrip_object_identity")
    require(decoded == raw, "compressed_roundtrip_bytes")
    descriptor = {"schema": "p196-exact-zlib-source-kernel-object-carrier-v1", "original_path": OBJECT_MEMBER,
                  "object": OBJECT, "compressed": payload_identity, "algorithm": "zlib",
                  "payload_path": "object/" + OBJECT["git_blob"] + ".olean.zlib",
                  "byte_verification": "ALL_UNCOMPRESSED_OBJECT_IDENTITIES_VERIFIED",
                  "original_source_compile_kernel_receipt": ORIGINAL_RECEIPT, "Root_adoption": ROOT_ADOPTION,
                  "imported_driver_status": "IMPORTED_AXIOM_AUDIT_REJECTED", "no_acceptance_credit": True}
    descriptor_raw = json_bytes(descriptor)
    count = (len(payload) + LIMITS["chunk_bytes"] - 1) // LIMITS["chunk_bytes"]
    require(0 < count <= LIMITS["maximum_chunks"], "chunk_budget")
    receipt = {"schema": "P196_SOURCE_KERNEL_OBJECT_ZLIB_DATA_RECEIPT_V1", "status": "EXACT_SOURCE_KERNEL_OBJECT_COMPRESSED_DATA_ONLY",
               "repository": REPO, "current_run": current_run, "current_attempt": 1, "current_head": current_head,
               "manifest": identity((folder / "MANIFEST.json").read_bytes()), "controller": manifest["controller"],
               "original_run": ORIGINAL_RUN, "original_head": ORIGINAL_HEAD, "artifact_id": ARTIFACT_ID,
               "artifact_name": ARTIFACT_NAME, "artifact_metadata": artifact, "outer_archive": OUTER, "package": PACKAGE,
               "package_member": PACKAGE_MEMBER, "tar_bytes": len(tar_raw),
               "tar_members": [{"name": x.name, "bytes": x.size} for x in members],
               "extracted_member": OBJECT_MEMBER, "source": SOURCE, "object": OBJECT,
               "output_transport": OUTPUT_TRANSPORT, "compressed_payload": payload_identity,
               "descriptor": identity(descriptor_raw), "compressed_roundtrip_verified": True,
               "original_source_compile_kernel_receipt": ORIGINAL_RECEIPT, "Root_adoption": ROOT_ADOPTION,
               "imported_driver_status": "IMPORTED_AXIOM_AUDIT_REJECTED", "no_acceptance_credit": True,
               "requests": REQUESTS, "limits": LIMITS, "chunk_count": count, "chunk_bytes": LIMITS["chunk_bytes"],
               "compiler_invocations": 0, "checker_invocations": 0, "source_entries": 0,
               "original_job_log_endpoint_reads": 0, "repository_mutations": 0,
               "provider_rebuilds": 0, "archive_extractions_to_filesystem": 0,
               "non_object_tar_file_contents_read": 0, "signed_redirect_authorization_forwarded": False,
               "request_retries": 0, "elapsed_seconds": time.monotonic() - START}
    receipt_raw = json_bytes(receipt)
    frame({"schema": "P196_EXACT_OBJECT_ZLIB_TRANSPORT_FRAME_V1", "kind": "begin",
           "object": OBJECT, "compressed_payload": payload_identity, "chunk_count": count,
           "chunk_bytes": LIMITS["chunk_bytes"], "output_transport": OUTPUT_TRANSPORT})
    for i in range(count):
        offset = i * LIMITS["chunk_bytes"]
        part = payload[offset:offset + LIMITS["chunk_bytes"]]
        frame({"schema": "P196_EXACT_OBJECT_ZLIB_TRANSPORT_FRAME_V1", "kind": "payload_chunk",
               "object_git_blob": OBJECT["git_blob"], "payload_git_blob": payload_identity["git_blob"],
               "index": i + 1, "offset": offset, "bytes": len(part), "sha256": hashlib.sha256(part).hexdigest(),
               "data_b64": base64.b64encode(part).decode("ascii")})
    frame({"schema": "P196_EXACT_OBJECT_ZLIB_TRANSPORT_FRAME_V1", "kind": "descriptor",
           "identity": identity(descriptor_raw), "data_b64": base64.b64encode(descriptor_raw).decode("ascii")})
    frame({"schema": "P196_EXACT_OBJECT_ZLIB_TRANSPORT_FRAME_V1", "kind": "receipt", "identity": identity(receipt_raw),
           "data_b64": base64.b64encode(receipt_raw).decode("ascii")})
    frame({"schema": "P196_EXACT_OBJECT_ZLIB_TRANSPORT_FRAME_V1", "kind": "complete", "object": OBJECT,
           "compressed_payload": payload_identity, "descriptor": identity(descriptor_raw),
           "receipt": identity(receipt_raw), "chunk_count": count})
    signal.alarm(0)

if __name__ == "__main__":
    try:
        recover()
    except BaseException as exc:
        reason = str(exc) if isinstance(exc, Stop) and re.fullmatch(r"[a-z0-9_]+", str(exc)) else "bounded_transport_exception"
        print(FRAME_PREFIX + json.dumps({"schema": "P196_EXACT_OBJECT_TRANSPORT_FRAME_V1", "kind": "stop", "reason": reason,
                                        "requests": REQUESTS, "compiler_invocations": 0, "source_entries": 0,
                                        "automatic_retry": False}, sort_keys=True, separators=(",", ":")), flush=True)
        sys.exit(1)

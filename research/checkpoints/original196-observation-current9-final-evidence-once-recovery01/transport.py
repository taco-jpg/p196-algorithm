#!/usr/bin/env python3
"""Recover one exact original evidence checkpoint. No proof/compiler/checker subprocesses."""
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
PREFIX = "research/checkpoints/original196-observation-current9-final-evidence-once-recovery01"
WORKFLOW = ".github/workflows/original196-observation-current9-final-evidence-once-recovery01.yml"
ORIGINAL_RUN = 53274748524
ORIGINAL_JOB = 164983455415
ORIGINAL_HEAD = "47e569a2d5500872e5ee693818d4e8c5ae55a970"
ORIGINAL_CONTROLLER = {"bytes":503299,"sha256":"2f471366f84b8567c2824f9242ae4018329eca59c969a43fc75d4529a8c69c80","git_blob":"3e7504d53a67d5633025f5b13ca4fb7a862b8cec"}
ORIGINAL_MANIFEST = {"bytes":103357,"sha256":"2c7f73448cd68de96c4f68000fb72c8c23cd9e599a2c9495291514f2bb42ae8f","git_blob":"38e963a9ba98271a3b1b844b85ca792a1941a6d1"}
TERMINAL_METADATA = {"bytes":79362,"sha256":"02c1aa773f5984491d0b4f0ecc4e4a4b99d66d7265539ea716441caebab146d1","git_blob":"7ace589686602c53a6786834c26ee767b4b1ce83"}
ARTIFACT_ID = 18456359145
ARTIFACT_NAME = "original196-prebadge-observation-part01-repair-parts02-03-continuation-current9-artifact-only-53274748524-cohort-final"
OUTER = {"bytes":375001,"sha256":"820f5152eba2538263ffe4d91659952e69fd06cdaeb77476fac725c16e784b0c"}
PACKAGE_MEMBER = "cohort-final.tar.gz"
SELECTED_TARGETS = [{"index":1,"module":"P196.VerticalStack.PrebadgeFixedObservationPart01","source":{"bytes":21548,"sha256":"36c1f06f3af01da81e7f00bdd8108aa8c461ed5688921a23282c5314e8d0ea02","git_blob":"6d13a73be614cf3edd6ef862d1c8379c0527b54a"}},{"index":2,"module":"P196.VerticalStack.PrebadgeFixedObservationPart02","source":{"bytes":60621,"sha256":"29f3b75990b1b673b9e0589b9c258e3cd1981ab4674131622ff9a8ba79ba71a3","git_blob":"32b4f270552a366c57055b65675080e4ad76c0b0"}},{"index":3,"module":"P196.VerticalStack.PrebadgeFixedObservationPart03","source":{"bytes":64183,"sha256":"e7d0f40db15a86f05b818ce9f9c2717b6bba6b8eb86e7a66365f074c170a2951","git_blob":"8d7552866eaf171de04592c8b3e883107464f2cd"}}]
REQUIRED_MEMBER_NAMES = ["summary.json","target001.json","target002.json","target003.json"]
LIMITS = {"http_requests":4,"signed_redirects":1,"http_seconds":20,"wall_seconds":180,"cpu_seconds":60,"address_space_bytes":536870912,"metadata_bytes":1048576,"package_bytes":1048576,"tar_bytes":16777216,"members":512,"chunk_bytes":16384,"maximum_chunks":64,"selected_file_bytes":1048576,"total_output_bytes":2097152,"maximum_total_chunks":132}
FRAME_PREFIX = "P196_ORIGINAL_CHECKPOINT_RECOVERY "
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
    require(set(a) == {"schema", "repository", "branch", "static_parent", "manifest", "max_attempts", "read_original_artifact_once", "original_artifact"},
            "activation_field_set")
    require(a["schema"] == "P196_ORIGINAL_CHECKPOINT_RECOVERY_ACTIVATE_V1"
            and a["repository"] == REPO and a["branch"] == "main"
            and type(a["max_attempts"]) is int and a["max_attempts"] == 1
            and a["read_original_artifact_once"] is True and a["original_artifact"] == {"id": ARTIFACT_ID, "outer_archive": OUTER}
            and a["manifest"] == identity(raw_m)
            and re.fullmatch(r"[0-9a-f]{40}", a["static_parent"])
            and event.get("before") == a["static_parent"] and event.get("after") == head
            and event.get("ref") == "refs/heads/main"
            and event.get("deleted") is False and event.get("forced") is False,
            "activation_values")
    expected = {
        "schema": "P196_ORIGINAL_CHECKPOINT_RECOVERY_MANIFEST_V1",
        "status": "ROOT_FROZEN_FOR_ONE_EVIDENCE_RECOVERY",
        "repository": REPO, "prefix": PREFIX, "workflow_path": WORKFLOW,
        "original_run": ORIGINAL_RUN, "original_job": ORIGINAL_JOB, "original_head": ORIGINAL_HEAD,
        "original_controller": ORIGINAL_CONTROLLER, "original_manifest": ORIGINAL_MANIFEST,
        "terminal_metadata": TERMINAL_METADATA, "artifact_id": ARTIFACT_ID, "artifact_name": ARTIFACT_NAME,
        "outer_archive": OUTER, "package_member": PACKAGE_MEMBER,
        "expected_package_identity": None, "selected_targets": SELECTED_TARGETS,
        "required_member_names": REQUIRED_MEMBER_NAMES, "limits": LIMITS, "no_proof_execution": True,
        "original_job_log_endpoint_state": "ATTEMPTED_CONSUMED_NO_RECALL"}
    require(set(m) == set(expected) | {"controller", "workflow", "distinct_root_review"},
            "manifest_field_set")
    require(all(m[k] == v for k, v in expected.items()), "manifest_values")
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
                and 0 < entry.file_size <= LIMITS["package_bytes"] and not (entry.flag_bits & 1)
                and entry.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED)
                and ((entry.external_attr >> 16) & 0o170000) not in (0o120000, 0o060000, 0o020000),
                "zip_package_metadata")
        with z.open(entry, "r") as stream:
            package = stream.read(LIMITS["package_bytes"] + 1)
        require(len(package) == entry.file_size, "complete_unique_package")
    decoder = zlib.decompressobj(31)
    tar_raw = decoder.decompress(package, LIMITS["tar_bytes"] + 1)
    require(len(tar_raw) <= LIMITS["tar_bytes"] and decoder.eof
            and decoder.unused_data == b"" and decoder.unconsumed_tail == b"", "gzip_bound_or_trailing_data")
    require(decoder.flush() == b"", "gzip_flush_output")
    payloads = {"original-cohort-final.zip": outer}
    stream_checks, inventory, summaries = [], [], []
    with tarfile.open(fileobj=io.BytesIO(tar_raw), mode="r:") as archive:
        members = {}
        for item in archive:
            check_time()
            require(len(members) < LIMITS["members"], "tar_member_limit")
            safe_member(item.name)
            require(item.isfile() and not item.issym() and not item.islnk()
                    and 0 <= item.size <= LIMITS["tar_bytes"] and item.name not in members,
                    "tar_member_type_size_or_duplicate")
            members[item.name] = item
            inventory.append({"name": item.name, "bytes": item.size})
        require(all(n in members for n in REQUIRED_MEMBER_NAMES), "required_checkpoint_records")
        for name in REQUIRED_MEMBER_NAMES:
            item = members[name]
            require(item.size <= LIMITS["selected_file_bytes"], "selected_file_size")
            stream = archive.extractfile(item)
            require(stream is not None, "selected_file_unreadable")
            with stream:
                data = stream.read(item.size + 1)
            require(len(data) == item.size, "selected_file_short_read")
            payloads[name] = data
        summary = json.loads(payloads["summary.json"])
        require(str(summary.get("run_id")) == str(ORIGINAL_RUN)
                and summary.get("head") == ORIGINAL_HEAD
                and len(summary.get("targets", [])) == len(SELECTED_TARGETS), "original_summary_identity")
        for target in SELECTED_TARGETS:
            tag = "target" + str(target["index"]).zfill(3)
            record = json.loads(payloads[tag + ".json"])
            rows = [x for x in summary["targets"] if x.get("module") == target["module"]]
            require(len(rows) == 1, "one_original_summary_target")
            row = rows[0]
            require(record.get("module") == target["module"] and record.get("source") == target["source"]
                    and record.get("source_commit") == ORIGINAL_HEAD and record.get("input_manifest") == ORIGINAL_MANIFEST
                    and row.get("source") == target["source"]
                    and record.get("invocations") == row.get("invocations") == 1
                    and record.get("status") == row.get("status")
                    and record.get("verification_status") == row.get("verification_status")
                    and record.get("original_entry") == row.get("original_entry"), "complete_original_record_join")
            exact(record["exact_source_utf8"].encode("utf-8"), target["source"], "original_source_identity")
            binding = record["original_entry"]["binding"]
            require(binding.get("run_id") == str(ORIGINAL_RUN) and binding.get("job_id") == ORIGINAL_JOB
                    and binding.get("head") == ORIGINAL_HEAD and binding.get("source") == target["source"]
                    and binding.get("module") == target["module"]
                    and binding.get("manifest") == ORIGINAL_MANIFEST, "original_entry_binding")
            allowed = {"compile": tag + "-compile", "official_checker": tag + "-official-checker",
                       "imported_axiom_audit": tag + "-imported-audit"}
            stages = record.get("stages", {})
            require("compile" in stages and set(stages) <= set(allowed), "original_stage_names")
            for stage_name, stage in stages.items():
                require(stage.get("label") == allowed[stage_name], "original_stage_label")
                for channel in ("stdout", "stderr"):
                    name = stage["label"] + "." + channel + ".txt"
                    require(name in members and members[name].size <= LIMITS["selected_file_bytes"], "original_stream_member")
                    stream = archive.extractfile(members[name])
                    require(stream is not None, "original_stream_unreadable")
                    with stream:
                        data = stream.read(members[name].size + 1)
                    require(len(data) == members[name].size and data == stage[channel].encode("utf-8"),
                            "original_stream_complete_bytes")
                    exact(data, stage[channel + "_identity"], "original_stream_identity")
                    stream_checks.append({"name": name, "identity": identity(data), "complete_record": tag + ".json",
                                          "stage": stage_name, "channel": channel, "exact_embedded_bytes": True})
            summaries.append({"index": target["index"], "source": target["source"], "module": target["module"],
                              "receipt": identity(payloads[tag + ".json"]), "status": record.get("status"),
                              "verification_status": record.get("verification_status"),
                              "invocations": record.get("invocations"), "stage_names": list(stages)})
    require(sum(len(data) for data in payloads.values()) <= LIMITS["total_output_bytes"], "total_output_budget")
    files = []
    for name, data in payloads.items():
        count = (len(data) + LIMITS["chunk_bytes"] - 1) // LIMITS["chunk_bytes"]
        require(0 < count <= LIMITS["maximum_chunks"], "per_file_chunk_budget")
        files.append({"name": name, "identity": identity(data), "chunk_count": count})
    total_chunks = sum(f["chunk_count"] for f in files)
    require(total_chunks <= LIMITS["maximum_total_chunks"], "aggregate_chunk_budget")
    receipt = {"schema": "P196_ORIGINAL_CHECKPOINT_RECOVERY_RECEIPT_V1",
               "status": "EXACT_CHECKPOINT_BYTES_RECOVERED_NO_NATIVE_ADOPTION",
               "repository": REPO, "current_run": current_run, "current_head": current_head, "current_attempt": 1,
               "manifest": identity((folder / "MANIFEST.json").read_bytes()),
               "controller": identity(Path(__file__).read_bytes()),
               "original_run": ORIGINAL_RUN, "original_job": ORIGINAL_JOB, "original_head": ORIGINAL_HEAD,
               "original_controller": ORIGINAL_CONTROLLER, "original_manifest": ORIGINAL_MANIFEST,
               "terminal_metadata": TERMINAL_METADATA, "artifact_id": ARTIFACT_ID, "artifact_name": ARTIFACT_NAME,
               "outer_archive": identity(outer), "package_member": PACKAGE_MEMBER, "package": identity(package),
               "package_identity_provenance": "COMPUTED_FROM_UNIQUE_MEMBER_OF_EXACT_HASH_PINNED_ORIGINAL_ZIP",
               "decompressed_tar": identity(tar_raw), "archive_members": inventory,
               "recovered_files": files, "complete_stream_checks": stream_checks, "original_target_records": summaries,
               "summary_snapshot": "BEFORE_RECORDING_THE_COHORT_FINAL_ARTIFACT_ITSELF",
               "all_selected_file_bytes_preserved": True, "all_recorded_stream_bytes_match_original_members": True,
               "compiler_invocations": 0, "checker_invocations": 0, "source_entries": 0,
               "original_job_log_endpoint_reads": 0, "repository_mutations": 0, "provider_rebuilds": 0,
               "archive_extractions_to_filesystem": 0, "native_adoptions": 0, "request_retries": 0,
               "signed_redirect_authorization_forwarded": False, "requests": REQUESTS,
               "limits": LIMITS, "chunk_count": total_chunks, "elapsed_seconds": time.monotonic() - START}
    frame({"schema": "P196_ORIGINAL_CHECKPOINT_RECOVERY_FRAME_V1", "kind": "begin", "files": files,
           "chunk_bytes": LIMITS["chunk_bytes"], "chunk_count": total_chunks,
           "original_run": ORIGINAL_RUN, "artifact_id": ARTIFACT_ID, "outer_archive": OUTER})
    for file in files:
        data = payloads[file["name"]]
        for index, offset in enumerate(range(0, len(data), LIMITS["chunk_bytes"]), 1):
            part = data[offset:offset + LIMITS["chunk_bytes"]]
            frame({"schema": "P196_ORIGINAL_CHECKPOINT_RECOVERY_FRAME_V1", "kind": "evidence_chunk",
                   "name": file["name"], "index": index, "offset": offset, "bytes": len(part),
                   "sha256": hashlib.sha256(part).hexdigest(), "data_b64": base64.b64encode(part).decode("ascii")})
    receipt_raw = json_bytes(receipt)
    frame({"schema": "P196_ORIGINAL_CHECKPOINT_RECOVERY_FRAME_V1", "kind": "receipt",
           "identity": identity(receipt_raw), "data_b64": base64.b64encode(receipt_raw).decode("ascii")})
    frame({"schema": "P196_ORIGINAL_CHECKPOINT_RECOVERY_FRAME_V1", "kind": "complete",
           "files": files, "receipt": identity(receipt_raw), "chunk_count": total_chunks})
    signal.alarm(0)

if __name__ == "__main__":
    try:
        recover()
    except BaseException as exc:
        reason = str(exc) if isinstance(exc, Stop) and re.fullmatch(r"[a-z0-9_]+", str(exc)) else "bounded_transport_exception"
        print(FRAME_PREFIX + json.dumps({"schema": "P196_ORIGINAL_CHECKPOINT_RECOVERY_FRAME_V1", "kind": "stop", "reason": reason,
                                        "requests": REQUESTS, "compiler_invocations": 0, "source_entries": 0,
                                        "automatic_retry": False}, sort_keys=True, separators=(",", ":")), flush=True)
        sys.exit(1)

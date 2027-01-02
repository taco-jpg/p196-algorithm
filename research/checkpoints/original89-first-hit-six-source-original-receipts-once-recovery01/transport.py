#!/usr/bin/env python3
"""One pinned original receipt-artifact recovery. No log endpoint or proof execution."""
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
PREFIX = "research/checkpoints/original89-first-hit-six-source-original-receipts-once-recovery01"
WORKFLOW = ".github/workflows/original89-first-hit-six-source-original-receipts-once-recovery01.yml"
ORIGINAL_RUN = 53291752914
ORIGINAL_JOB = 165037542289
ORIGINAL_HEAD = "872844eacbb04871b3a6e04f015893e888f3900d"
ORIGINAL_CONTROLLER = {"bytes":955567,"sha256":"ff0aa92afe60c00f729587d30d8867286c447730666f0881f46bd929c1dadbb3","git_blob":"26c51c28e36393807425fced103cae14a48fede6"}
ARTIFACT_ID = 18465001321
ARTIFACT_NAME = "original89-first-hit-six-source-current33-artifact-only-53291752914-cohort-final"
OUTER = {"bytes":780950,"sha256":"b226d3102a1f07c1a1d16f4e09e12939231133539fa2ac944585e3708a4cad5a"}
PACKAGE_MEMBER = "cohort-final.tar.gz"
PACKAGE_BOUND_BYTES = 780950
SELECTED_TARGETS = [{"index":1,"module":"P196.OriginalCountObserver.FirstHit89","source":{"bytes":12230,"sha256":"c1b7ce979aebd405a3e94cc9abb94f1e69c49f6e41cd221dc53af584480a07bc","git_blob":"b8793e9fed75c86dab6dc105d5de0cca80a4bb6e"}},{"index":2,"module":"P196.OriginalCountObserver.FirstHit89PrefixFamily","source":{"bytes":4285,"sha256":"d0faf2bb5c56c7097e109c1d41c225619c9a8fc9de203115863c181ef5f68de0","git_blob":"c842eb7d70e36df9323422fc58bc3d663440352f"}},{"index":3,"module":"P196.OriginalCountObserver.FirstHit89ReachData","source":{"bytes":661447,"sha256":"d2563ed46c81e6232a7a7f57e9567bd86f75b7e3792e13c458c768196b78730b","git_blob":"b37e9c8f027c62caea1303e2ff60627435e086c9"}},{"index":4,"module":"P196.OriginalCountObserver.FirstHit89QueryData","source":{"bytes":223508,"sha256":"22bd2aa8487af1d1d9a00375b35d8caf8d738d2830ac19ebad0988bbb88f0a41","git_blob":"317723ae45bcec0ee9ad1ebca71a80f36ed19e46"}},{"index":5,"module":"P196.OriginalCountObserver.FirstHit89InverseCertificate","source":{"bytes":78253,"sha256":"b35930954a5e4558af5b01aa9d235a7e04ce8c6e719fae39f9a45975030ea922","git_blob":"8509c9be71558534f3da646b2010ff8261c9d106"}},{"index":6,"module":"P196.OriginalCountObserver.FirstHit89FibreSeparation","source":{"bytes":45170,"sha256":"dc65a7cb978ad8be98d40e23bf7b69fcad0db577f3ebd7e6776d5676abfb0a54","git_blob":"0e83e3138abd098a9586d01fefed7f1e11720399"}}]
READABLE_MEMBERS = set(["summary.json","target001.json","target002.json","target003.json","target004.json","target005.json","target006.json","targets/target001.json","targets/target002.json","targets/target003.json","targets/target004.json","targets/target005.json","targets/target006.json"])
LIMITS = {"http_requests":4,"signed_redirects":1,"http_seconds":20,"wall_seconds":180,"cpu_seconds":60,"address_space_bytes":536870912,"metadata_bytes":1048576,"tar_bytes":16777216,"members":1024,"chunk_bytes":16384,"maximum_chunks":256}
OUTPUT_TRANSPORT = {"kind":"BOUNDED_ZLIB_EXACT_RECEIPT_BUNDLE","algorithm":"zlib","level":9,"wbits":15,"strategy":"Z_FIXED","maximum_payload_bytes":4194304,"maximum_decoded_bytes":17039361,"maximum_header_bytes":65536,"bundle_magic":"P196_EXACT_ORIGINAL_RECEIPTS_V1\n","bundle_encoding":"magic || uint32be(header_bytes) || exact_UTF8_JSON_header || concatenated_original_member_bytes"}
ACTIVATION_SELECTION = {"original_run": ORIGINAL_RUN, "original_job": ORIGINAL_JOB, "original_head": ORIGINAL_HEAD,
                        "artifact_id": ARTIFACT_ID, "outer_archive": OUTER, "selected_targets": SELECTED_TARGETS}
FRAME_PREFIX = "P196_EXACT_ORIGINAL_RECEIPTS_TRANSPORT "
FRAME_SCHEMA = "P196_EXACT_ORIGINAL_RECEIPTS_ZLIB_FRAME_V1"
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
    require(set(a) == {"schema", "repository", "branch", "static_parent", "manifest", "max_attempts", "read_original_artifact_once", "selection"},
            "activation_field_set")
    require(a["schema"] == "P196_EXACT_ORIGINAL_RECEIPTS_RECOVERY_ACTIVATE_V1"
            and a["repository"] == REPO and a["branch"] == "main"
            and type(a["max_attempts"]) is int and a["max_attempts"] == 1
            and a["read_original_artifact_once"] is True and a["selection"] == ACTIVATION_SELECTION
            and a["manifest"] == identity(raw_m)
            and re.fullmatch(r"[0-9a-f]{40}", a["static_parent"])
            and event.get("before") == a["static_parent"] and event.get("after") == head
            and event.get("ref") == "refs/heads/main"
            and event.get("deleted") is False and event.get("forced") is False,
            "activation_values")
    require(set(m) == {"schema", "status", "repository", "prefix", "workflow_path", "controller", "workflow",
                       "original_run", "original_job", "original_head", "original_controller", "artifact_id",
                       "artifact_name", "outer_archive", "package_member", "package_bound_bytes",
                       "selected_targets", "limits", "readable_members", "distinct_root_review",
                       "no_proof_execution", "original_log_endpoint_status", "output_transport"},
            "manifest_field_set")
    require(m["schema"] == "P196_EXACT_ORIGINAL_RECEIPTS_ZLIB_RECOVERY_MANIFEST_V1"
            and m["status"] == "ROOT_FROZEN_FOR_ONE_TRANSPORT" and m["repository"] == REPO
            and m["prefix"] == PREFIX and m["workflow_path"] == WORKFLOW
            and m["original_run"] == ORIGINAL_RUN and m["original_job"] == ORIGINAL_JOB
            and m["original_head"] == ORIGINAL_HEAD and m["original_controller"] == ORIGINAL_CONTROLLER
            and m["artifact_id"] == ARTIFACT_ID and m["artifact_name"] == ARTIFACT_NAME
            and m["outer_archive"] == OUTER and m["package_member"] == PACKAGE_MEMBER
            and m["package_bound_bytes"] == PACKAGE_BOUND_BYTES
            and m["selected_targets"] == SELECTED_TARGETS and m["limits"] == LIMITS
            and m["readable_members"] == sorted(READABLE_MEMBERS)
            and m["output_transport"] == OUTPUT_TRANSPORT
            and m["no_proof_execution"] is True
            and m["original_log_endpoint_status"] == "CONSUMED_UNCERTAIN_NEVER_READ",
            "manifest_values")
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

def unique_json_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate_original_json_key")
        result[key] = value
    return result

def original_json(raw):
    require(0 < len(raw) <= LIMITS["tar_bytes"], "original_json_size")
    return json.loads(raw.decode("utf-8"), object_pairs_hook=unique_json_object)

def selected_evidence(raw_files):
    require("summary.json" in raw_files, "original_summary_missing")
    summary = original_json(raw_files["summary.json"])
    require(isinstance(summary, dict)
            and summary.get("schema") == "FFBA_PADDED_ARTIFACT_ONLY_RESULT_V1"
            and summary.get("run_id") == str(ORIGINAL_RUN)
            and summary.get("head") == ORIGINAL_HEAD
            and summary.get("branch") == "main", "original_summary_identity")
    targets = summary.get("targets")
    require(isinstance(targets, list) and len(targets) == len(SELECTED_TARGETS),
            "original_summary_target_count")
    ordered = [("summary.json", raw_files["summary.json"])]
    statuses = []
    for expected, target in zip(SELECTED_TARGETS, targets):
        require(isinstance(target, dict) and target.get("module") == expected["module"]
                and target.get("source") == expected["source"], "original_summary_target_identity")
        name = "target" + str(expected["index"]).zfill(3) + ".json"
        candidates = [p for p in (name, "targets/" + name) if p in raw_files]
        require(len(candidates) == 1, "original_target_receipt_coverage")
        path = candidates[0]
        raw = raw_files[path]
        record = original_json(raw)
        require(isinstance(record, dict) and record.get("module") == expected["module"]
                and record.get("source") == expected["source"], "original_target_receipt_identity")
        for key in ("status", "verification_status", "invocations", "record_path", "blocked_by", "original_entry"):
            require(record.get(key, [] if key == "blocked_by" else None)
                    == target.get(key, [] if key == "blocked_by" else None),
                    "original_summary_receipt_join")
        require(isinstance(record.get("status"), str)
                and (record.get("invocations") is None
                     or type(record.get("invocations")) is int and record["invocations"] in (0, 1)),
                "original_receipt_status_shape")
        if "source_commit" in record:
            require(record["source_commit"] == ORIGINAL_HEAD, "original_receipt_head")
        entry = record.get("original_entry")
        if entry is not None:
            require(isinstance(entry, dict) and isinstance(entry.get("binding"), dict),
                    "original_receipt_binding_shape")
            binding = entry["binding"]
            require(binding.get("run_id") == str(ORIGINAL_RUN)
                    and type(binding.get("run_attempt")) is int and binding["run_attempt"] == 1
                    and binding.get("head") == ORIGINAL_HEAD
                    and type(binding.get("job_id")) is int and binding["job_id"] == ORIGINAL_JOB
                    and binding.get("controller") == ORIGINAL_CONTROLLER
                    and binding.get("module") == expected["module"]
                    and binding.get("source") == expected["source"], "original_receipt_binding_identity")
        stages = record.get("stages", {})
        require(isinstance(stages, dict), "original_stage_shape")
        stage_statuses = {}
        for label, stage in stages.items():
            require(isinstance(label, str) and isinstance(stage, dict), "original_stage_entry")
            stage_statuses[label] = {k: stage[k] for k in
                                    ("label", "exit_code", "wall_timeout", "elapsed_seconds",
                                     "stdout_identity", "stderr_identity") if k in stage}
        ordered.append((path, raw))
        statuses.append({"index": expected["index"], "module": expected["module"],
                         "source": expected["source"], "member": path, "receipt": identity(raw),
                         "status": record["status"],
                         "verification_status": record.get("verification_status"),
                         "invocations": record.get("invocations"),
                         "original_entry_present": entry is not None,
                         "original_entry_commit": entry.get("commit") if entry is not None else None,
                         "object": record.get("object"),
                         "blocked_by": record.get("blocked_by", []), "stages": stage_statuses})
    require(len(ordered) == 7 and {name for name, _ in ordered} == set(raw_files),
            "unexpected_selected_receipt_alias")
    return ordered, {"summary_status": summary.get("status"),
                     "summary_identity": identity(raw_files["summary.json"]),
                     "targets": statuses,
                     "qualification": "Literal original record fields only; no reconstructed or promoted proof status."}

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
    outer_identity = exact(outer, OUTER, "outer_zip_identity")
    with zipfile.ZipFile(io.BytesIO(outer), "r") as z:
        entries = z.infolist()
        require(len(entries) == 1, "zip_member_count")
        entry = entries[0]
        safe_member(entry.filename)
        require(entry.filename == PACKAGE_MEMBER and not entry.is_dir()
                and 0 < entry.file_size <= PACKAGE_BOUND_BYTES and not (entry.flag_bits & 1)
                and entry.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED)
                and ((entry.external_attr >> 16) & 0o170000) not in (0o120000, 0o060000, 0o020000),
                "zip_package_metadata")
        with z.open(entry, "r") as stream:
            package = stream.read(PACKAGE_BOUND_BYTES + 1)
        require(len(package) == entry.file_size, "zip_package_size")
    package_identity = identity(package)
    decoder = zlib.decompressobj(31)
    tar_raw = decoder.decompress(package, LIMITS["tar_bytes"] + 1)
    require(len(tar_raw) <= LIMITS["tar_bytes"] and decoder.eof
            and decoder.unused_data == b"" and decoder.unconsumed_tail == b"", "gzip_bound_or_trailing_data")
    require(decoder.flush() == b"", "gzip_flush_output")
    members, raw_files, seen = [], {}, set()
    with tarfile.open(fileobj=io.BytesIO(tar_raw), mode="r:") as archive:
        for item in archive:
            check_time()
            require(len(members) < LIMITS["members"], "tar_member_limit")
            safe_member(item.name)
            require(item.name not in seen and item.isfile() and not item.issym() and not item.islnk()
                    and not getattr(item, "sparse", None)
                    and 0 <= item.size <= LIMITS["tar_bytes"], "tar_member_type_size_or_duplicate")
            seen.add(item.name)
            members.append({"name": item.name, "bytes": item.size})
            if item.name in READABLE_MEMBERS:
                stream = archive.extractfile(item)
                require(stream is not None, "original_receipt_unreadable")
                with stream:
                    raw = stream.read(item.size + 1)
                require(len(raw) == item.size, "original_receipt_size")
                raw_files[item.name] = raw
    ordered, compact_status = selected_evidence(raw_files)
    offset, records = 0, []
    for path, raw in ordered:
        records.append({"path": path, "offset": offset, "identity": identity(raw)})
        offset += len(raw)
    header = {"schema": "P196_EXACT_ORIGINAL_RECEIPT_BUNDLE_HEADER_V1",
              "repository": REPO, "original_run": ORIGINAL_RUN, "original_job": ORIGINAL_JOB,
              "original_head": ORIGINAL_HEAD, "original_controller": ORIGINAL_CONTROLLER,
              "artifact_id": ARTIFACT_ID, "outer_archive": OUTER, "package": package_identity,
              "package_member": PACKAGE_MEMBER, "records": records, "payload_bytes": offset,
              "summary_snapshot": "LITERAL_PACKAGE_MEMBER_BEFORE_FINAL_ARTIFACT_UPLOAD",
              "original_member_bytes_rewritten": False}
    header_raw = json_bytes(header)
    require(len(header_raw) <= OUTPUT_TRANSPORT["maximum_header_bytes"], "bundle_header_bound")
    magic = OUTPUT_TRANSPORT["bundle_magic"].encode("ascii")
    bundle = magic + len(header_raw).to_bytes(4, "big") + header_raw + b"".join(raw for _, raw in ordered)
    require(0 < len(bundle) < OUTPUT_TRANSPORT["maximum_decoded_bytes"], "bundle_size_bound")
    bundle_identity = identity(bundle)
    compressor = zlib.compressobj(OUTPUT_TRANSPORT["level"], zlib.DEFLATED,
                                  OUTPUT_TRANSPORT["wbits"], 8, zlib.Z_FIXED)
    payload = compressor.compress(bundle) + compressor.flush(zlib.Z_FINISH)
    require(0 < len(payload) <= OUTPUT_TRANSPORT["maximum_payload_bytes"], "compressed_payload_bound")
    payload_identity = identity(payload)
    verify_decoder = zlib.decompressobj(OUTPUT_TRANSPORT["wbits"])
    decoded = verify_decoder.decompress(payload, OUTPUT_TRANSPORT["maximum_decoded_bytes"])
    require(len(decoded) == len(bundle) and verify_decoder.eof
            and verify_decoder.unused_data == b"" and verify_decoder.unconsumed_tail == b"",
            "compressed_roundtrip_bound_or_trailing_data")
    require(verify_decoder.flush() == b"" and decoded == bundle, "compressed_roundtrip_bytes")
    exact(decoded, bundle_identity, "compressed_roundtrip_identity")
    descriptor = {"schema": "P196_EXACT_ORIGINAL_RECEIPTS_ZLIB_DESCRIPTOR_V1",
                  "original_run": ORIGINAL_RUN, "original_job": ORIGINAL_JOB, "original_head": ORIGINAL_HEAD,
                  "artifact_id": ARTIFACT_ID, "outer_archive": OUTER, "package": package_identity,
                  "package_member": PACKAGE_MEMBER, "bundle": bundle_identity, "header": identity(header_raw),
                  "compressed": payload_identity, "output_transport": OUTPUT_TRANSPORT,
                  "records": records, "original_member_bytes_rewritten": False}
    descriptor_raw = json_bytes(descriptor)
    count = (len(payload) + LIMITS["chunk_bytes"] - 1) // LIMITS["chunk_bytes"]
    require(0 < count <= LIMITS["maximum_chunks"], "chunk_budget")
    receipt = {"schema": "P196_EXACT_ORIGINAL_RECEIPTS_RECOVERY_RECEIPT_V1",
               "status": "EXACT_ORIGINAL_RECEIPT_BYTES_RECOVERED_NO_PROOF_EXECUTION",
               "repository": REPO, "current_run": current_run, "current_attempt": 1, "current_head": current_head,
               "manifest": identity((folder / "MANIFEST.json").read_bytes()), "controller": manifest["controller"],
               "original_run": ORIGINAL_RUN, "original_job": ORIGINAL_JOB, "original_head": ORIGINAL_HEAD,
               "original_controller": ORIGINAL_CONTROLLER, "artifact_id": ARTIFACT_ID,
               "artifact_name": ARTIFACT_NAME, "artifact_metadata": artifact, "outer_archive": outer_identity,
               "package": package_identity, "package_member": PACKAGE_MEMBER, "tar_bytes": len(tar_raw),
               "tar_members": members, "selected_records": records, "compact_original_statuses": compact_status,
               "bundle": bundle_identity, "compressed_payload": payload_identity,
               "descriptor": identity(descriptor_raw), "output_transport": OUTPUT_TRANSPORT,
               "compressed_roundtrip_verified": True, "requests": REQUESTS, "limits": LIMITS,
               "chunk_count": count, "chunk_bytes": LIMITS["chunk_bytes"],
               "original_member_bytes_rewritten": False, "compiler_invocations": 0, "checker_invocations": 0,
               "source_entries": 0, "original_job_log_endpoint_reads": 0, "repository_mutations": 0,
               "provider_rebuilds": 0, "archive_extractions_to_filesystem": 0,
               "non_selected_tar_file_contents_read": 0, "signed_redirect_authorization_forwarded": False,
               "request_retries": 0, "elapsed_seconds": time.monotonic() - START}
    receipt_raw = json_bytes(receipt)
    require(len(descriptor_raw) <= LIMITS["metadata_bytes"] and len(receipt_raw) <= LIMITS["metadata_bytes"],
            "output_metadata_bound")
    frame({"schema": FRAME_SCHEMA, "kind": "begin", "bundle": bundle_identity,
           "compressed_payload": payload_identity, "chunk_count": count, "chunk_bytes": LIMITS["chunk_bytes"],
           "output_transport": OUTPUT_TRANSPORT, "original_run": ORIGINAL_RUN, "artifact_id": ARTIFACT_ID})
    for i in range(count):
        part = payload[i * LIMITS["chunk_bytes"]:(i + 1) * LIMITS["chunk_bytes"]]
        frame({"schema": FRAME_SCHEMA, "kind": "payload_chunk",
               "bundle_git_blob": bundle_identity["git_blob"], "payload_git_blob": payload_identity["git_blob"],
               "index": i + 1, "offset": i * LIMITS["chunk_bytes"], "bytes": len(part),
               "sha256": hashlib.sha256(part).hexdigest(), "data_b64": base64.b64encode(part).decode("ascii")})
    frame({"schema": FRAME_SCHEMA, "kind": "descriptor",
           "identity": identity(descriptor_raw), "data_b64": base64.b64encode(descriptor_raw).decode("ascii")})
    frame({"schema": FRAME_SCHEMA, "kind": "receipt",
           "identity": identity(receipt_raw), "data_b64": base64.b64encode(receipt_raw).decode("ascii")})
    frame({"schema": FRAME_SCHEMA, "kind": "original_statuses", "data": compact_status})
    frame({"schema": FRAME_SCHEMA, "kind": "complete", "bundle": bundle_identity,
           "compressed_payload": payload_identity, "descriptor": identity(descriptor_raw),
           "receipt": identity(receipt_raw), "chunk_count": count})
    signal.alarm(0)

if __name__ == "__main__":
    try:
        recover()
    except BaseException as exc:
        reason = str(exc) if isinstance(exc, Stop) and re.fullmatch(r"[a-z0-9_]+", str(exc)) else "bounded_transport_exception"
        print(FRAME_PREFIX + json.dumps({"schema": FRAME_SCHEMA, "kind": "stop", "reason": reason,
                                        "requests": REQUESTS, "compiler_invocations": 0, "source_entries": 0,
                                        "automatic_retry": False}, sort_keys=True, separators=(",", ":")), flush=True)
        sys.exit(1)

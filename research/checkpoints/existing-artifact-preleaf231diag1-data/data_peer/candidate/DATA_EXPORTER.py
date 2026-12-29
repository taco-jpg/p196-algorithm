#!/usr/bin/env python3
"""Recover the fixed preleaf231diag1 receipt and cost as separate DATA; no native admission or object export."""
import ast, base64, hashlib, io, json, os, pathlib, re, resource, stat, time
import urllib.error, urllib.parse, urllib.request, zipfile
from decimal import Decimal
REPO = "taco-jpg/p196-algorithm"
BRANCH = "p196-custody/f86-v163-recovery"
MAX = 32 * 1024 * 1024
START = time.monotonic()
TOKEN = os.environ.get("P196_DATA_TOKEN", "")
SCOPE = os.environ.get("P196_DATA_SCOPE", "")
API = "https://api.github.com/repos/" + REPO
SPECS = {
  "231diag1preleaf": {
    "run_id": 52551858366,
    "head": "fa51436f305d87c809cf75b11f3c579179bc8529",
    "job_id": 162596002454,
    "artifact_id": 18157587057,
    "artifact_bytes": 818948,
    "artifact_sha256": "95e120148c84e96fd870875371dd101fbd29a1bda911df2f1c644a020f995e3d",
    "workflow_path": ".github/workflows/p196-small-four-declaration-diagnostic231diag1.yml",
    "runner_sha256": "f1f87f646278c20233d7b199bc16947bfdfe9b7200a5b37a7d29535396a78c3d",
    "runner_git_blob_sha1": "25b986752dcb90910600a307a67d3d112f3e7b32",
    "targets": [
      "OneEightLow111SmallFourFiniteExit"
    ],
    "conclusion": "failure",
    "closed_manifest_pin": {
      "bytes": 80695,
      "sha256": "f9fe98f8a876eafa0e8c15020747cead80162a2fd1bc24877ed23fb68b591a05",
      "git_blob_sha1": "a466c54280cdc45914a67b4a02cd96fcc2800535"
    },
    "selected_original_providers": 36
  }
}
HELPER_SHA256 = "8ad6dd0ebf3f35571492f8942f0e88b3ff19e8020734906d6b05fec3f53487ac"

def require(value, label):
    if not value:
        raise ValueError(label)

def digest(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob_sha1": hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()}

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

AUTH = urllib.request.build_opener(NoRedirect())

def get_api(path):
    require(time.monotonic() - START < 180, "DATA_DEADLINE")
    require(path.startswith("/") and "?" not in path and ".." not in path, "FIXED_API_PATH")
    req = urllib.request.Request(API + path, headers={
        "Authorization": "Bearer " + TOKEN, "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "P196-preleaf231diag1-receipt-DATA"})
    with AUTH.open(req, timeout=30) as response:
        raw = response.read(MAX + 1)
    require(len(raw) <= MAX, "API_SIZE")
    return json.loads(raw)

def archive_bytes(spec):
    require(time.monotonic() - START < 180, "DATA_DEADLINE")
    request = urllib.request.Request(API + "/actions/artifacts/" + str(spec["artifact_id"]) + "/zip",
        headers={"Authorization": "Bearer " + TOKEN, "Accept": "application/vnd.github+json",
                 "User-Agent": "P196-preleaf231diag1-receipt-DATA"})
    try:
        with AUTH.open(request, timeout=30) as response:
            data = response.read(spec["artifact_bytes"] + 1)
    except urllib.error.HTTPError as error:
        if error.code not in (301, 302, 303, 307, 308):
            raise
        location = error.headers["Location"]
        parsed = urllib.parse.urlsplit(location)
        require(parsed.scheme == "https" and parsed.hostname and
                parsed.username is None and parsed.password is None, "HTTPS_ARTIFACT_REDIRECT")
        # Send no GitHub authorization to the signed artifact storage endpoint.
        redirected = urllib.request.Request(location, headers={"User-Agent": "P196-preleaf231diag1-receipt-DATA"})
        with urllib.request.urlopen(redirected, timeout=40) as response:
            data = response.read(spec["artifact_bytes"] + 1)
    require(len(data) == spec["artifact_bytes"] and
            hashlib.sha256(data).hexdigest() == spec["artifact_sha256"], "ORIGINAL_ZIP_IDENTITY")
    return data

def emit_preleaf_receipt_data(original, native_source, closure, spec, archive_identity):
    """Separate DATA transport; never invokes or alters native admission."""
    import base64 as b64
    import hashlib as hh
    import json as jj
    import os as oo
    import re as rr
    import select as ss
    import time as tt
    from urllib.parse import parse_qsl, urlsplit, urlunsplit

    PREFIX = b"P196_PRELEAF_RECEIPT_DATA_V1 "
    MAX_BUNDLE, MAX_RECORD, RAW_CHUNK = 16 * 1024 * 1024, 600000, 32768
    deadline = tt.monotonic() + 10.0
    output_fd = old_blocking = bundle_id = None
    secret_pattern = rr.compile(
        rb"(?i)(?:-----BEGIN [A-Z ]*PRIVATE KEY-----|github_pat_[A-Za-z0-9_]{12,}|"
        rb"gh[pousr]_[A-Za-z0-9]{20,}|AKIA[0-9A-Z]{16}|"
        rb"(?:authorization|proxy-authorization)\s*[:=]\s*(?:bearer|basic)\s+\S+|"
        rb"(?:password|passwd|client_secret|access_token|private_key)"
        rb"\s*[:=]\s*[\"']?[A-Za-z0-9_+/=-]{8,})")
    secret_keys = {"authorization", "proxy-authorization", "password", "passwd",
                   "secret", "token", "cookie", "access_token", "client_secret",
                   "private_key", "credentials"}

    def need(ok):
        if not ok:
            raise ValueError("PUBLIC_EXPORT_REJECTED")


    def remaining():
        seconds_left = deadline - tt.monotonic()
        need(seconds_left > 0)
        return seconds_left


    def pin(raw, mode=None):
        value = {"bytes": len(raw), "sha256": hh.sha256(raw).hexdigest(),
                 "git_blob_sha1": hh.sha1(
                     b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}
        if mode is not None:
            value["permissions"] = mode
        return value


    def unique(pairs):
        result = {}
        for key, value in pairs:
            need(key not in result)
            result[key] = value
        return result


    def line(value):
        raw = PREFIX + jj.dumps(value, ensure_ascii=True, sort_keys=True,
                                separators=(",", ":")).encode("ascii") + b"\n"
        need(len(raw) <= MAX_RECORD)
        return raw


    def is_signed(value):
        need(len(value) <= 32768)
        parsed = urlsplit(value)
        if parsed.scheme.lower() not in ("http", "https"):
            return False
        need(parsed.username is None and parsed.password is None)
        keys = [key.casefold() for key, _ in parse_qsl(parsed.query, keep_blank_values=True)]
        keys += [key.casefold() for key, _ in parse_qsl(parsed.fragment, keep_blank_values=True)]
        return any(key in {"sig", "signature", "token", "access_token", "jwt"} or
                   key.startswith(("x-amz-", "x-goog-")) for key in keys)


    def reject_credentials(raw):
        need(secret_pattern.search(raw) is None)
        for match in rr.finditer(rb"https?://[^\s\"'<>\\\x00-\x20]+", raw):
            need(not is_signed(match.group().decode("ascii", errors="strict")))


    def sanitize_receipt(original):
        text = original.decode("utf-8", errors="strict")
        receipt = jj.loads(text, object_pairs_hook=unique)
        replacements, changes = [], []
        for token in rr.finditer(r'"(?:[^"\\]|\\.)*"', text):
            value = jj.loads(token.group())
            if value.startswith(("http://", "https://")) and is_signed(value):
                parsed = urlsplit(value)
                public = urlunsplit((parsed.scheme, parsed.netloc, parsed.path, "", ""))
                changes.append({
                    "original_url_sha256": hh.sha256(value.encode("utf-8")).hexdigest(),
                    "original_url_bytes": len(value.encode("utf-8")),
                    "public_url": public,
                    "public_url_sha256": hh.sha256(public.encode("utf-8")).hexdigest(),
                    "removed_components": [key for key, present in
                                           (("query", parsed.query), ("fragment", parsed.fragment))
                                           if present],
                    "original_json_character_span": [token.start(), token.end()]})
                replacements.append((token.start(), token.end(), jj.dumps(public, ensure_ascii=True)))
        public_text = text
        for start, end, replacement in reversed(replacements):
            public_text = public_text[:start] + replacement + public_text[end:]
        raw = public_text.encode("utf-8")
        stack = [jj.loads(public_text, object_pairs_hook=unique)]
        while stack:
            value = stack.pop()
            if isinstance(value, dict):
                for key, item in value.items():
                    if key.casefold() in secret_keys:
                        need(item in (None, False, "", "[REDACTED]"))
                    stack.append(item)
            elif isinstance(value, list):
                stack.extend(value)
            elif isinstance(value, str):
                reject_credentials(value.encode("utf-8"))
        reject_credentials(raw)
        return receipt, raw, changes


    def write_all(raw):
        view = memoryview(raw)
        while view:
            _, ready, _ = ss.select([], [output_fd], [], remaining())
            need(bool(ready))
            try:
                count = oo.write(output_fd, view)
            except BlockingIOError:
                continue
            need(count > 0)
            view = view[count:]


    try:
        need(0 < len(original) <= 8 * 1024 * 1024)
        receipt, public, redactions = sanitize_receipt(original)
        public_receipt = jj.loads(public.decode("utf-8"), object_pairs_hook=unique)
        need(receipt["schema"] == "p196-small-four-declaration-diagnostic231diag1-result-v1" and
             receipt["status"] == "DIAGNOSTIC_ONLY_FAILED_ZERO_ADMITTED" and
             receipt["target_order"] == spec["targets"] and
             receipt["canonical_pool_admission"] is False and
             receipt["component_verified_prefix"] == [] and
             receipt["accepted_modules"] == [] and
             receipt["generated_objects_preserved"] == [] and
             receipt.get("diagnostic_objects_preserved", []) == [] and
             receipt["diagnostic_compile_completed"] is False and
             receipt["diagnostic_run_completed"] is False and
             receipt["runtime_inputs_unchanged"] is None)
        # A DATA receipt can preserve failed or unknown integrity; it cannot admit an object.
        need(isinstance(receipt["final_input_integrity_errors"], list) and
             isinstance(receipt["stages"], list) and receipt["stages"] == [])
        for key in ("controlled_subprocesses_started", "p196_verification_subprocesses_started",
                    "provider_reconstruction_attempts", "accepted_provider_stage_reruns_started",
                    "accepted_provider_replays_started", "accepted_source_recompilations_started"):
            need(type(receipt[key]) is int and receipt[key] == 0)
        need(receipt["provider_verification_is_repeated"] is False)
        need(receipt["github"]["GITHUB_SHA"] == spec["head"] and
             receipt["github"]["GITHUB_RUN_ID"] == str(spec["run_id"]) and
             receipt["github"]["GITHUB_RUN_ATTEMPT"] == "1")
        modules = receipt["modules"]
        need([row["module"] for row in modules] == spec["targets"] and
             all(row["accepted"] is False and row["marked_object_reuse_allowed"] is False
                 for row in modules))
        failure = receipt["failure"]
        need(failure["error_type"] == "HTTPError" and
             isinstance(failure["error"], str) and failure["error"].startswith("HTTP Error 429:"))
        need(receipt["diagnostic_policy"]["component_admission"] is False and
             receipt["diagnostic_policy"]["marked_object_reuse"] is False and
             receipt["diagnostic_policy"]["maximum_leaf_processes"] == 1)
        downloads = receipt["downloads"]
        need(isinstance(downloads, list) and 1 <= len(downloads) <= 256)
        last = downloads[-1]
        need(last["status"] == "INCOMPLETE" and
             type(last["elapsed_ns"]) is int and last["elapsed_ns"] >= 0)
        matches = []
        for record in closure["objects"]:
            for index, part in enumerate(record["parts"]):
                url = "https://raw.githubusercontent.com/" + REPO + "/" + part["commit"] + "/" + part["path"]
                if last["url"] == url:
                    matches.append({"module": record["module"], "part_ordinal": index + 1,
                                    "original_part_pin": part})
        need(bool(matches))
        restored = receipt["restored_accepted_objects"]
        ordered = [row["module"] for row in closure["objects"]]
        need(isinstance(restored, list) and len(restored) < len(ordered) and
             [row["module"] for row in restored] == ordered[:len(restored)] and
             all(row["provider_compile_or_replay"] is False for row in restored))
        for row, original_provider in zip(restored, closure["objects"]):
            expected = original_provider["expected_object"]
            need(all(row[key] == expected[key] for key in ("bytes", "sha256", "permissions")) and
                 row["git_blob_sha1"] == expected["git_blob_sha1"])
        ns = receipt["current_runner_charge_ns"]
        recorded_seconds = receipt["current_runner_charge_seconds"]
        need(type(ns) is int and ns > 0 and isinstance(recorded_seconds, str) and
             rr.fullmatch(r"[0-9]+\.[0-9]{9}", recorded_seconds) and
             recorded_seconds == format(Decimal(ns) / Decimal(10**9), ".9f"))
        terminal = receipt["terminal_observed_unix_ns"]
        started = receipt["runner_started_unix_ns"]
        need(type(terminal) is int and terminal > 0 and type(started) is int and started > 0)
        prior = receipt["prior_accounting"]
        prior_known = prior["all_column50_known_lower_bound_seconds"]
        recorded_known = receipt["all_column50_known_lower_bound_seconds"]
        need(isinstance(prior_known, str) and rr.fullmatch(r"[0-9]+(?:\.[0-9]+)?", prior_known) and
             isinstance(recorded_known, str) and
             recorded_known == format(Decimal(prior_known) + Decimal(ns) / Decimal(10**9), "f"))
        need(prior["prior_consumed_seconds"] is None and prior["all_column50_seconds"] is None and
             receipt["prior_consumed_seconds"] is None and receipt["all_column50_seconds"] is None and
             prior["old70705_status"] == "INTERRUPTED_UNKNOWN" and
             prior["unknown_historical_remainder"] == "UNQUANTIFIED" and
             receipt["old70705_status"] == "INTERRUPTED_UNKNOWN" and
             receipt["unknown_historical_remainder"] == "UNQUANTIFIED")
        original_pin, public_pin = pin(original), pin(public)
        cost = {
            "schema": "p196-original-preleaf-wrapper-cost-data-v1",
            "status": "RECOVERED_RECEIPT_FIELDS_ONLY_NOT_NEW_NATIVE_OR_ADMISSION",
            "scope": SCOPE, "original_run_id": str(spec["run_id"]),
            "original_job_id_provenance": str(spec["job_id"]), "original_head": spec["head"],
            "original_archive": archive_identity, "original_receipt": original_pin,
            "public_receipt": public_pin,
            "exact_receipt_paths": {
                "current_runner_charge_ns_decimal": str(ns),
                "current_runner_charge_seconds": recorded_seconds,
                "terminal_observed_unix_ns_decimal": str(terminal),
                "runner_started_unix_ns_decimal": str(started),
                "charge_scope": public_receipt["charge_scope"],
                "prior_accounting.all_column50_known_lower_bound_seconds": prior_known,
                "all_column50_known_lower_bound_seconds": recorded_known,
                "prior_consumed_seconds": None, "all_column50_seconds": None,
                "old70705_status": receipt["old70705_status"],
                "unknown_historical_remainder": receipt["unknown_historical_remainder"]},
            "checks": {"nanosecond_to_decimal_seconds_exact": True,
                       "original_prior_plus_current_charge_exact": True},
            "current_global_ledger_updated": False,
            "new_native_charge": None, "original_charge_counted_by_this_exporter": False,
            "component_admission": False, "object_exports": 0,
            "qualification": "Use the original charge once after Root intake. DATA transport has separate elapsed time. The original prior ledger is historical, not the current global ledger."
        }
        metadata = {
            "schema": "p196-preleaf-provider-download-failure-data-v1",
            "original_receipt": original_pin, "public_receipt": public_pin,
            "native_result_status": receipt["status"],
            "runtime_inputs_unchanged": public_receipt["runtime_inputs_unchanged"],
            "final_input_integrity_errors": public_receipt["final_input_integrity_errors"],
            "diagnostic_compile_completed": public_receipt["diagnostic_compile_completed"],
            "diagnostic_run_completed": public_receipt["diagnostic_run_completed"],
            "diagnostic_marker": public_receipt["diagnostic_marker"],
            "failure": public_receipt["failure"],
            "failed_download": public_receipt["downloads"][-1],
            "failed_download_matches_original_carrier_parts": matches,
            "restored_original_provider_metadata_count": len(restored),
            "restored_original_provider_modules": [row["module"] for row in restored],
            "controlled_subprocesses_started": receipt["controlled_subprocesses_started"],
            "process_count_scope": public_receipt["process_count_scope"],
            "stages": public_receipt["stages"],
            "accepted_modules": [], "component_verified_prefix": [],
            "component_admission": False, "object_exports": 0,
            "physical_provider_integrity_reverified": False,
            "qualification": "Complete original receipt remains authoritative. These are validated original metadata fields only; runtime None and all integrity errors are preserved."
        }
        cost_raw = (jj.dumps(cost, ensure_ascii=True, sort_keys=True, indent=2) + "\n").encode("ascii")
        metadata_raw = (jj.dumps(metadata, ensure_ascii=True, sort_keys=True, indent=2) + "\n").encode("ascii")
        reject_credentials(cost_raw)
        reject_credentials(metadata_raw)
        files = [
            {"path": "public/LEAN_VERIFICATION.redacted.json",
             "role": "complete_public_preleaf_receipt", "data": public, "identity": public_pin},
            {"path": "data/ORIGINAL_WRAPPER_COST_EVIDENCE.json",
             "role": "original_wrapper_cost_data", "data": cost_raw, "identity": pin(cost_raw)},
            {"path": "data/FAILED_PROVIDER_DOWNLOAD_METADATA.json",
             "role": "failed_provider_metadata_only", "data": metadata_raw, "identity": pin(metadata_raw)}
        ]
        total_raw = sum(len(item["data"]) for item in files)
        need(total_raw <= 10 * 1024 * 1024)
        inventory = []
        for index, item in enumerate(files):
            count = max(1, (len(item["data"]) + RAW_CHUNK - 1) // RAW_CHUNK)
            inventory.append({"file_index": index, "path": item["path"], "role": item["role"],
                              "chunk_count": count, **item["identity"]})
        manifest = {
            "schema": "p196-preleaf-receipt-data-only-v1",
            "scope": SCOPE, "original_run_id": str(spec["run_id"]), "original_head": spec["head"],
            "original_archive": archive_identity, "original_receipt": original_pin,
            "public_receipt": public_pin, "original_runner": pin(native_source),
            "receipt_redactions": redactions, "files": inventory, "file_count": len(files),
            "total_raw_bytes": total_raw, "total_chunks": sum(row["chunk_count"] for row in inventory),
            "maximum_wire_bundle_bytes": MAX_BUNDLE, "maximum_record_bytes": MAX_RECORD,
            "raw_chunk_bytes": RAW_CHUNK, "runtime_inputs_unchanged": None,
            "component_admission": False, "object_exports": 0, "provider_file_exports": 0,
            "native_helper_modified_or_invoked": False,
            "charge_scope": "Recovery of an existing failed preleaf receipt. Native receipt bytes and charge scope unchanged; DATA transport elapsed separately reported."
        }
        manifest_raw = jj.dumps(manifest, ensure_ascii=True, sort_keys=True,
                                separators=(",", ":")).encode("ascii")
        bundle_id = hh.sha256(manifest_raw).hexdigest()
        lines = [line({"event": "BEGIN", "bundle_id": bundle_id, "manifest": manifest})]
        for index, item in enumerate(files):
            raw = item["data"]
            for chunk_index in range(inventory[index]["chunk_count"]):
                chunk = raw[chunk_index * RAW_CHUNK:(chunk_index + 1) * RAW_CHUNK]
                lines.append(line({
                    "event": "CHUNK", "bundle_id": bundle_id, "file_index": index,
                    "chunk_index": chunk_index, "chunk_count": inventory[index]["chunk_count"],
                    "file_bytes": len(raw), "file_sha256": item["identity"]["sha256"],
                    "file_git_blob_sha1": item["identity"]["git_blob_sha1"],
                    "raw_bytes": len(chunk), "raw_sha256": hh.sha256(chunk).hexdigest(),
                    "base64": b64.b64encode(chunk).decode("ascii")}))
        wire_before_end = sum(map(len, lines))
        stream_hash = hh.sha256()
        for record in lines:
            stream_hash.update(record)
        lines.append(line({
            "event": "END", "bundle_id": bundle_id, "manifest_sha256": bundle_id,
            "files": len(files), "chunks": manifest["total_chunks"],
            "wire_bytes_before_end": wire_before_end,
            "stream_sha256_before_end": stream_hash.hexdigest()}))
        need(sum(map(len, lines)) <= MAX_BUNDLE)
        remaining()
        output_fd = oo.dup(1)
        old_blocking = oo.get_blocking(output_fd)
        oo.set_blocking(output_fd, False)
        for record in lines:
            write_all(record)
    except Exception:
        # A failed or incomplete stream never represents successful receipt recovery.
        try:
            if output_fd is None:
                output_fd = oo.dup(1)
                old_blocking = oo.get_blocking(output_fd)
                oo.set_blocking(output_fd, False)
            write_all(line({"event": "FAILED", "bundle_id": bundle_id,
                            "reason": "PRELEAF_DATA_EXPORT_NOT_COMPLETED"}))
        except Exception:
            pass
        raise
    finally:
        if output_fd is not None:
            try:
                try:
                    if old_blocking is not None:
                        oo.set_blocking(output_fd, old_blocking)
                finally:
                    oo.close(output_fd)
            except OSError:
                pass

def main():
    require(os.environ.get("GITHUB_REPOSITORY") == REPO and
            os.environ.get("GITHUB_REF_NAME") == BRANCH and
            os.environ.get("GITHUB_EVENT_NAME") == "push" and
            os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "CURRENT_OWNED_SINGLE_RUN")
    require(SCOPE in SPECS and TOKEN, "FIXED_SCOPE_AND_READ_TOKEN")
    require(ACTIVATION["enabled"] is True and
            ACTIVATION["status"] == "ROOT_APPROVED_PRELEAF231DIAG1_RECEIPT_DATA_ONLY" and
            ACTIVATION["scopes"] == ["231diag1preleaf"] and
            ACTIVATION["native_runs"] == 0 and ACTIVATION["git_writes"] == 0 and
            ACTIVATION["object_exports"] == 0 and ACTIVATION["component_admission"] is False,
            "CURRENT_DATA_ACTIVATION")
    task = ACTIVATION["task"]
    require(isinstance(task.get("taskId"), str) and bool(task["taskId"].strip()) and
            isinstance(ACTIVATION.get("approved_task_id"), str) and
            bool(ACTIVATION["approved_task_id"].strip()), "NONEMPTY_CURRENT_DATA_TASK_ID")
    require(task["agentNumber"] == 797 and task["owner"] == "bowen" and
            task["status"] == "active" and task["resultEventId"] is None and
            type(task["fence"]) is int and task["fence"] >= 1 and
            task["taskId"] == ACTIVATION["approved_task_id"] and
            time.time() * 1000 < task["expiresAt"], "CURRENT_DATA_CLAIM")
    require(hashlib.sha256(HELPER_SOURCE).hexdigest() == HELPER_SHA256, "REVIEWED_HELPER_IDENTITY")
    resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (120, 120))
    resource.setrlimit(resource.RLIMIT_FSIZE, (64 * 1024**2, 64 * 1024**2))
    spec = SPECS[SCOPE]
    run = get_api("/actions/runs/" + str(spec["run_id"]))
    require(run["head_sha"] == spec["head"] and run["head_branch"] == BRANCH and
            run["status"] == "completed" and run["conclusion"] == spec["conclusion"] and
            run["run_attempt"] == 1 and run["path"] == spec["workflow_path"], "ORIGINAL_RUN_BINDING")
    metadata = get_api("/actions/artifacts/" + str(spec["artifact_id"]))
    require(metadata["workflow_run"]["id"] == spec["run_id"] and
            metadata["workflow_run"]["head_sha"] == spec["head"] and
            metadata["size_in_bytes"] == spec["artifact_bytes"] and
            metadata["digest"] == "sha256:" + spec["artifact_sha256"] and
            metadata["expired"] is False, "ORIGINAL_ARTIFACT_BINDING")
    archive = archive_bytes(spec)
    root = pathlib.Path(os.environ["RUNNER_TEMP"]) / ("p196-preleaf231diag1-data-" + SCOPE)
    root.mkdir(mode=0o700, exist_ok=False)
    evidence = root / "evidence"
    evidence.mkdir(mode=0o700)
    members, total = {}, 0
    with zipfile.ZipFile(io.BytesIO(archive)) as z:
        require(len(z.infolist()) <= 256, "ZIP_MEMBER_LIMIT")
        for item in z.infolist():
            path = pathlib.PurePosixPath(item.filename.rstrip("/") if item.is_dir() else item.filename)
            require(re.fullmatch(r"[A-Za-z0-9_./-]+", str(path)) and path.parts and
                    not path.is_absolute() and ".." not in path.parts and
                    str(path) == (item.filename.rstrip("/") if item.is_dir() else item.filename),
                    "ZIP_PATH")
            mode = item.external_attr >> 16
            if item.is_dir():
                require(item.file_size == 0 and stat.S_IFMT(mode) in (0, stat.S_IFDIR), "ZIP_DIRECTORY")
                continue
            require(stat.S_IFMT(mode) in (0, stat.S_IFREG) and str(path) not in members, "ZIP_REGULAR_UNIQUE")
            require(item.file_size <= MAX and total + item.file_size <= MAX, "ZIP_RAW_LIMIT")
            data = z.read(item)
            require(len(data) == item.file_size, "ZIP_MEMBER_SIZE")
            total += len(data)
            members[str(path)] = data
            target = evidence.joinpath(*path.parts)
            target.parent.mkdir(parents=True, exist_ok=True)
            with target.open("xb") as output:
                output.write(data)
            target.chmod(stat.S_IMODE(mode) or 0o644)
    original = members["LEAN_VERIFICATION.json"]
    report = json.loads(original)
    require(report["github"]["GITHUB_SHA"] == spec["head"] and
            report["github"]["GITHUB_RUN_ID"] == str(spec["run_id"]) and
            report["github"]["GITHUB_RUN_ATTEMPT"] == "1" and
            report["target_order"] == spec["targets"] and report["canonical_pool_admission"] is False,
            "ORIGINAL_RECEIPT_BINDING")
    require(report["accepted_modules"] == [] and report["component_verified_prefix"] == [],
            "FAILED_SCOPE_HAS_NO_ACCEPTED_COMPONENT")
    native_source = members["control/HOSTED_RUNNER.py"]
    require(hashlib.sha256(native_source).hexdigest() == spec["runner_sha256"], "ORIGINAL_RUNNER_BINDING")
    # Parse the authenticated original data literal; never execute the original runner.
    tree = ast.parse(native_source.decode("utf-8"))
    nodes = [n.value for n in tree.body if isinstance(n, ast.Assign) and
             len(n.targets) == 1 and isinstance(n.targets[0], ast.Name) and n.targets[0].id == "TARGETS"]
    require(len(nodes) == 1, "SINGLE_TARGET_LITERAL")
    targets = ast.literal_eval(nodes[0])
    require([row["module"] for row in targets] == spec["targets"], "ORIGINAL_TARGETS")
    closure_raw = members["control/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]
    closure_identity = digest(closure_raw)
    require(closure_identity == spec["closed_manifest_pin"], "ORIGINAL_CLOSED_MANIFEST_IDENTITY")
    require(report["closed_manifest_pin"] == [closure_identity["bytes"], closure_identity["sha256"]],
            "ORIGINAL_RECEIPT_CLOSURE_PIN")
    closure = json.loads(closure_raw)
    provider_modules = [row["module"] for row in closure["objects"]]
    require(closure["complete"] is True and closure["unresolved"] == [] and
            len(provider_modules) == spec["selected_original_providers"] and
            len(set(provider_modules)) == len(provider_modules) and
            not (set(spec["targets"]) & set(provider_modules)), "ORIGINAL_PROVIDER_METADATA_SCOPE")
    require(digest(native_source)["git_blob_sha1"] == spec["runner_git_blob_sha1"],
            "ORIGINAL_RUNNER_GIT_IDENTITY")
    # The reviewed native fbce helper is pinned above but deliberately not invoked.
    # Its native integrity/admission rules remain unchanged.
    print("P196_PRELEAF231_DATA_BOUND " + json.dumps({
        "scope": SCOPE, "native_run_id": spec["run_id"], "native_head": spec["head"],
        "artifact_id": spec["artifact_id"], "original_archive": digest(archive),
        "original_receipt": digest(original), "original_runner": digest(native_source),
        "native_calls": 0, "provider_calls": 0, "git_writes": 0,
        "object_exports": 0, "component_admission": False}, sort_keys=True), flush=True)
    emit_preleaf_receipt_data(original, native_source, closure, spec, digest(archive))
    print("P196_PRELEAF231_DATA_DONE " + json.dumps({
        "scope": SCOPE, "transport_elapsed_seconds": format(time.monotonic() - START, ".9f"),
        "native_calls": 0, "provider_calls": 0, "git_writes": 0,
        "component_admission": False}, sort_keys=True), flush=True)

if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        safe = {"scope": SCOPE if SCOPE in SPECS else None,
                "status": "DATA_EXPORT_FAILED_NO_NATIVE", "error_type": type(error).__name__}
        if isinstance(error, urllib.error.HTTPError):
            safe["http_status"] = error.code
            safe["rate_limit_remaining"] = error.headers.get("X-RateLimit-Remaining")
            safe["rate_limit_reset"] = error.headers.get("X-RateLimit-Reset")
        print("P196_PRELEAF231_DATA_FAILED " + json.dumps(safe, sort_keys=True), flush=True)
        raise SystemExit(1)

#!/usr/bin/env python3
"""Create reusable server Git blobs for exactly seventeen successful outputs.

The existing chunked failure-custody route remains independent. This helper never
creates a ref or changes a checkout. Its caller owns the bounded DATA tree/ref.
"""
from pathlib import Path
import base64
import hashlib
import json
import os
import resource
import re
import stat
import time
import urllib.error
import urllib.request

MAX_BODY = 96_000_000
MAX_RESPONSE = 144 * 1024 ** 2
MAX_TOTAL_OUTPUTS = 384 * 1024 ** 2
ADDRESS_SPACE_LIMIT = 1536 * 1024 ** 2
MAX_SECONDS = 600
HTTP_SECONDS = 60
OUTPUTS = (
    "docs/history/physical_migration.json",
    "docs/audit/checkpoint_audit.json", "docs/audit/frozen_source_map.tsv",
    "docs/catalog/files.csv", "docs/catalog/sources.json", "docs/catalog/projects.json",
    "docs/catalog/archives.csv.gz", "docs/catalog/duplicates.json", "docs/catalog/summary.json",
    "docs/catalog/audits.json", "docs/catalog/endpoints.csv", "docs/RESEARCH_INDEX.md",
    "docs/DRAFT_INDEX.md", "docs/FORMALIZATION_BACKLOG.md", "docs/FILE_INDEX.md",
    "docs/ARCHIVE_CONTENTS.md", "docs/COMPUTATION_INDEX.md",
)


def eligible(T, request, outcome, terminal):
    return (
        request.get("action") == "account-and-render"
        and outcome.get("schema") == "p196.union-accounting.actual-outer-outcome.v1"
        and type(outcome.get("returncode")) is int and outcome["returncode"] == 0
        and type(outcome.get("actual_child_returncode")) is int
        and outcome["actual_child_returncode"] == 0
        and outcome.get("process_started") is True
        and outcome.get("direct_child_reaped") is True
        and outcome.get("interruption") is None and outcome.get("error") is None
        and terminal.get("schema") == "p196.complete-union-accounting.terminal.v1"
        and terminal.get("status") == "PASSED_ISOLATED_MAP_AND_CATALOG_ACCOUNTING_NOT_PUBLISHED"
        and terminal.get("executed") is True
        and terminal.get("candidate") == request.get("candidate")
        and terminal.get("changed_paths") == list(OUTPUTS)
        and terminal.get("native_runs") == 0 and terminal.get("publication_performed") is False
        and terminal.get("old_R_or_stage_execution_recreated") is False
        and terminal.get("catalog_write_invocations") == 1
        and terminal.get("catalog_read_only_check_invocations") == 1
        and terminal.get("checkpoint_write_invocations") == 1
        and terminal.get("checkpoint_output_count") == 2
        and terminal.get("protected_HEAD_index_refs_config_unchanged") is True
        and terminal.get("git_controls_unchanged_after_explicit_history_setup") is True
        and terminal.get("all_other_source_bytes_and_modes_unchanged") is True
    )


def source_identity(T, path, maximum):
    path = T.real(path)
    before = path.lstat()
    T.need(stat.S_ISREG(before.st_mode) and before.st_uid == os.getuid()
           and before.st_nlink == 1 and before.st_size <= maximum,
           "Successful output is not a bounded owned independent regular file")
    raw = T.read(path, maximum)
    T.need(T.stamp(path.lstat()) == T.stamp(before), "Successful output changed")
    mode = "100755" if before.st_mode & 0o111 else "100644"
    return raw, {**T.pin(raw), "mode": mode}, T.stamp(before)


def api(T, method, suffix, token, payload, deadline):
    T.deadline()
    remaining = deadline - time.monotonic()
    T.need(remaining > 0, "Finite complete-output export deadline reached")
    T.need((method == "POST" and suffix == "/git/blobs")
           or (method == "GET" and re.fullmatch(r"/git/blobs/[0-9a-f]{40}", suffix)),
           "Large response route is restricted to immutable Git blobs")
    body = None if payload is None else T.encoded(payload)
    T.need(body is None or len(body) <= 4 * ((MAX_BODY + 2) // 3) + 4096,
           "Complete-output request-body bound exceeded")
    request = urllib.request.Request("https://api.github.com/repos/" + T.REPOSITORY + suffix,
        data=body, method=method,
        headers={"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
                 "Content-Type": "application/json", "X-GitHub-Api-Version": "2022-11-28"})
    pieces, length = [], 0
    try:
        with urllib.request.build_opener(T.NoRedirect()).open(
                request, timeout=min(HTTP_SECONDS, remaining)) as response:
            while True:
                T.deadline()
                T.need(time.monotonic() < deadline, "Complete-output response deadline")
                block = response.read(1024 * 1024)
                if not block:
                    break
                length += len(block)
                T.need(length <= MAX_RESPONSE, "Complete-output response bound exceeded")
                pieces.append(block)
    except urllib.error.HTTPError as error:
        raise RuntimeError("Successful-output Git blob HTTP status " + str(error.code)) from None
    result = T.parse(b"".join(pieces))
    T.need(time.monotonic() < deadline, "Complete-output API deadline")
    return result


def upload(T, raw, token, expected, deadline, attempts):
    T.need(0 < len(raw) <= MAX_BODY and T.pin(raw) == T.triple(expected),
           "Complete-output upload identity or body bound differs")
    attempt = {"path": expected["path"], "identity": T.triple(expected),
               "created": False, "full_remote_readback": False}
    attempts.append(attempt)
    created = api(T, "POST", "/git/blobs", token,
                  {"encoding": "base64", "content": base64.b64encode(raw).decode("ascii")}, deadline)
    T.need(created.get("sha") == expected["git_blob"], "Complete server Git blob differs")
    attempt["created"] = True
    observed = api(T, "GET", "/git/blobs/" + expected["git_blob"], token, None, deadline)
    T.need(observed.get("sha") == expected["git_blob"]
           and observed.get("encoding") == "base64", "Complete server blob response differs")
    value = observed.get("content")
    T.need(isinstance(value, str) and len(value) <= MAX_RESPONSE,
           "Bounded complete base64 blob content required")
    decoded = base64.b64decode(value.replace("\n", ""), validate=True)
    T.need(decoded == raw and T.pin(decoded) == T.triple(expected),
           "Full server byte readback differs from the actual output")
    attempt["full_remote_readback"] = True
    return {"path": expected["path"], "mode": expected["mode"], "type": "blob",
            "sha": expected["git_blob"], "identity": T.triple(expected),
            "complete_runner_byte_readback": True}


def run(T, request, request_raw, outcome, token):
    """Return a small honest export record; failures never discard existing custody."""
    started = time.monotonic()
    deadline = min(started + MAX_SECONDS, T.START + 1200 - 180)
    attempts, exported, input_pins = [], [], {}
    applied_limit = False
    old_limit = None
    actual_limit = None
    status = "NOT_APPLICABLE_WITHOUT_ACTUAL_SUCCESS"
    failure = None
    terminal = None
    output = T.real(request["output"], directory=True) if Path(request["output"]).exists() else None
    candidate = T.real(request["repository"], directory=True)
    try:
        if output is None or not (output / "terminal-receipt.json").exists():
            return {"schema": "p196.union-accounting.successful-output-export.v1", "status": status,
                    "actual_worker_terminal": None, "actual_outer": outcome,
                    "candidate_adoption_allowed": False, "files": [], "attempts": []}
        terminal_raw = T.read(output / "terminal-receipt.json")
        terminal = T.parse(terminal_raw)
        input_pins["terminal"] = T.pin(terminal_raw)
        T.need(outcome.get("request_sha256") == hashlib.sha256(request_raw).hexdigest(),
               "Actual outer result is not for the exact admitted request")
        if not eligible(T, request, outcome, terminal):
            return {"schema": "p196.union-accounting.successful-output-export.v1", "status": status,
                    "actual_worker_terminal": input_pins["terminal"], "actual_outer": outcome,
                    "candidate_adoption_allowed": False, "files": [], "attempts": []}
        status = "FAILED_SUCCESSFUL_OUTPUT_EXPORT_CUSTODY_REMAINS_VALID"
        old_limit = resource.getrlimit(resource.RLIMIT_AS)
        soft, hard = old_limit
        target = ADDRESS_SPACE_LIMIT
        if soft != resource.RLIM_INFINITY:
            target = min(target, soft)
        if hard != resource.RLIM_INFINITY:
            target = min(target, hard)
        T.need(target > 0, "Actual address-space bound is unavailable")
        resource.setrlimit(resource.RLIMIT_AS, (target, hard))
        actual_limit = target
        applied_limit = True
        census_raw = T.read(output / "source-census.final.json")
        census = T.parse(census_raw)
        input_pins["source_census"] = T.pin(census_raw)
        T.need(census.get("schema") == "p196.union-accounting.source-census.v1"
               and type(census.get("count")) is int
               and census["count"] == len(census["files"])
               and census.get("native_execution") is False,
               "Genuine complete final source census required")
        expected = {}
        total = 0
        for name in OUTPUTS:
            row = census["files"][name]
            T.need(set(row) == {"bytes", "sha256", "git_blob", "mode"}
                   and row["mode"] == "100644" and type(row["bytes"]) is int
                   and 0 < row["bytes"] <= MAX_BODY,
                   "Exact writable-output identity/mode/body bound differs")
            expected[name] = {"path": name, **row}
            total += row["bytes"]
        T.need(total <= MAX_TOTAL_OUTPUTS and len(expected) == 17,
               "Complete seventeen-output aggregate bound differs")
        T.need(T.triple(expected[OUTPUTS[0]]) == T.triple(terminal["map_after"]),
               "Final map is not the successfully validated actual map")
        for name in OUTPUTS:
            T.deadline()
            T.need(time.monotonic() < deadline, "Complete-output export deadline")
            raw, actual, stamp = source_identity(T, candidate / name, MAX_BODY)
            T.need(actual == {k: v for k, v in expected[name].items() if k != "path"},
                   "Candidate output differs from its successful source census")
            result = upload(T, raw, token, expected[name], deadline, attempts)
            T.need(T.stamp((candidate / name).lstat()) == stamp,
                   "Successful candidate output changed during server readback")
            result["filesystem_mode"] = stat.S_IMODE(stamp[2])
            exported.append(result)
            del raw
        T.need(T.read(output / "terminal-receipt.json") == terminal_raw
               and T.read(output / "source-census.final.json") == census_raw,
               "Actual success evidence changed during export")
        for name in OUTPUTS:
            raw, actual, _ = source_identity(T, candidate / name, MAX_BODY)
            T.need(actual == {k: v for k, v in expected[name].items() if k != "path"},
                   "Final complete candidate-output recheck differs")
            del raw
        T.need(len(exported) == 17 and all(item["full_remote_readback"] for item in attempts),
               "All seventeen reusable server objects are required")
        T.need(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * 1024 <= ADDRESS_SPACE_LIMIT,
               "Observed complete-output peak RSS exceeded the reviewed bound")
        status = "COMPLETE_SEVENTEEN_SERVER_OBJECTS_NOT_ADOPTED"
    except BaseException as error:
        failure = {"type": type(error).__name__, "message": str(error)}
    finally:
        if applied_limit:
            resource.setrlimit(resource.RLIMIT_AS, old_limit)
    return {
        "schema": "p196.union-accounting.successful-output-export.v1", "status": status,
        "request": T.pin(request_raw), "candidate": request["candidate"],
        "actual_input_evidence": input_pins,
        "actual_outer_returncode": outcome.get("returncode"),
        "actual_child_returncode": outcome.get("actual_child_returncode"),
        "files": exported, "attempts": attempts, "failure": failure,
        "candidate_adoption_allowed": status == "COMPLETE_SEVENTEEN_SERVER_OBJECTS_NOT_ADOPTED",
        "independent_root_adoption_still_required": True,
        "maximum_one_body_bytes": MAX_BODY, "maximum_response_bytes": MAX_RESPONSE,
        "maximum_total_output_bytes": MAX_TOTAL_OUTPUTS,
        "reserved_remaining_custody_seconds": 180,
        "one_inflight_http_read_seconds": HTTP_SECONDS,
        "address_space_limit_bytes": ADDRESS_SPACE_LIMIT,
        "actual_applied_address_space_limit_bytes": actual_limit,
        "observed_peak_rss_kib": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        "elapsed_seconds": time.monotonic() - started,
        "new_reference_created_by_helper": False, "candidate_writes": 0,
        "native_or_publication_acceptance_inferred": False}

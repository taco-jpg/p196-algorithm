#!/usr/bin/env python3
"""Recover selected exact original A6 artifact members without running Lean."""
from __future__ import annotations
import argparse
import copy
import hashlib
import io
import json
import os
import signal
from pathlib import Path, PurePosixPath
import stat
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile

sys.dont_write_bytecode = True


def sha(data):
    return hashlib.sha256(data).hexdigest()


def pin(data):
    return {"sha256": sha(data), "bytes": len(data),
            "blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def json_bytes(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()


def extract_archive(data, cfg):
    require(len(data) == cfg["archive_bytes"], "Original archive byte count mismatch")
    require(sha(data) == cfg["archive_sha256"], "Original archive digest mismatch")
    require(len(data) <= cfg["limits"]["archive_bytes"], "Archive exceeds fixed limit")
    zf = zipfile.ZipFile(io.BytesIO(data))
    infos = zf.infolist()
    require(len(infos) <= cfg["limits"]["zip_entries"], "Too many archive entries")
    names = [i.filename for i in infos]
    require(len(names) == len(set(names)), "Duplicate ZIP path")
    for info in infos:
        p = PurePosixPath(info.filename)
        require(not p.is_absolute() and ".." not in p.parts and "\\" not in info.filename,
                "Unsafe original archive path")
        require(not (info.flag_bits & 1), "Encrypted member is unsupported")
        require(stat.S_IFMT(info.external_attr >> 16) != stat.S_IFLNK, "Symlink member rejected")
    by_name = {i.filename: i for i in infos}
    read_cache = {}
    selected_size = 0

    def read(name):
        nonlocal selected_size
        if name in read_cache:
            return read_cache[name]
        require(name in by_name, "Missing exact member: " + name)
        info = by_name[name]
        require(not info.is_dir(), "Expected regular member")
        require(info.file_size <= cfg["limits"]["member_bytes"], "Member limit exceeded")
        selected_size += info.file_size
        require(selected_size <= cfg["limits"]["total_selected_bytes"], "Selected byte limit exceeded")
        raw = zf.read(name)
        require(len(raw) == info.file_size, "Member size differs from directory")
        read_cache[name] = raw
        return raw

    metadata_names = ["manifest.json", "verification.json", "kernel-replay-ok.json",
                      "native_replay_ledger_binding.json", "project.registry.json",
                      "lean/lean-toolchain"]
    original = {name: read(name) for name in metadata_names}
    manifest = json.loads(original["manifest.json"])
    report = json.loads(original["verification.json"])
    ledger = json.loads(original["kernel-replay-ok.json"])
    binding = json.loads(original["native_replay_ledger_binding.json"])
    require(manifest["source_commit"] == cfg["original_commit"], "Manifest commit mismatch")
    require(str(manifest["run_id"]) == str(cfg["original_run"]), "Manifest run mismatch")
    require(str(manifest["run_attempt"]) == str(cfg["original_attempt"]), "Manifest attempt mismatch")
    require(manifest["project"] == "Direct196FullAContinuation", "Unexpected original project")
    require(manifest["gate_status"] == "passed", "Original gate was not passed")
    require(report["source_commit"] == cfg["original_commit"] and report["status"] == "passed",
            "Original report identity/status mismatch")
    toolchain = original["lean/lean-toolchain"].decode().strip()
    require(toolchain == cfg["toolchain"] == manifest["toolchain"] == report["toolchain"],
            "Toolchain mismatch")
    require(sha(original["verification.json"]) == manifest["report_sha256"],
            "Manifest report binding mismatch")
    require(binding["status"] == "EXACT_OFFICIAL_LEDGER_COPY", "Missing original ledger qualification")
    require(binding["source_commit"] == cfg["original_commit"], "Ledger source mismatch")
    require(str(binding["run_id"]) == str(cfg["original_run"]), "Ledger run mismatch")
    require(binding["ledger_sha256"] == sha(original["kernel-replay-ok.json"]), "Ledger digest mismatch")
    require(binding["report_sha256"] == sha(original["verification.json"]), "Ledger report mismatch")
    require(binding["entries_created_or_modified"] is False, "Original ledger was modified")
    records = manifest["modules"]
    require(len({r["module"] for r in records}) == len(records), "Duplicate manifest module")
    modules = {r["module"]: r for r in records}
    output = {"original/" + name: raw for name, raw in original.items()}
    outcomes = []
    for request in cfg["requests"]:
        module = request["module"]
        require(module.startswith("P196.") and all(
            part.isidentifier() for part in module.split(".")), "Unsafe requested module")
        result = {"module": module, "required": request.get("required", False)}
        record = modules.get(module)
        if record is None:
            result.update(status="NOT_PRESENT_IN_ORIGINAL_MANIFEST")
            outcomes.append(result)
            require(not result["required"], "Required module absent from original archive")
            continue
        stem = "lean/" + module.replace(".", "/")
        source_name, object_name = stem + ".lean", stem + ".olean"
        files = {f["path"]: f for f in record["files"]}
        result["original_manifest_record"] = record
        if source_name not in files or object_name not in files:
            result.update(status="ORIGINAL_OBJECT_NOT_EXPORTED")
            outcomes.append(result)
            require(not result["required"], "Required object was not originally exported")
            continue
        declared_match = (record.get("source_sha256") == request["source_sha256"]
                          and record.get("olean_sha256") == request["object_sha256"]
                          and files[source_name]["sha256"] == request["source_sha256"]
                          and files[object_name]["sha256"] == request["object_sha256"])
        if not declared_match:
            result.update(status="ORIGINAL_DECLARED_IDENTITY_DIFFERS")
            outcomes.append(result)
            require(not result["required"], "Required original declared identity differs")
            continue
        raw_source, raw_object = read(source_name), read(object_name)
        require(sha(raw_source) == request["source_sha256"], "Recovered source digest mismatch")
        require(sha(raw_object) == request["object_sha256"], "Recovered object digest mismatch")
        for name, raw in [(source_name, raw_source), (object_name, raw_object)]:
            require(len(raw) == files[name]["bytes"], "Original manifest byte count mismatch")
        if "object_bytes" in request:
            require(len(raw_object) == request["object_bytes"], "Expected object byte count mismatch")
        trace_name = stem + ".trace"
        trace = read(trace_name) if trace_name in files else b""
        if trace_name in files:
            require(sha(trace) == files[trace_name]["sha256"]
                    and len(trace) == files[trace_name]["bytes"], "Trace binding mismatch")
        computed_key = sha(toolchain.encode() + raw_object + trace)
        require(record.get("computed_kernel_key") == computed_key, "Original computed key mismatch")
        if "kernel_key" in request:
            require(computed_key == request["kernel_key"] == ledger.get(module),
                    "Expected original ledger key mismatch")
        output["recovered/" + source_name] = raw_source
        output["recovered/" + object_name] = raw_object
        if trace_name in files:
            output["recovered/" + trace_name] = trace
        result.update(status="EXACT_ORIGINAL_MEMBERS_RECOVERED", source=pin(raw_source),
                      object=pin(raw_object), trace=pin(trace) if trace_name in files else None,
                      computed_kernel_key=computed_key, original_ledger_key=ledger.get(module),
                      new_compilation=False, new_replay=False, admitted=False)
        outcomes.append(result)
    receipt = {
        "schema": "p196-original-a6-member-recovery-v1", "archive": pin(data),
        "original_commit": cfg["original_commit"], "original_run": cfg["original_run"],
        "original_attempt": cfg["original_attempt"], "artifact_id": cfg["artifact_id"],
        "member_directory_count": len(infos), "read_member_count": len(read_cache),
        "selected_raw_bytes": selected_size, "outcomes": outcomes,
        "output_files": {name: pin(raw) for name, raw in sorted(output.items())},
        "new_compilation": False, "new_replay": False, "new_admissions": 0,
        "original_workflow_reruns": 0, "scope": cfg["scope"]}
    zf.close()
    return output, receipt


class NoCredentialRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        require(urllib.parse.urlparse(newurl).scheme == "https", "Non-HTTPS artifact redirect")
        redirected = super().redirect_request(req, fp, code, msg, headers, newurl)
        if redirected is not None:
            redirected.remove_header("Authorization")
        return redirected


class TransportBudgetExceeded(RuntimeError):
    pass


def with_transport_deadline(seconds, call):
    require(seconds > 0, "Nonpositive transport deadline")
    previous = signal.getsignal(signal.SIGALRM)

    def expired(_signum, _frame):
        raise TransportBudgetExceeded("Aggregate transport budget exhausted")

    signal.signal(signal.SIGALRM, expired)
    signal.setitimer(signal.ITIMER_REAL, seconds)
    try:
        return call()
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, previous)


def download(cfg):
    token = os.environ.get("GITHUB_TOKEN")
    require(bool(token), "Missing GitHub token")
    opener = urllib.request.build_opener(NoCredentialRedirect())
    deadline = time.monotonic() + cfg["limits"]["network_seconds"]
    diagnostics = []
    api = "https://api.github.com/repos/" + cfg["repository"] + "/actions/artifacts/" + str(cfg["artifact_id"])

    def fetch(url, bound):
        for attempt in range(1, 4):
            remaining = deadline - time.monotonic()
            require(remaining > 0, "Aggregate transport budget exhausted")
            request = urllib.request.Request(url, headers={
                "Authorization": "Bearer " + token,
                "Accept": "application/vnd.github+json",
                "X-GitHub-Api-Version": "2022-11-28",
                "User-Agent": "P196-original-member-recovery"})
            try:
                with opener.open(request, timeout=min(60, remaining)) as response:
                    raw = response.read(bound + 1)
                require(len(raw) <= bound, "Response exceeded fixed bound")
                return raw
            except urllib.error.HTTPError as exc:
                raise RuntimeError("Original artifact HTTP status " + str(exc.code)
                                   + "; no HTTP retry performed") from None
            except (urllib.error.URLError, TimeoutError) as exc:
                diagnostics.append({"attempt": attempt, "exception_type": type(exc).__name__})
                if attempt == 3:
                    raise RuntimeError("Original artifact transport failed after three attempts") from None
        raise AssertionError("Unreachable")

    def transfer():
        metadata_raw = fetch(api, 1000000)
        metadata = json.loads(metadata_raw)
        require(metadata["id"] == cfg["artifact_id"], "Artifact ID mismatch")
        require(metadata["name"] == cfg["artifact_name"], "Artifact name mismatch")
        require(metadata["expired"] is False, "Original artifact expired")
        require(metadata["size_in_bytes"] == cfg["archive_bytes"], "Artifact metadata size mismatch")
        require(metadata["workflow_run"]["id"] == cfg["original_run"], "Artifact original run mismatch")
        require(metadata["workflow_run"]["head_sha"] == cfg["original_commit"], "Artifact source mismatch")
        require(metadata.get("digest") in [None, "sha256:" + cfg["archive_sha256"]],
                "Artifact metadata digest mismatch")
        raw = fetch(api + "/zip", cfg["archive_bytes"])
        return raw, metadata_raw, diagnostics

    return with_transport_deadline(max(0, deadline - time.monotonic()), transfer)


def make_fixture():
    module = "P196.RecoveryFixture"
    commit = "0" * 40
    toolchain = "leanprover/lean4:v4.19.0"
    source, obj, trace = b"synthetic source only\n", b"not-a-Lean-object", b"synthetic trace"
    key = sha(toolchain.encode() + obj + trace)
    stem = "lean/P196/RecoveryFixture"
    members = {stem + ".lean": source, stem + ".olean": obj, stem + ".trace": trace,
               "lean/P196/Unrequested.olean": b"unrequested synthetic bytes"}
    record = {"module": module, "source_sha256": sha(source), "olean_sha256": sha(obj),
              "computed_kernel_key": key,
              "files": [{"path": n, "bytes": len(b), "sha256": sha(b)}
                        for n, b in members.items() if n.startswith(stem)]}
    report = {"status": "passed", "source_commit": commit, "toolchain": toolchain}
    members["verification.json"] = json_bytes(report)
    members["kernel-replay-ok.json"] = json_bytes({module: key})
    members["manifest.json"] = json_bytes({
        "source_commit": commit, "run_id": "1", "run_attempt": "1",
        "project": "Direct196FullAContinuation", "gate_status": "passed",
        "toolchain": toolchain, "report_sha256": sha(members["verification.json"]),
        "modules": [record]})
    members["native_replay_ledger_binding.json"] = json_bytes({
        "status": "EXACT_OFFICIAL_LEDGER_COPY", "source_commit": commit, "run_id": "1",
        "ledger_sha256": sha(members["kernel-replay-ok.json"]),
        "report_sha256": sha(members["verification.json"]), "entries_created_or_modified": False})
    members["project.registry.json"] = json_bytes({"Direct196FullAContinuation": {"modules": [module]}})
    members["lean/lean-toolchain"] = (toolchain + "\n").encode()
    cfg = {"original_commit": commit, "original_run": 1, "original_attempt": 1,
           "artifact_id": 1, "toolchain": toolchain, "scope": "Synthetic recovery self-test only",
           "requests": [{"module": module, "source_sha256": sha(source),
                         "object_sha256": sha(obj), "kernel_key": key, "required": True},
                        {"module": "P196.MissingFixture", "source_sha256": "a"*64,
                         "object_sha256": "b"*64, "required": False}],
           "limits": {"archive_bytes": 1000000, "member_bytes": 100000,
                      "total_selected_bytes": 1000000, "zip_entries": 100}}
    return members, cfg


def fixture_zip(members, cfg):
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED) as archive:
        for name, raw in members.items():
            archive.writestr(name, raw)
    data = buf.getvalue()
    cfg = copy.deepcopy(cfg)
    cfg["archive_bytes"], cfg["archive_sha256"] = len(data), sha(data)
    return data, cfg


def self_test():
    members, cfg = make_fixture()
    data, cfg = fixture_zip(members, cfg)
    output, receipt = extract_archive(data, cfg)
    require(receipt["outcomes"][0]["status"] == "EXACT_ORIGINAL_MEMBERS_RECOVERED", "Good fixture failed")
    require(receipt["outcomes"][1]["status"] == "NOT_PRESENT_IN_ORIGINAL_MANIFEST", "Missing fixture failed")
    require(not any("Unrequested" in name for name in output), "Unrequested object extracted")
    checks = ["exact_selected_recovery", "missing_optional_record", "unrequested_object_not_read"]

    def rejects(name, data_arg, cfg_arg):
        try:
            extract_archive(data_arg, cfg_arg)
        except (ValueError, KeyError, zipfile.BadZipFile):
            checks.append(name)
            return
        raise AssertionError("Expected rejection: " + name)

    bad = copy.deepcopy(cfg)
    bad["archive_sha256"] = "f"*64
    rejects("archive_digest_mismatch", data, bad)
    bad = copy.deepcopy(cfg)
    bad["requests"][0]["object_sha256"] = "f"*64
    rejects("required_object_identity_mismatch", data, bad)
    bad = copy.deepcopy(cfg)
    bad["original_run"] = 2
    rejects("original_run_mismatch", data, bad)
    bad_members = dict(members)
    bad_members["../escape"] = b"bad"
    d, c = fixture_zip(bad_members, cfg)
    rejects("path_traversal", d, c)
    bad_members = dict(members)
    del bad_members["lean/P196/RecoveryFixture.olean"]
    d, c = fixture_zip(bad_members, cfg)
    rejects("missing_required_member", d, c)
    bad_members = dict(members)
    bad_members["lean/P196/RecoveryFixture.olean"] = b"modified object"
    d, c = fixture_zip(bad_members, cfg)
    rejects("actual_member_digest_mismatch", d, c)
    handler_before = signal.getsignal(signal.SIGALRM)
    try:
        with_transport_deadline(0.01, lambda: time.sleep(0.2))
    except TransportBudgetExceeded:
        checks.append("blocking_body_deadline_interrupt")
    else:
        raise AssertionError("Transport alarm did not interrupt blocking work")
    require(signal.getsignal(signal.SIGALRM) == handler_before
            and signal.getitimer(signal.ITIMER_REAL) == (0.0, 0.0), "Transport alarm not cleaned up")
    checks.append("deadline_handler_and_timer_cleanup")
    return {"schema": "p196-original-recovery-self-tests-v2", "status": "passed",
            "checks": checks, "count": len(checks), "scope": "Synthetic bytes; no Lean execution or admission"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--config", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    tests = self_test()
    if args.self_test:
        print(json.dumps(tests, sort_keys=True))
        return
    require(args.config is not None and args.output is not None, "Config and output are required")
    cfg = json.loads(args.config.read_text())
    output = args.output
    require(not output.exists(), "Refusing existing output path")
    output.mkdir(parents=True)
    (output / "self-tests.json").write_bytes(json_bytes(tests))
    try:
        raw, metadata, diagnostics = download(cfg)
        files, receipt = extract_archive(raw, cfg)
        receipt["transport_diagnostics"] = diagnostics
        receipt["recovery_source_commit"] = os.environ.get("GITHUB_SHA")
        receipt["recovery_run"] = os.environ.get("GITHUB_RUN_ID")
        receipt["recovery_attempt"] = os.environ.get("GITHUB_RUN_ATTEMPT")
        files["original/artifact-metadata.json"] = metadata
        for relative, body in files.items():
            target = output / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(body)
        (output / "recovery.json").write_bytes(json_bytes(receipt))
        print(json.dumps({"status": "exact_original_members_recovered",
                          "outcomes": [{"module": r["module"], "status": r["status"]}
                                       for r in receipt["outcomes"]],
                          "new_compilation": False, "new_replay": False}, sort_keys=True))
    except Exception as exc:
        failure = {"status": "failed_data_recovery", "exception_type": type(exc).__name__,
                   "message": str(exc) if isinstance(exc, (ValueError, RuntimeError)) else "See exception type",
                   "new_compilation": False, "new_replay": False, "new_admissions": 0}
        (output / "failure.json").write_bytes(json_bytes(failure))
        raise SystemExit(json.dumps(failure, sort_keys=True)) from None


if __name__ == "__main__":
    main()

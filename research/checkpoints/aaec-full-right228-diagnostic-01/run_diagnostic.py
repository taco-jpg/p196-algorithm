#!/usr/bin/env python3
"""One bounded diagnostic invocation; preserve exact inputs and original outputs.
This supervisor never invokes Lean, alters refs, or accepts solver results as proofs.
"""
import base64
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import resource
import shutil
import signal
import subprocess
import sys
import time
import traceback

ROOT = Path(__file__).resolve().parents[3]
PACKAGE = ROOT / "research/checkpoints/aaec-full-right228-diagnostic-01"
BRANCH = "research/aaec-full-right228-diagnostic-01"
WORKFLOW = ".github/workflows/research-aaec-full-right228-diagnostic.yml"
REPOSITORY = "taco-jpg/p196-algorithm"
WIDTHS = [6, 8, 12, 16, 24, 32, 48, 64]
CHUNK_BYTES = 3072
MAX_CONSOLE_FILE_BYTES = 2 * 1024**2
WHEEL_SHA = "fd14a8733748c4e5a6f8aa458ab592753436c97ee0900a17bcfd6f618bc7d060"


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def identity(path):
    digest = hashlib.sha256()
    size = 0
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(block)
            size += len(block)
    return {"sha256": digest.hexdigest(), "bytes": size}


def save(path, value):
    raw = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()
    with path.open("xb") as handle:
        handle.write(raw)
    return identity(path)


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def commit_parents(commit):
    require(isinstance(commit, str) and re.fullmatch(r"[0-9a-f]{40}", commit), "invalid commit identity")
    raw = subprocess.check_output(["git", "--no-replace-objects", "cat-file", "commit", commit],
                                  cwd=ROOT)
    actual = hashlib.sha1(b"commit " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    require(actual == commit, "immutable commit object hash mismatch")
    header, separator, _ = raw.partition(b"\n\n")
    require(separator == b"\n\n", "missing commit header separator")
    parents = [line[7:].decode("ascii") for line in header.split(b"\n")
               if line.startswith(b"parent ")]
    require(all(re.fullmatch(r"[0-9a-f]{40}", parent) for parent in parents), "invalid raw parent header")
    return parents


def run_process(out, label, command, timeout):
    stage = out / label
    stage.mkdir(exist_ok=False)
    save(stage / "intent.json", {
        "status": "INTENDED_NOT_YET_INVOKED", "command": command,
        "timeout_seconds": timeout, "automatic_retry": False})
    start = time.monotonic()
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    timed_out = False
    code = None
    process = None
    error = None
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1",
               PIP_DISABLE_PIP_VERSION_CHECK="1", PIP_CONFIG_FILE=os.devnull)
    try:
        with (stage / "stdout.log").open("xb") as stdout, (stage / "stderr.log").open("xb") as stderr:
            process = subprocess.Popen(command, cwd=ROOT, stdout=stdout, stderr=stderr,
                                       env=env, start_new_session=True)
            try:
                code = process.wait(timeout=timeout)
            except subprocess.TimeoutExpired:
                timed_out = True
                os.killpg(process.pid, signal.SIGTERM)
                try:
                    code = process.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    os.killpg(process.pid, signal.SIGKILL)
                    code = process.wait(timeout=10)
    except BaseException as exc:
        error = {"type": type(exc).__name__, "message": str(exc)}
        if process is not None and process.poll() is None:
            try:
                os.killpg(process.pid, signal.SIGKILL)
                code = process.wait(timeout=10)
            except BaseException as stop:
                error["termination_error"] = str(stop)
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    receipt = {
        "status": "ACTUAL_PROCESS_EXIT" if error is None and not timed_out else "FAILED_OR_INCOMPLETE",
        "command": command, "returncode": code, "wall_timeout": timed_out,
        "elapsed_seconds": time.monotonic() - start, "timeout_seconds": timeout,
        "pid": process.pid if process else None, "process_group": process.pid if process else None,
        "child_cpu_seconds_delta": (after.ru_utime + after.ru_stime) - (before.ru_utime + before.ru_stime),
        "error": error, "automatic_retry": False, "accepted_Lean_claim": False}
    for stream in ("stdout.log", "stderr.log"):
        receipt[stream] = identity(stage / stream) if (stage / stream).is_file() else None
    save(stage / "receipt.json", receipt)
    print(json.dumps({"record": label + "/receipt.json",
                      "identity": identity(stage / "receipt.json"), "value": receipt}, sort_keys=True), flush=True)
    require(error is None and not timed_out and code == 0,
            label + " did not exit successfully; original process evidence retained")
    return receipt


def check_payload(manifest):
    require(manifest["schema"] == "P196.FullRight228.DiagnosticInput.RawParents.v3",
            "Wrong repository-continuation manifest schema")
    require(manifest["branch"] == BRANCH and manifest["workflow_path"] == WORKFLOW, "Input scope changed")
    require(manifest["widths"] == WIDTHS and manifest["rotation"] == 0, "Query scope changed")
    require(manifest["solver_script"]["sha256"] ==
            "1a89b0c047ece02e032860f2804d7d43a9b4ffc902b8cf7d004e140357c5baf5", "Reviewed script changed")
    require(manifest["frames"]["sha256"] ==
            "5e22011fc694a89fca3e860466dfaee0aab3c0bdc31af5da09a71ccc8f8dc2bb", "Frame input changed")
    require(manifest["rank_filters"] == {"sha256":"3661ca20ed55ba5d8e0f7aff305d18a22689cc5ae28425423159978b3b429179","bytes":189132,"git_blob":"52588c67bf3b5c7cc2b639d188a90000f1bdf407"},
            "Reviewed rank-filter input changed")
    require(manifest["rank_native_acceptance"]["mandatory"] is True,
            "Exact rank native acceptance gate is mandatory")
    for name, pin in manifest["payload"].items():
        require(not name.startswith("/") and ".." not in Path(name).parts, "Unsafe payload path")
        path = ROOT / name
        require(path.is_file() and not path.is_symlink(), "Missing regular payload: " + name)
        require(identity(path) == {"sha256": pin["sha256"], "bytes": pin["bytes"]}, "Payload mismatch: " + name)
    return set(manifest["payload"])


def catalog_state(allowed):
    changed = set(filter(None, subprocess.check_output(
        ["git", "diff", "--name-only", "-z"], cwd=ROOT).decode().split("\0")))
    untracked = set(filter(None, subprocess.check_output(
        ["git", "ls-files", "--others", "--exclude-standard", "-z"], cwd=ROOT).decode().split("\0")))
    require(changed | untracked <= set(allowed), "Noncatalog working-tree change")
    require(not git("diff", "--cached", "--name-only"), "Unexpected staged change")
    return {name: identity(ROOT / name) for name in sorted(allowed) if (ROOT / name).is_file()}


def validate_results(out):
    query = out / "query"
    summary_path = query / "search_summary.json"
    require(summary_path.is_file(), "Missing original search summary")
    summary = json.loads(summary_path.read_bytes())
    require(summary["widths"] == WIDTHS and summary["P196_decided"] is False, "Summary scope mismatch")
    require(summary["schema"] == "p196.full_right228.rank_pruned_bv_search.v2"
            and summary["encoding"] == "QF_BV unsigned6"
            and summary["rank_filter_sha256"] ==
                "3661ca20ed55ba5d8e0f7aff305d18a22689cc5ae28425423159978b3b429179"
            and summary["rank_endpoint"] ==
                "N76UniformCapPrefixGraph.ExistingRankCertificate.right228_rank_zero",
            "Reviewed BV encoding or rank-filter binding differs")
    require(summary["solver_version"] == "5.5.0.0", "Summary solver version mismatch")
    require(summary["frame_sha256"] ==
            "5e22011fc694a89fca3e860466dfaee0aab3c0bdc31af5da09a71ccc8f8dc2bb",
            "Summary frame identity mismatch")
    require(summary["limits"] == {"cpu_seconds": 900, "wall_seconds": 1100,
            "memory_bytes": 8 * 1024**3, "cpu_affinity_count": 1,
            "per_width_timeout_ms": 70000}, "Summary resource limits differ")
    records = summary["queries"]
    require(1 <= len(records) <= len(WIDTHS), "Incomplete or excess query count")
    require([row["width"] for row in records] == WIDTHS[:len(records)], "Width order mismatch")
    for row in records:
        width = row["width"]
        where = query / ("width_" + str(width))
        require(row["rotation"] == 0 and row["row_count"] == 228, "Wrong original clock")
        require(row["accepted_Lean_claim"] is False, "Unexpected acceptance claim")
        require(row["encoding"] == "QF_BV unsigned6 with exact finite carry bounds"
                and row["rank_filter_sha256"] == summary["rank_filter_sha256"]
                and row["rank_filter_endpoint"] == summary["rank_endpoint"],
                "Query row does not bind the reviewed rank encoding")
        require(row["check_result"] in ("sat", "unsat", "unknown"), "Unexpected solver status")
        require(identity(where / "original_query.smt2")["sha256"] == row["query_sha256"],
                "Original query hash mismatch")
        intent = json.loads((where / "invocation_intent.json").read_bytes())
        answer = json.loads((where / "observed_answer.json").read_bytes())
        require(intent["width"] == width and intent["independent_rows"] == 228
                and intent["rotation"] == 0 and intent["timeout_ms"] == 70000
                and intent["query_sha256"] == row["query_sha256"]
                and intent["frame_sha256"] == summary["frame_sha256"]
                and intent["solver_package"] == "5.5.0.0"
                and intent["accepted_Lean_claim"] is False, "Query intent mismatch")
        require(answer["query_sha256"] == row["query_sha256"]
                and answer["check_result"] == row["check_result"]
                and answer["check_seconds"] == row["check_seconds"]
                and answer["accepted_Lean_claim"] is False, "Observed answer mismatch")
    sat = [row for row in records if row["check_result"] == "sat"]
    if sat:
        require(len(sat) == 1 and sat[0] is records[-1], "Search continued after SAT")
        require(summary["status"] == "CANDIDATE_FULL_RIGHT_CAP_FOUND_LEAN_PENDING",
                "Wrong candidate status")
        record = sat[0]
        where = query / ("width_" + str(record["width"]))
        require(identity(where / "raw_model.txt")["sha256"] == record["raw_model_sha256"],
                "Raw model hash mismatch")
        require(identity(where / "unverified_candidate_rows.json")["sha256"] ==
                record["unverified_candidate_sha256"], "Raw candidate hash mismatch")
        candidate = json.loads((query / "candidate_rows.json").read_bytes())
        require(candidate == json.loads((where / "unverified_candidate_rows.json").read_bytes())
                and candidate == record["candidate"], "Candidate identities differ")
        require(len(candidate) == 228 and all(len(row) == record["width"] for row in candidate),
                "Candidate dimensions differ")
        require(all(type(value) is int and 0 <= value <= 18 for row in candidate for value in row),
                "Candidate coefficient outside domain")
        require(identity(query / "candidate_rows.json")["sha256"] == record["candidate_sha256"],
                "Verified candidate file hash mismatch")
        require(identity(query / "Right228SearchWitness.lean")["sha256"] ==
                record["uncompiled_lean_source_sha256"], "Uncompiled Lean file hash mismatch")
        verification = json.loads((where / "concrete_verification.json").read_bytes())
        require(verification == record["concrete_verification"]
                and verification["complete_edges"] == 228
                and verification["closing_edge_227_to_0"] is True
                and verification["independent_rows"] == 228
                and verification["forced_half_period_identification"] is False,
                "Independent concrete-verification receipt mismatch")
        outcome = "DIAGNOSTIC_COMPLETED_WITH_UNCOMPILED_CANDIDATE"
    else:
        require(len(records) == len(WIDTHS)
                and summary["status"] == "NO_CANDIDATE_IN_COMPLETED_BOUNDED_QUERIES_NO_UNIVERSAL_CLAIM",
                "Incomplete bounded search")
        outcome = "DIAGNOSTIC_COMPLETED_NO_CANDIDATE"
    return {
        "status": outcome, "summary": identity(summary_path),
        "completed_widths": [row["width"] for row in records],
        "observed_results": [row["check_result"] for row in records],
        "accepted_Lean_claim": False, "P196_decided": False,
        "qualification": "SAT requires separate Lean compilation and official replay; UNSAT is finite diagnostic only."}


def console_journal(out):
    selected = ["HOST_INTENT.json", "SOURCE_PREFLIGHT.json", "RANK_ACCEPTANCE_GATE.json", "DEPENDENCY.json",
                "HOST_RESULT.json", "query/search_summary.json",
                "query/candidate_rows.json", "query/Right228SearchWitness.lean"]
    for width in WIDTHS:
        prefix = "query/width_" + str(width) + "/"
        selected.extend(prefix + name for name in (
            "invocation_intent.json", "observed_answer.json", "concrete_verification.json"))
    if not (out / "query/candidate_rows.json").is_file():
        selected.extend("query/width_" + str(width) + "/unverified_candidate_rows.json"
                        for width in WIDTHS)
    failed_process_files = {}
    for receipt_path in sorted(out.glob("*/receipt.json")):
        receipt = json.loads(receipt_path.read_bytes())
        if (receipt["error"] is None and receipt["wall_timeout"] is False
                and receipt["returncode"] == 0):
            continue
        failed_process_files[receipt_path.relative_to(out).as_posix()] = identity(receipt_path)
        for stream_name in ("stdout.log", "stderr.log"):
            path = receipt_path.parent / stream_name
            expected = receipt[stream_name]
            if expected is None:
                require(not path.exists(), "Unbound failed-stage stream exists")
                continue
            require(path.is_file() and identity(path) == expected,
                    "Failed-stage stream differs from its original receipt")
            failed_process_files[path.relative_to(out).as_posix()] = expected
    selected = list(failed_process_files) + selected
    journal = out / "CONSOLE_CHUNKS.jsonl"
    with journal.open("x", encoding="utf-8") as handle:
        for relative in selected:
            path = out / relative
            if not path.is_file():
                require(relative not in failed_process_files, "Failed-stage evidence disappeared")
                continue
            bound = identity(path)
            require(relative not in failed_process_files or bound == failed_process_files[relative],
                    "Failed-stage evidence changed before console capture")
            if bound["bytes"] > MAX_CONSOLE_FILE_BYTES and relative not in failed_process_files:
                handle.write(json.dumps({"record": "DIAGNOSTIC_FILE_ARCHIVE_ONLY",
                    "path": relative, **bound, "complete_console_recovery": False}, sort_keys=True) + "\n")
                continue
            count = max(1, (bound["bytes"] + CHUNK_BYTES - 1) // CHUNK_BYTES)
            handle.write(json.dumps({"record": "DIAGNOSTIC_FILE_BEGIN", "path": relative,
                **bound, "chunk_count": count, "encoding": "base64",
                "accepted_Lean_claim": False}, sort_keys=True) + "\n")
            observed = hashlib.sha256()
            with path.open("rb") as stream:
                for index in range(count):
                    block = stream.read(CHUNK_BYTES)
                    require(len(block) == min(CHUNK_BYTES, bound["bytes"] - index * CHUNK_BYTES),
                            "Console source changed length during capture")
                    observed.update(block)
                    handle.write(json.dumps({"record": "DIAGNOSTIC_FILE_CHUNK", "path": relative,
                        "index": index, "chunk_count": count, "offset": index * CHUNK_BYTES,
                        "bytes": len(block), "sha256": hashlib.sha256(block).hexdigest(),
                        "whole_sha256": bound["sha256"],
                        "data": base64.b64encode(block).decode("ascii")}, sort_keys=True) + "\n")
                require(stream.read(1) == b"" and observed.hexdigest() == bound["sha256"],
                        "Console source changed during capture")
            handle.write(json.dumps({"record": "DIAGNOSTIC_FILE_END", "path": relative,
                **bound, "chunk_count": count}, sort_keys=True) + "\n")
    return journal

def finalize(out):
    journal = console_journal(out)
    files = []
    excluded = {"ARTIFACT_INDEX.json", "FINAL_RECEIPT.json"}
    for path in sorted(out.rglob("*")):
        require(not path.is_symlink(), "Unexpected output symlink")
        if path.is_file() and path.relative_to(out).as_posix() not in excluded:
            files.append({"path": path.relative_to(out).as_posix(), **identity(path)})
    index_pin = save(out / "ARTIFACT_INDEX.json", {
        "schema": "P196.FullRight228.DiagnosticArtifactIndex.v1",
        "files": files, "excluded_root_files": sorted(excluded),
        "input_commit": os.environ["GITHUB_SHA"], "run_id": os.environ["GITHUB_RUN_ID"],
        "run_attempt": 1, "accepted_Lean_claim": False})
    receipt = {"status": "ORIGINAL_DIAGNOSTIC_FILES_INDEXED", "index": index_pin,
        "indexed_files": len(files), "console_journal": identity(journal),
        "host_result": identity(out / "HOST_RESULT.json"),
        "raw_artifact_audit_required": True, "accepted_Lean_claim": False}
    save(out / "FINAL_RECEIPT.json", receipt)
    with journal.open("r", encoding="utf-8") as handle:
        for line in handle:
            print(line, end="", flush=True)
    print(json.dumps({"record": "FINAL_RECEIPT.json", "identity": identity(out / "FINAL_RECEIPT.json"),
                      "value": receipt}, sort_keys=True), flush=True)


def verify_rank_acceptance(manifest, out):
    """Validate immutable native evidence without invoking a process."""
    begun = time.monotonic()
    deadline = begun + 30
    max_file = 16 * 1024**2
    max_total = 64 * 1024**2
    total = 0
    root_fd = None
    checks, files, seen = {}, {}, {}
    error, result, original, admission_pin = None, None, None, None
    status = "FAILED_RANK_ACCEPTANCE_VALIDATION"

    def clock():
        require(time.monotonic() <= deadline, "Rank-evidence inspection deadline")

    def check(name, condition):
        clock()
        require(name not in checks, "Duplicate rank-evidence check")
        checks[name] = bool(condition)
        require(checks[name], "Rank-evidence check failed: " + name)

    def object_value(value, name):
        require(type(value) is dict, "Expected object: " + name)
        return value

    def unique_object(pairs):
        value = {}
        for key, item in pairs:
            require(key not in value, "Duplicate JSON key in rank evidence")
            value[key] = item
        return value

    def nonfinite(value):
        raise RuntimeError("Nonfinite JSON value in rank evidence: " + value)

    def parse(raw, name):
        clock()
        value = json.loads(raw, object_pairs_hook=unique_object, parse_constant=nonfinite)
        clock()
        return object_value(value, name)

    def count_is(value, expected):
        return type(value) is int and value == expected

    def pin_shape(value):
        return (type(value) is dict and set(value) == {"git_blob", "sha256", "bytes"}
                and type(value["bytes"]) is int and 0 <= value["bytes"] <= max_file
                and type(value["sha256"]) is str
                and re.fullmatch(r"[0-9a-f]{64}", value["sha256"]) is not None
                and type(value["git_blob"]) is str
                and re.fullmatch(r"[0-9a-f]{40}", value["git_blob"]) is not None)

    def stat_key(info):
        return (info.st_dev, info.st_ino, info.st_mode, info.st_size,
                info.st_mtime_ns, info.st_ctime_ns)

    def open_parent(relative):
        clock()
        require(type(relative) is str and relative
                and Path(relative).as_posix() == relative
                and not relative.startswith("/")
                and all(part not in ("", ".", "..") for part in relative.split("/")),
                "Unsafe rank-evidence path")
        parts = relative.split("/")
        fd = os.dup(root_fd)
        try:
            for part in parts[:-1]:
                clock()
                child = os.open(part, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW,
                                dir_fd=fd)
                os.close(fd)
                fd = child
            return fd, parts[-1]
        except BaseException:
            os.close(fd)
            raise

    def require_true_checks(value, minimum, label):
        object_value(value, label)
        check(label, len(value) >= minimum
              and all(type(name) is str and name for name in value)
              and all(item is True for item in value.values()))

    def read_bound(relative, expected):
        nonlocal total
        clock()
        require(pin_shape(expected), "Invalid exact rank-evidence pin")
        require(relative not in seen, "Duplicate rank-evidence file")
        require(manifest["payload"].get(relative) == expected,
                "Rank evidence is not in the exact immutable input manifest")
        parent_fd, name = open_parent(relative)
        try:
            fd = os.open(name, os.O_RDONLY | os.O_NOFOLLOW, dir_fd=parent_fd)
            try:
                info = os.fstat(fd)
                require(info.st_mode & 0o170000 == 0o100000
                        and info.st_size == expected["bytes"],
                        "Rank evidence is not an exact bounded regular file")
                raw = bytearray()
                while len(raw) < expected["bytes"]:
                    clock()
                    block = os.read(fd, min(65536, expected["bytes"] - len(raw)))
                    require(block, "Short rank-evidence read")
                    raw.extend(block)
                    total += len(block)
                    require(total <= max_total, "Total rank-evidence byte bound")
                require(os.read(fd, 1) == b"", "Rank-evidence file grew")
                require(stat_key(os.fstat(fd)) == stat_key(info)
                        and stat_key(os.stat(name, dir_fd=parent_fd, follow_symlinks=False))
                        == stat_key(info), "Rank evidence changed during read")
            finally:
                os.close(fd)
        finally:
            os.close(parent_fd)
        raw = bytes(raw)
        observed = {
            "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest(),
            "bytes": len(raw)}
        require(observed == expected, "Exact rank-evidence bytes differ")
        files[relative] = observed
        seen[relative] = stat_key(info)
        clock()
        return raw

    try:
        root_fd = os.open(ROOT, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
        root_key = stat_key(os.fstat(root_fd))
        expected_static = json.loads(r'''{
  "schema": "P196.FullRight228.ExactRankAcceptanceRequirement.v1",
  "repository": "taco-jpg/p196-algorithm",
  "target": {
    "module": "P196.UniformCapPrefixGraph.ExistingRankCertificateApplied",
    "endpoint": "N76UniformCapPrefixGraph.ExistingRankCertificate.right228_rank_zero",
    "source_path": "lean/P196/UniformCapPrefixGraph/ExistingRankCertificateApplied.lean",
    "source": {
      "sha256": "b456ece2ee3898e7ba718f6a517318dfd79c6538d98e2ca6c5179063a04da15b",
      "bytes": 2212,
      "git_blob": "8a47b3b97d04a1d492680bb62f5e236789a06471"
    },
    "full_type": "theorem right228_rank_zero\n    (r : Fin 2) (R : Nat → List Nat) (h : Right228 R r.val)\n    (hw : ∀ t : Fin 228,3≤(R t).length) :\n    ∀ t : Fin 228, Six.rank r t ((R t).headD 0) ((R t).tail.headD 0)=0",
    "type_pin": {
      "sha256": "76fcb3abafe2c4ee54bfb5d06f5464a20ef1de995f4c49f0c835f69dec4a28ff",
      "bytes": 207,
      "git_blob": "55165ef16275bf36749824c203d81b4e3c0f3b6d"
    }
  },
  "bound_input_files": {
    "source": {
      "path": "research/checkpoints/aaec-full-right228-diagnostic-01/rank_acceptance/ExistingRankCertificateApplied.lean.raw",
      "pin": {
        "sha256": "b456ece2ee3898e7ba718f6a517318dfd79c6538d98e2ca6c5179063a04da15b",
        "bytes": 2212,
        "git_blob": "8a47b3b97d04a1d492680bb62f5e236789a06471"
      }
    },
    "type": {
      "path": "research/checkpoints/aaec-full-right228-diagnostic-01/rank_acceptance/right228_rank_zero.type.txt",
      "pin": {
        "sha256": "76fcb3abafe2c4ee54bfb5d06f5464a20ef1de995f4c49f0c835f69dec4a28ff",
        "bytes": 207,
        "git_blob": "55165ef16275bf36749824c203d81b4e3c0f3b6d"
      }
    }
  },
  "rank_data": {
    "sha256": "2664169f9bb5a11464a19a77db19e1a1b5cc5c9a486da73a1d912b110be3f65a",
    "bytes": 107693,
    "git_blob": "a09b19ff84f87c1e15aa00d78fe1d3ee465536d8"
  },
  "rank_filters": {
    "sha256": "3661ca20ed55ba5d8e0f7aff305d18a22689cc5ae28425423159978b3b429179",
    "bytes": 189132,
    "git_blob": "52588c67bf3b5c7cc2b639d188a90000f1bdf407"
  },
  "native_contract": {
    "comparison_baseline_commit": "54e70ea332a4cdcb2d5255a009c43102316c7aee",
    "protection_baseline_commit": "32591a78f937b59f75947d88daf87b527ba96045",
    "toolchain": "leanprover/lean4:v4.19.0",
    "compiler_binary_sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
    "official_checker_commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f",
    "verifier_sha256": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
    "parser_sha256": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764",
    "allowed_axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "canonical_mode": "changed",
    "required_phases": [
      "rules",
      "build",
      "kernel_replay",
      "axioms"
    ],
    "all_selected_modules_fresh": true,
    "accepted_unchanged_count": 0,
    "complete_build_capture_required": true,
    "partial_build_capture_required": true,
    "partial_diagnostics_usable_for_acceptance": false,
    "raw_object_and_trace_required": true,
    "raw_report_streams_and_ledger_required": true,
    "source_review_is_native_acceptance": false,
    "raw_complete_and_partial_build_streams_required": true
  },
  "required_receipt_roles": [
    "admission",
    "native_manifest",
    "verification_report",
    "acceptance_binding",
    "native_receipt",
    "complete_build_capture_binding",
    "partial_build_capture_binding",
    "runtime_before",
    "runtime_after",
    "replay_ledger",
    "canonical_stdout",
    "canonical_stderr",
    "rank_object",
    "rank_trace",
    "build_stdout",
    "build_stderr",
    "build_capture_receipt",
    "partial_stdout",
    "partial_stderr",
    "partial_end"
  ],
  "receipt_schema": "P196.ExactEndpointNativeAdmission.v1",
  "descriptor_schema": "P196.FullRight228.NativeAcceptanceFiles.v1",
  "inspection_limits": {
    "deadline_seconds": 30,
    "max_file_bytes": 16777216,
    "max_total_bytes": 67108864,
    "chunk_bytes": 65536
  },
  "future_binding_policy": "Only an explicit independently reviewed successor may fill required_acceptance with the exact original native admission and all complete raw evidence files. A source peer, provider success, partial output, old replay key or fabricated receipt cannot satisfy this requirement.",
  "query_scope_unchanged": {
    "rows": 228,
    "closing_edge": "227->0",
    "rotation": 0,
    "widths": [
      6,
      8,
      12,
      16,
      24,
      32,
      48,
      64
    ]
  },
  "operations": {
    "compiler": 0,
    "official_replay": 0,
    "solver": 0,
    "provider_requests": 0,
    "artifact_GET": 0,
    "ref": 0
  },
  "qualification": "Deterministic preparation only. No hosted query is selected or eligible while required_acceptance is null."
}''')
        section = object_value(manifest["rank_native_acceptance"], "manifest rank gate")
        requirement_path = PACKAGE.relative_to(ROOT).as_posix() + "/rank_acceptance/requirement.json"
        check("rank_gate_location", section.get("requirement_path") == requirement_path
              and section.get("mandatory") is True
              and section.get("required_before") == ["metadata", "dependency_setup", "solver"])
        requirement_raw = read_bound(requirement_path, section["requirement"])
        req = parse(requirement_raw, "rank acceptance requirement")
        static = dict(req)
        descriptor = static.pop("required_acceptance")
        requirement_status = static.pop("status")
        check("exact_rank_requirement_contract", static == expected_static)
        check("exact_selected_rank_filter", manifest["rank_filters"] == req["rank_filters"])
        for role in ("source", "type"):
            row = req["bound_input_files"][role]
            raw = read_bound(row["path"], row["pin"])
            if role == "source":
                source_raw = raw
            else:
                type_raw = raw
        check("exact_rank_type_header", type_raw.decode("utf-8") == req["target"]["full_type"]
              and type_raw + b" := by" in source_raw)
        if descriptor is None:
            status = "BLOCKED_PENDING_GENUINE_NATIVE_ACCEPTANCE"
            check("unfilled_requirement_truthful", requirement_status ==
                  "BLOCKED_PENDING_GENUINE_NATIVE_ACCEPTANCE"
                  and manifest["rank_acceptance_evidence_files"] == {})
            check("genuine_native_acceptance_present", False)
        check("filled_requirement_status", requirement_status ==
              "BOUND_GENUINE_NATIVE_ACCEPTANCE_PENDING_GATE_VALIDATION")
        descriptor = object_value(descriptor, "exact native acceptance descriptor")
        check("native_descriptor_schema", set(descriptor) ==
              {"schema", "input_commit", "original", "files"}
              and descriptor.get("schema") == "P196.FullRight228.NativeAcceptanceFiles.v1")
        commit = descriptor.get("input_commit")
        check("native_exact_input_commit", type(commit) is str
              and re.fullmatch(r"[0-9a-f]{40}", commit) is not None)
        original = object_value(descriptor.get("original"), "native original")
        check("native_original_identity", set(original) ==
              {"run_id", "job_id", "workflow_id", "event", "attempt"}
              and all(type(original[x]) is int and original[x] > 0
                      for x in ("run_id", "job_id", "workflow_id"))
              and original["event"] == "push" and count_is(original["attempt"], 1))
        evidence = object_value(descriptor.get("files"), "native evidence files")
        check("all_complete_native_evidence_roles",
              set(evidence) == set(req["required_receipt_roles"]))
        evidence_prefix = PACKAGE.relative_to(ROOT).as_posix() + "/rank_acceptance/evidence/"
        raw_files, records = {}, {}
        binary_roles = {"canonical_stdout", "canonical_stderr", "rank_object", "rank_trace",
                        "build_stdout", "build_stderr", "partial_stdout", "partial_stderr"}
        for role in req["required_receipt_roles"]:
            row = object_value(evidence[role], "native evidence descriptor")
            check("native_evidence_location:" + role,
                  set(row) == {"path", "pin"} and type(row["path"]) is str
                  and row["path"].startswith(evidence_prefix))
            raw_files[role] = read_bound(row["path"], row["pin"])
            if role not in binary_roles:
                records[role] = parse(raw_files[role], role)
        check("exact_native_evidence_manifest_scope",
              manifest["rank_acceptance_evidence_files"] ==
              {row["path"]: row["pin"] for row in evidence.values()})
        admission = records["admission"]
        admission_pin = evidence["admission"]["pin"]
        target = req["target"]
        contract = req["native_contract"]
        check("genuine_native_admission_schema",
              admission.get("schema") == "P196.ExactEndpointNativeAdmission.v1"
              and admission.get("status") == "ACCEPTED_EXACT_SOURCE_NATIVE_REPLAY")
        check("admission_exact_target", admission.get("target") == target)
        check("admission_exact_original",
              admission.get("input_commit") == commit and admission.get("original") == original)
        check("admission_exact_raw_basis",
              admission.get("basis_files") ==
              {role: row for role, row in evidence.items() if role != "admission"})
        check("admission_is_native_and_raw_verified",
              admission.get("native_acceptance") is True
              and admission.get("raw_evidence_verified") is True
              and admission.get("raw_object_and_trace_verified") is True
              and admission.get("official_replay_verified") is True
              and admission.get("full_endpoint_type_verified") is True
              and admission.get("raw_pending") is False
              and admission.get("partial_results_admitted") is False
              and admission.get("source_peer_is_acceptance") is False)
        native_manifest = records["native_manifest"]
        report = records["verification_report"]
        binding = records["acceptance_binding"]
        native = records["native_receipt"]
        complete = records["complete_build_capture_binding"]
        partial = records["partial_build_capture_binding"]
        runtime_before = records["runtime_before"]
        runtime_after = records["runtime_after"]
        ledger = records["replay_ledger"]
        module, endpoint = target["module"], target["endpoint"]
        modules = native_manifest.get("modules")
        endpoints = native_manifest.get("endpoints")
        check("native_module_scope", type(modules) is list and modules
              and all(type(x) is str and x for x in modules)
              and len(set(modules)) == len(modules) and module in modules)
        check("native_endpoint_scope", type(endpoints) is list and endpoints
              and all(type(x) is str and x for x in endpoints)
              and len(set(endpoints)) == len(endpoints) and endpoint in endpoints)
        n = len(modules)
        endpoint_modules = object_value(native_manifest.get("endpoint_modules"),
                                        "native endpoint module map")
        sources = object_value(native_manifest.get("source_sha256"), "native source map")
        check("native_exact_target_source_and_scope", set(sources) == set(modules)
              and sources.get(module) == target["source"]["sha256"]
              and set(endpoint_modules) == set(endpoints)
              and endpoint_modules.get(endpoint) == module
              and all(value in modules for value in endpoint_modules.values()))
        baseline_files = object_value(native_manifest.get("baseline_files"),
                                      "native baseline files")
        protection_baseline = object_value(native_manifest.get("protection_baseline"),
                                           "native protection baseline")
        check("native_exact_protection_baseline",
              protection_baseline.get("commit") == contract["protection_baseline_commit"])
        check("canonical_native_contract",
              native_manifest.get("baseline_commit") == contract["comparison_baseline_commit"]
              and native_manifest.get("toolchain") == contract["toolchain"]
              and native_manifest.get("compiler_binary_sha256") == contract["compiler_binary_sha256"]
              and native_manifest.get("official_checker_commit") == contract["official_checker_commit"]
              and native_manifest.get("allowed_axioms") == contract["allowed_axioms"]
              and baseline_files.get("tools/verify.py", {}).get("sha256") == contract["verifier_sha256"]
              and baseline_files.get("tools/lean_source.py", {}).get("sha256") == contract["parser_sha256"])
        check("native_original_completed_success",
              native.get("status") == "PASS" and count_is(native.get("native_returncode"), 0)
              and native.get("watchdog_trigger") is None)
        check("canonical_report_success", report.get("status") == "passed"
              and report.get("errors") == []
              and report.get("mode") == "changed"
              and report.get("base") == contract["comparison_baseline_commit"]
              and report.get("source_commit") == commit)
        check("canonical_exact_source_and_toolchain",
              report.get("requested_build_modules") == sorted(modules)
              and report.get("requested_audit_projects") == [native_manifest["project"]]
              and all(report.get("source_modules_sha256", {}).get(m) == sources[m] for m in modules)
              and report.get("toolchain") == contract["toolchain"]
              and report.get("verification_script_sha256") == contract["verifier_sha256"]
              and report.get("verification_support_sha256", {}).get("lean_source.py")
                  == contract["parser_sha256"])
        phases = object_value(report.get("phases"), "canonical phases")
        for phase in contract["required_phases"]:
            check("canonical_phase:" + phase,
                  object_value(phases.get(phase), phase).get("status") == "passed")
        replay = phases["kernel_replay"]
        check("canonical_fresh_build_and_replay",
              count_is(phases["build"].get("selected_module_count"), n)
              and count_is(phases["build"].get("returncode"), 0)
              and count_is(replay.get("module_count"), n)
              and count_is(replay.get("requested_replay_count"), n)
              and count_is(replay.get("incomplete_count"), 0)
              and count_is(replay.get("accepted_unchanged_count"), 0))
        audit = object_value(report.get("endpoint_audits", {}).get(native_manifest["project"]),
                             "canonical endpoint inventory")
        axioms = object_value(audit.get("observed_axioms"), "canonical observed axioms")
        check("canonical_complete_endpoint_inventory",
              audit.get("requested") == endpoints and set(axioms) == set(endpoints)
              and count_is(phases["axioms"].get("endpoint_entries_checked"), len(endpoints)))
        check("canonical_allowed_axioms", report.get("allowed_axioms") == contract["allowed_axioms"]
              and all(type(values) is list and all(type(x) is str for x in values)
                      and set(values) <= set(contract["allowed_axioms"]) for values in axioms.values()))
        check("native_acceptance_binding_success",
              binding.get("status") == "PASS" and binding.get("input_commit") == commit
              and binding.get("baseline_commit") == contract["comparison_baseline_commit"]
              and binding.get("modules") == modules and binding.get("endpoint_axioms") == axioms
              and count_is(binding.get("fresh_replays"), n)
              and count_is(binding.get("accepted_unchanged_replays"), 0))
        require_true_checks(binding.get("checks"), 18, "native_acceptance_checks")
        check("native_binding_exact_raw_receipts",
              binding.get("raw_report_sha256") == evidence["verification_report"]["pin"]["sha256"]
              and binding.get("native_receipt_sha256") == evidence["native_receipt"]["pin"]["sha256"]
              and binding.get("complete_build_capture_binding_sha256")
                  == evidence["complete_build_capture_binding"]["pin"]["sha256"]
              and binding.get("partial_build_capture_binding_sha256")
                  == evidence["partial_build_capture_binding"]["pin"]["sha256"]
              and binding.get("complete_build_capture") == complete
              and binding.get("partial_build_capture") == partial)
        check("completed_build_capture_success",
              complete.get("status") == "PASS" and complete.get("input_commit") == commit
              and complete.get("error") is None and count_is(complete.get("build_returncode"), 0)
              and complete.get("canonical_verifier_bytes_changed") is False
              and complete.get("canonical_result_changed") is False
              and count_is(complete.get("proof_or_build_replays"), 0))
        require_true_checks(complete.get("checks"), 10, "complete_build_capture_checks")
        check("partial_raw_copy_is_complete_but_not_acceptance",
              partial.get("status") == "PASS" and partial.get("input_commit") == commit
              and partial.get("error") is None and partial.get("usable_for_acceptance") is False
              and partial.get("raw_scope") == "COMPLETE_RAW_COPY"
              and partial.get("complete_live_copy") is True
              and partial.get("completed_return_gate_still_required") is True
              and partial.get("native_receipt_sha256") == evidence["native_receipt"]["pin"]["sha256"]
              and count_is(partial.get("native_returncode"), 0)
              and count_is(partial.get("original_build_returncode"), 0)
              and count_is(partial.get("new_process_invocations"), 0)
              and partial.get("canonical_verifier_changed") is False
              and partial.get("native_resource_limits_changed") is False)
        require_true_checks(partial.get("checks"), 10, "partial_raw_copy_checks")
        build_receipt = records["build_capture_receipt"]
        end = records["partial_end"]
        check("original_build_return_receipt",
              build_receipt.get("status") == "COMPLETE" and build_receipt.get("complete") is True
              and build_receipt.get("input_commit") == commit
              and build_receipt.get("verifier_sha256") == contract["verifier_sha256"]
              and count_is(build_receipt.get("subprocess_count"), 1)
              and count_is(build_receipt.get("returncode"), 0)
              and build_receipt.get("native_result_not_modified") is True)
        check("original_live_copy_end",
              end.get("status") == "COMPLETE_RAW_COPY" and end.get("complete_live_copy") is True
              and end.get("communicate_returned") is True and end.get("error") is None
              and end.get("input_commit") == commit and count_is(end.get("returncode"), 0)
              and end.get("config_sha256") == build_receipt.get("config_sha256")
              and end.get("argv") == build_receipt.get("build_argv")
              and end.get("cwd") == build_receipt.get("cwd")
              and end.get("completed_return_capture_still_required") is True
              and end.get("native_result_not_modified") is True
              and end.get("partial_prefix_is_acceptance") is False)
        complete_files = object_value(complete.get("files"), "complete build file map")
        partial_files = object_value(partial.get("files"), "partial build file map")
        small_pin = lambda role: {k: evidence[role]["pin"][k] for k in ("sha256", "bytes")}
        check("capture_receipt_raw_links",
              complete_files.get("complete_build/CAPTURE_RECEIPT.json") == small_pin("build_capture_receipt")
              and partial_files.get("complete_build/CAPTURE_RECEIPT.json") == small_pin("build_capture_receipt")
              and partial_files.get("partial_build/END.json") == small_pin("partial_end"))
        for stream in ("stdout", "stderr"):
            build_pin = small_pin("build_" + stream)
            partial_pin = small_pin("partial_" + stream)
            row = object_value(end.get("streams", {}).get(stream), "raw stream row")
            check("original_native_stream:" + stream,
                  native.get(stream + "_sha256") == evidence["canonical_" + stream]["pin"]["sha256"])
            check("original_complete_build_stream:" + stream,
                  complete_files.get("complete_build/build." + stream + ".log") == build_pin
                  and build_receipt.get(stream) == build_pin
                  and end.get("returned_text_utf8", {}).get(stream) == build_pin)
            check("original_partial_raw_stream:" + stream,
                  partial_files.get("partial_build/" + stream + ".raw") == partial_pin
                  and partial.get("raw_stream_identities", {}).get(stream) == partial_pin
                  and row.get("sha256") == partial_pin["sha256"]
                  and count_is(row.get("bytes"), partial_pin["bytes"])
                  and type(row.get("reads")) is int and row["reads"] >= 1
                  and row.get("eof") is True
                  and row.get("matches_original_communicate_raw_buffer") is True
                  and type(row.get("encoding")) is str and 0 < len(row["encoding"]) <= 128
                  and row.get("errors") == "strict")
        check("official_compiler_and_checker_identity",
              runtime_before.get("compiler_sha256") == contract["compiler_binary_sha256"]
              and runtime_after.get("compiler_sha256") == contract["compiler_binary_sha256"]
              and binding.get("compiler_sha256") == contract["compiler_binary_sha256"]
              and runtime_before.get("checker_commit") == contract["official_checker_commit"]
              and runtime_after.get("checker_commit") == contract["official_checker_commit"]
              and binding.get("checker_commit") == contract["official_checker_commit"])
        tracked = object_value(runtime_before.get("checker_tracked_files"), "official checker files")
        check("official_checker_files_unchanged", bool(tracked)
              and tracked == runtime_after.get("checker_tracked_files")
              and all(type(v) is str and re.fullmatch(r"[0-9a-f]{64}", v) is not None
                      for v in tracked.values()))
        check("official_replay_execution_mode",
              binding.get("checker_mode") in ("official_interpreter", "official_compiled_binary")
              and binding.get("checker_binary_sha256") == runtime_after.get("checker_binary_sha256")
              and (binding["checker_mode"] == "official_interpreter"
                   or type(binding["checker_binary_sha256"]) is str
                   and re.fullmatch(r"[0-9a-f]{64}", binding["checker_binary_sha256"]) is not None))
        bindings = object_value(binding.get("module_bindings"), "native module bindings")
        accepted_keys = object_value(replay.get("accepted_module_keys"), "official replay keys")
        check("complete_exact_module_bindings", set(bindings) == set(modules)
              and set(accepted_keys) == set(modules))
        for name in modules:
            row = object_value(bindings[name], "module binding")
            check("native_module_binding:" + name,
                  row.get("source_sha256") == sources[name]
                  and row.get("exported_replay_key_matches") is True
                  and row.get("replay_key") == accepted_keys[name]
                  and type(row.get("replay_key")) is str
                  and re.fullmatch(r"[0-9a-f]{64}", row["replay_key"]) is not None
                  and row.get("endpoint_axioms") ==
                      {e: axioms[e] for e in endpoints if endpoint_modules[e] == name})
        target_binding = bindings[module]
        key = hashlib.sha256(contract["toolchain"].encode("utf-8"))
        key.update(raw_files["rank_object"])
        key.update(raw_files["rank_trace"])
        replay_key = key.hexdigest()
        check("exact_rank_object_trace_and_replay",
              len(raw_files["rank_object"]) > 0
              and target_binding.get("object_sha256") == evidence["rank_object"]["pin"]["sha256"]
              and target_binding.get("trace_sha256") == evidence["rank_trace"]["pin"]["sha256"]
              and target_binding.get("replay_key") == replay_key
              and accepted_keys[module] == replay_key
              and target_binding.get("endpoint_axioms", {}).get(endpoint) == axioms[endpoint])
        check("exact_original_replay_ledger",
              runtime_after.get("kernel_replay_ledger_sha256") == evidence["replay_ledger"]["pin"]["sha256"]
              and module in ledger and ledger[module] is not None
              and runtime_after.get("selected_ledger_entries", {}).get(module) == ledger[module]
              and all(name in ledger
                      and runtime_after.get("selected_ledger_entries", {}).get(name) == ledger[name]
                      for name in modules))
        for relative, observed_stat in seen.items():
            clock()
            parent_fd, name = open_parent(relative)
            try:
                require(stat_key(os.stat(name, dir_fd=parent_fd, follow_symlinks=False))
                        == observed_stat, "Rank evidence changed before gate completion")
            finally:
                os.close(parent_fd)
        check("rank_evidence_root_stable",
              stat_key(os.fstat(root_fd)) == root_key
              and stat_key(ROOT.lstat()) == root_key and not ROOT.is_symlink())
        status = "PASS_EXACT_RANK_SOURCE_NATIVE_REPLAY"
        result = {"native_input_commit": commit, "original": original,
                  "admission": admission_pin, "target": target,
                  "rank_object": evidence["rank_object"]["pin"],
                  "rank_trace": evidence["rank_trace"]["pin"], "replay_key": replay_key,
                  "endpoint_axioms": axioms[endpoint], "fresh_native_modules": n}
    except BaseException as exc:
        error = {"type": type(exc).__name__, "message": str(exc)[:8192]}
    finally:
        if root_fd is not None:
            os.close(root_fd)
    receipt = {
        "schema": "P196.FullRight228.ExactRankAcceptanceGate.v1",
        "status": status, "checks": checks, "error": error, "result": result,
        "input_commit": os.environ.get("GITHUB_SHA"), "native_original": original,
        "verified_files": files, "inspected_bytes": total,
        "inspection_seconds": time.monotonic() - begun,
        "inspection_limits": {"deadline_seconds": 30, "max_file_bytes": max_file,
                              "max_total_bytes": max_total, "chunk_bytes": 65536},
        "compiler_invocations": 0, "checker_invocations": 0, "solver_invocations": 0,
        "provider_requests": 0, "rank_acceptance_synthesized": False,
        "query_started": False, "accepted_solver_claim": False}
    save(out / "RANK_ACCEPTANCE_GATE.json", receipt)
    require(error is None and status == "PASS_EXACT_RANK_SOURCE_NATIVE_REPLAY",
            "Exact rank native acceptance is absent, incomplete or invalid")
    return receipt


def check_repository_continuation58(manifest, head, manifest_path, supervisor_path):
    spec = json.loads(r'''{
  "schema": "P196.FullRight228.RepositoryContinuation.v1",
  "repository_parent_commit": "f650b229653b634447a151672d0909807ecaf0b0",
  "repository_parent_tree": "555b013e5cd613bd871910b56fdef5245626dc70",
  "repository_parent_sole_parent": "2abd332cc2ea0f5480895d6433c9cce3d549adfc",
  "expected_ref": "f650b229653b634447a151672d0909807ecaf0b0",
  "historical_input_parent_commit": "2abd332cc2ea0f5480895d6433c9cce3d549adfc",
  "historical_input_parent_tree": "056db3321e7806d6aa341b0e5f97e515756d22eb",
  "historical_ancestry_scope": "The unchanged manifest.ancestry binds the four historical originals through the historical input parent.",
  "parent_manifest": {
    "sha256": "cff59aeee2c3c874ed5610698ef29e26b6341e8995e120770bc05a14f209093e",
    "bytes": 206110,
    "git_blob": "63478129579dc7749d6a76f446c81e310214fff1"
  },
  "parent_supervisor": {
    "sha256": "1d066ed570af8e1500b5cb50c0eb0c43c1baa28851d9c1043c7e32b617191701",
    "bytes": 76908,
    "git_blob": "3915d1509a4c6d397f40c5e8aa1a3b0dd518fdf5"
  },
  "parent_workflow": {
    "sha256": "b588dc04c35917658945eb8653f5a8a3a1c8b47fefae631e06d54e1d60eb53fb",
    "bytes": 1355,
    "git_blob": "53ac560ef749668939e28e3aa457c22ac8699a7d"
  },
  "archival_native_manifest": {
    "old_path": "research/checkpoints/aaec-full-right228-diagnostic-01/rank_acceptance/evidence/native_manifest.json",
    "new_path": "research/checkpoints/aaec-full-right228-diagnostic-01/rank_acceptance/evidence/native_manifest.json.raw",
    "pin": {
      "sha256": "4aca8efe404002c4743590fd15313d1de00c8c547e7e0c33eae54c00fb144ae3",
      "bytes": 554713,
      "git_blob": "79be25a427c2f240fcdd2390675dcfbbf3d0d569"
    }
  },
  "archival_admission": {
    "sha256": "95696af67b2580d0fb02ab2af6d6e7a93d01bfca5a02ac53fe9c4ddcd2e9aef4",
    "bytes": 9566,
    "git_blob": "fc8c2ab263a048900e5f0efb64a763c2001fb503"
  },
  "archival_requirement": {
    "sha256": "04f27133bd2809c7a488b5ff8b7bcba151e5330dab092feed4454edf01f5acd4",
    "bytes": 12491,
    "git_blob": "50d43c801b7b1260f1c26fa431c9457acab58741"
  },
  "archival_component": {
    "sha256": "70c55606912506fe2ce5f1d42e88d97b5fca2122ee233e6417cdf35673ba586f",
    "bytes": 5678,
    "git_blob": "d096f87197623e333e60230edbd7cdd71211740c"
  },
  "archival_gate_validation": {
    "sha256": "68d56ca1d61a7c7f1787ca5c6193f1b8b360169b44bb1f11ba37901ce76db422",
    "bytes": 15394,
    "git_blob": "0c171c9c4dfadb26c8442d3e4c1b503c22ac30b8"
  },
  "closed_original57": {
    "candidate": "f650b229653b634447a151672d0909807ecaf0b0",
    "run_id": 52400486494,
    "job_id": 162087362548,
    "workflow_id": 470612629,
    "event": "push",
    "attempt": 1,
    "terminal": {
      "sha256": "e972ce041eebce5ddf8053b1afe8c22bb26255976b18647ee4dc847a807640da",
      "bytes": 12666,
      "git_blob": "350f7bb0812e9d2b2a21171c4fbde681d2fad6c5"
    },
    "index": {
      "sha256": "e8ce1137dd57817f42b6ab3a0775e0b6d16128d085f7eae2cc08dc83549e4666",
      "bytes": 11454,
      "git_blob": "13bc82436800be4980d7967858dd40a2bd599314"
    },
    "five_records": {
      "sha256": "f20d00e40fbbd5363e568ac993b4940707230f25053842373d55aeb312e9d9e9",
      "bytes": 41068,
      "git_blob": "a15ef77eb34b808c22c6d0257146e5016031c253"
    },
    "custody": {
      "sha256": "f1fe90094c4d96eebbd5569e779d2508b7f10b798775e5d315085bc7d4d5c7b9",
      "bytes": 8336,
      "git_blob": "bfede1420af77025656eed620c2787dff02bbad8"
    },
    "complete_raw_output_routes": {
      "sha256": "b94028cc1283cbfde0d6f0cb1f9871bec68e08bbe97a10694c34675f6155d0e7",
      "bytes": 68081,
      "git_blob": "6d260453617d49d5ea299feaf5f8e4c860e64026"
    },
    "outcome": "FAILURE_BEFORE_SOLVER_UNDECIDED",
    "solver_queries": 0,
    "artifact_GET_spent": true
  },
  "rank55_native_manifest_raw_unchanged": true,
  "ref_update_mode": "nonforced_exact_parent_continuation",
  "automatic_retry": false,
  "retained_diagnostic_baseline_commit": "0ae6850990d02357db94db86282372b9fbede8d1",
  "retained_diagnostic_baseline_tree": "b2f177e74a311223e198be860f4b916ae8a360cd",
  "model_and_scientific_evidence_unchanged": true
}''')
    delta = json.loads(r'''{
  "research/checkpoints/aaec-full-right228-diagnostic-01/rank_acceptance/evidence/native_manifest.json": "D",
  "research/checkpoints/aaec-full-right228-diagnostic-01/rank_acceptance/evidence/native_manifest.json.raw": "A",
  "research/checkpoints/aaec-full-right228-diagnostic-01/rank_acceptance/evidence/admission.json": "M",
  "research/checkpoints/aaec-full-right228-diagnostic-01/rank_acceptance/requirement.json": "M",
  "research/checkpoints/aaec-full-right228-diagnostic-01/diagnostic_input.json": "M",
  "research/checkpoints/aaec-full-right228-diagnostic-01/run_diagnostic.py": "M",
  ".github/workflows/research-aaec-full-right228-diagnostic.yml": "M"
}''')
    require(manifest.get("repository_continuation") == spec,
            "Repository continuation descriptor differs")
    parent = spec["repository_parent_commit"]
    historical_parent = spec["historical_input_parent_commit"]
    require(manifest["parent_commit"] == parent
            and manifest["parent_tree"] == spec["repository_parent_tree"]
            and spec["expected_ref"] == parent,
            "Repository parent or expected-ref lease differs")
    require(commit_parents(head) == [parent],
            "Continuation is not a sole child of the exact original57 tip")
    require(commit_parents(parent) == [historical_parent]
            and git("rev-parse", parent + "^{tree}") == spec["repository_parent_tree"],
            "Exact original57 repository parent differs")
    name = manifest_path.relative_to(ROOT).as_posix()
    raw = subprocess.check_output(["git", "cat-file", "blob", parent + ":" + name], cwd=ROOT)
    parent_pin = {
        "sha256": hashlib.sha256(raw).hexdigest(), "bytes": len(raw),
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}
    require(parent_pin == spec["parent_manifest"],
            "Exact original57 input manifest differs")
    previous = json.loads(raw)
    require(previous["schema"] == "P196.FullRight228.DiagnosticInput.v1"
            and previous["parent_commit"] == historical_parent
            and previous["parent_tree"] == spec["historical_input_parent_tree"]
            and previous["baseline_commit"] == spec["retained_diagnostic_baseline_commit"]
            and previous["baseline_tree"] == spec["retained_diagnostic_baseline_tree"]
            and previous["supervisor"] == spec["parent_supervisor"],
            "Historical input or retained diagnostic baseline differs")
    supervisor_raw = supervisor_path.read_bytes()
    supervisor_pin = {
        "sha256": hashlib.sha256(supervisor_raw).hexdigest(), "bytes": len(supervisor_raw),
        "git_blob": hashlib.sha1(b"blob " + str(len(supervisor_raw)).encode()
                                + b"\0" + supervisor_raw).hexdigest()}
    expected = json.loads(raw)
    old = spec["archival_native_manifest"]["old_path"]
    new = spec["archival_native_manifest"]["new_path"]
    native_pin = spec["archival_native_manifest"]["pin"]
    base = PACKAGE.relative_to(ROOT).as_posix()
    admission_path = base + "/rank_acceptance/evidence/admission.json"
    requirement_path = base + "/rank_acceptance/requirement.json"
    supervisor_name = supervisor_path.relative_to(ROOT).as_posix()
    require(expected["payload"].pop(old) == native_pin
            and expected["rank_acceptance_evidence_files"].pop(old) == native_pin
            and expected["expected_parent_delta"].pop(old) == "A",
            "Original native evidence locator or bytes differ")
    expected["payload"][new] = native_pin
    expected["rank_acceptance_evidence_files"][new] = native_pin
    expected["expected_parent_delta"][new] = "A"
    expected["payload"][admission_path] = spec["archival_admission"]
    expected["rank_acceptance_evidence_files"][admission_path] = spec["archival_admission"]
    expected["payload"][requirement_path] = spec["archival_requirement"]
    expected["new_model_input_files"][requirement_path] = spec["archival_requirement"]
    expected["rank_native_acceptance"]["requirement"] = spec["archival_requirement"]
    expected["schema"] = "P196.FullRight228.DiagnosticInput.RepositoryContinuation.v2"
    expected["historical_input_parent_commit"] = historical_parent
    expected["historical_input_parent_tree"] = spec["historical_input_parent_tree"]
    expected["expected_historical_parent_delta"] = expected["expected_parent_delta"]
    expected["parent_commit"] = parent
    expected["parent_tree"] = spec["repository_parent_tree"]
    expected["expected_parent_delta"] = delta
    expected["repository_continuation"] = spec
    expected["future_activation_preconditions"]["expected_branch_head"] = parent
    expected["supervisor"] = supervisor_pin
    expected["payload"][supervisor_name] = supervisor_pin
    require(manifest == expected,
            "Continuation manifest contains an unreviewed field or payload change")
    prior_bindings = dict(previous["payload"])
    prior_bindings[name] = spec["parent_manifest"]
    prior_bindings[WORKFLOW] = spec["parent_workflow"]
    require(len(prior_bindings) == 195 and len(manifest["payload"]) == 193,
            "Repository continuation complete input count differs")
    changed_old_paths = {path for path, status in delta.items() if status in ("M", "D")}
    for path, pin in sorted(prior_bindings.items()):
        require(not path.startswith("/") and ".." not in Path(path).parts,
                "Unsafe original57 repository input path")
        blob = subprocess.check_output(["git", "cat-file", "blob", parent + ":" + path], cwd=ROOT)
        observed = {
            "sha256": hashlib.sha256(blob).hexdigest(), "bytes": len(blob),
            "git_blob": hashlib.sha1(b"blob " + str(len(blob)).encode() + b"\0" + blob).hexdigest()}
        require(observed == pin, "Original57 repository input bytes differ: " + path)
        if path not in changed_old_paths:
            require(manifest["payload"].get(path) == pin
                    and (ROOT / path).read_bytes() == blob,
                    "An unchanged original57 repository input differs: " + path)
    current_names = set(manifest["payload"]) | {name, WORKFLOW}
    require(current_names == (set(prior_bindings) - {old}) | {new}
            and not (ROOT / old).exists(),
            "Repository input path rename is not exact")
    changed = {}
    for line in git("diff", "--name-status", "--no-renames", parent, head).splitlines():
        status, path = line.split("\t")
        require(status in ("A", "M", "D") and path not in changed,
                "Unexpected exact-parent continuation delta")
        changed[path] = status
    require(changed == delta == manifest["expected_parent_delta"],
            "Exact repository-parent delta differs from the complete continuation")
    return {"parent": parent, "parent_tree": spec["repository_parent_tree"],
            "actual_parent_delta": changed, "preserved_parent_input_files": prior_bindings,
            "reviewed_repository_ancestry": [
                {"commit": parent, "tree": spec["repository_parent_tree"],
                 "sole_parent": historical_parent}] + manifest["ancestry"]}


def ensure_required_ancestry_objects(out, manifest):
    required = json.loads(r'''[
  {
    "commit": "8c3a06203e5cf451cfe298a58ce9d857162d638b",
    "tree": "fd1a11d5bca6315cc33722625536f16adb40023d",
    "sole_parent": "f650b229653b634447a151672d0909807ecaf0b0"
  },
  {
    "commit": "f650b229653b634447a151672d0909807ecaf0b0",
    "tree": "555b013e5cd613bd871910b56fdef5245626dc70",
    "sole_parent": "2abd332cc2ea0f5480895d6433c9cce3d549adfc"
  },
  {
    "commit": "2abd332cc2ea0f5480895d6433c9cce3d549adfc",
    "tree": "056db3321e7806d6aa341b0e5f97e515756d22eb",
    "sole_parent": "cfc35253b64e3978dc55c76f2201425e57928719"
  },
  {
    "commit": "cfc35253b64e3978dc55c76f2201425e57928719",
    "tree": "f5894d68af05885cb2259b3fd9b605c7cdc3cb7d",
    "sole_parent": "08e4815adf15954541dbc01d8cbba5417b6c515c"
  },
  {
    "commit": "08e4815adf15954541dbc01d8cbba5417b6c515c",
    "tree": "ebd81d6a76e9cb2988437f8048a318206f92f8a3",
    "sole_parent": "f1c69d73ca14ed1e3b71a13303725cb13de00ffa"
  },
  {
    "commit": "f1c69d73ca14ed1e3b71a13303725cb13de00ffa",
    "tree": "455360d5dc164b1bda61cc398331697ff6e98d49",
    "sole_parent": "0ae6850990d02357db94db86282372b9fbede8d1"
  },
  {
    "commit": "0ae6850990d02357db94db86282372b9fbede8d1",
    "tree": "b2f177e74a311223e198be860f4b916ae8a360cd",
    "sole_parent": null
  }
]''')
    require(manifest["parent_commit"] == required[0]["commit"]
            and manifest["parent_tree"] == required[0]["tree"]
            and manifest["ancestry"] == required[2:-1]
            and manifest["baseline_commit"] == required[-1]["commit"]
            and manifest["baseline_tree"] == required[-1]["tree"]
            and manifest["repository_continuation"]["required_commit_objects"] == required,
            "Required immutable ancestry object contract changed")
    env = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_TERMINAL_PROMPT="0")
    missing = []
    for row in required:
        commit = row["commit"]
        require(re.fullmatch(r"[0-9a-f]{40}", commit) is not None,
                "Unsafe required commit identity")
        probe = subprocess.run(
            ["git", "--no-replace-objects", "cat-file", "-e", commit + "^{commit}"],
            cwd=ROOT, env=env, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
            timeout=30, check=False)
        if probe.returncode != 0:
            missing.append(commit)
    command = (["git", "--no-replace-objects", "-c", "protocol.version=2",
                "fetch", "--no-tags", "--no-recurse-submodules", "--depth=1",
                "origin"] + missing) if missing else []
    plan = {
        "schema": "P196.FullRight228.RequiredAncestryObjectPlan.v1",
        "status": "INTENDED_NOT_YET_INVOKED" if missing else "ALL_REQUIRED_OBJECTS_PRESENT",
        "required": required, "missing_before": missing, "command": command,
        "maximum_fetch_processes": 1, "timeout_seconds": 120,
        "automatic_retry": False, "repository_ref_changes": False,
        "canonical_history_fetch_unchanged": True, "accepted_Lean_claim": False}
    save(out / "REQUIRED_ANCESTRY_PLAN.json", plan)
    print(json.dumps({"record": "REQUIRED_ANCESTRY_PLAN.json",
                      "identity": identity(out / "REQUIRED_ANCESTRY_PLAN.json"),
                      "value": plan}, sort_keys=True), flush=True)
    fetch_receipt = (run_process(out, "required_ancestry_fetch", command, 120)
                     if missing else None)
    observed = []
    for row in required:
        commit = row["commit"]
        require(git("--no-replace-objects", "cat-file", "-t", commit) == "commit",
                "Required ancestry object is not a commit")
        parents = commit_parents(commit)
        require(row["sole_parent"] is None or parents == [row["sole_parent"]],
                "Required immutable ancestry ordered parents differ")
        require(git("--no-replace-objects", "cat-file", "-t",
                    commit + "^{tree}") == "tree"
                and git("--no-replace-objects", "rev-parse",
                        commit + "^{tree}") == row["tree"],
                "Required immutable ancestry tree differs")
        observed.append({"commit": commit, "tree": row["tree"],
                         "raw_parents": parents,
                         "present_before": commit not in missing})
    result = {
        "schema": "P196.FullRight228.RequiredAncestryObjects.v1",
        "status": "PASS_ALL_EXACT_IMMUTABLE_OBJECTS",
        "objects": observed, "fetched_exact_commits": missing,
        "fetch_processes": 1 if missing else 0,
        "plan": identity(out / "REQUIRED_ANCESTRY_PLAN.json"),
        "fetch_receipt": identity(out / "required_ancestry_fetch/receipt.json")
                         if fetch_receipt is not None else None,
        "automatic_retry": False, "accepted_Lean_claim": False}
    save(out / "REQUIRED_ANCESTRY_OBJECTS.json", result)
    return result


def check_repository_continuation(manifest, head, manifest_path, supervisor_path):
    spec = json.loads(r'''{
  "schema": "P196.FullRight228.RepositoryContinuation.RawParents.v3",
  "repository_parent_commit": "8c3a06203e5cf451cfe298a58ce9d857162d638b",
  "repository_parent_tree": "fd1a11d5bca6315cc33722625536f16adb40023d",
  "repository_parent_sole_parent": "f650b229653b634447a151672d0909807ecaf0b0",
  "expected_ref": "8c3a06203e5cf451cfe298a58ce9d857162d638b",
  "historical_input_parent_commit": "2abd332cc2ea0f5480895d6433c9cce3d549adfc",
  "historical_input_parent_tree": "056db3321e7806d6aa341b0e5f97e515756d22eb",
  "parent_manifest": {
    "sha256": "16c2553dd55ba22c1b0a8baac4308912a5042a5b440bf61490713b7ee9d9e895",
    "bytes": 211353,
    "git_blob": "4464ee6f8976d331248b4326eb1ea9dbaf450234"
  },
  "parent_supervisor": {
    "sha256": "26e3c50e1418bf0f5283ded208259e7381a6bdd207a11e3f33806aed8d561d4f",
    "bytes": 89388,
    "git_blob": "7d2697b85e40e83bd66c33343bdb0000de6a29f0"
  },
  "parent_workflow": {
    "git_blob": "741ce77b9e1a9d3eaa3a2b0adb199db94aae4a78",
    "sha256": "0fcd296ab9906765edd1773b9090edae1b4381c47712a5fd24819c6cd8d3d699",
    "bytes": 1355
  },
  "predecessor_repository_continuation": {
    "schema": "P196.FullRight228.RepositoryContinuation.v1",
    "repository_parent_commit": "f650b229653b634447a151672d0909807ecaf0b0",
    "repository_parent_tree": "555b013e5cd613bd871910b56fdef5245626dc70",
    "repository_parent_sole_parent": "2abd332cc2ea0f5480895d6433c9cce3d549adfc",
    "expected_ref": "f650b229653b634447a151672d0909807ecaf0b0",
    "historical_input_parent_commit": "2abd332cc2ea0f5480895d6433c9cce3d549adfc",
    "historical_input_parent_tree": "056db3321e7806d6aa341b0e5f97e515756d22eb",
    "historical_ancestry_scope": "The unchanged manifest.ancestry binds the four historical originals through the historical input parent.",
    "parent_manifest": {
      "sha256": "cff59aeee2c3c874ed5610698ef29e26b6341e8995e120770bc05a14f209093e",
      "bytes": 206110,
      "git_blob": "63478129579dc7749d6a76f446c81e310214fff1"
    },
    "parent_supervisor": {
      "sha256": "1d066ed570af8e1500b5cb50c0eb0c43c1baa28851d9c1043c7e32b617191701",
      "bytes": 76908,
      "git_blob": "3915d1509a4c6d397f40c5e8aa1a3b0dd518fdf5"
    },
    "parent_workflow": {
      "sha256": "b588dc04c35917658945eb8653f5a8a3a1c8b47fefae631e06d54e1d60eb53fb",
      "bytes": 1355,
      "git_blob": "53ac560ef749668939e28e3aa457c22ac8699a7d"
    },
    "archival_native_manifest": {
      "old_path": "research/checkpoints/aaec-full-right228-diagnostic-01/rank_acceptance/evidence/native_manifest.json",
      "new_path": "research/checkpoints/aaec-full-right228-diagnostic-01/rank_acceptance/evidence/native_manifest.json.raw",
      "pin": {
        "sha256": "4aca8efe404002c4743590fd15313d1de00c8c547e7e0c33eae54c00fb144ae3",
        "bytes": 554713,
        "git_blob": "79be25a427c2f240fcdd2390675dcfbbf3d0d569"
      }
    },
    "archival_admission": {
      "sha256": "95696af67b2580d0fb02ab2af6d6e7a93d01bfca5a02ac53fe9c4ddcd2e9aef4",
      "bytes": 9566,
      "git_blob": "fc8c2ab263a048900e5f0efb64a763c2001fb503"
    },
    "archival_requirement": {
      "sha256": "04f27133bd2809c7a488b5ff8b7bcba151e5330dab092feed4454edf01f5acd4",
      "bytes": 12491,
      "git_blob": "50d43c801b7b1260f1c26fa431c9457acab58741"
    },
    "archival_component": {
      "sha256": "70c55606912506fe2ce5f1d42e88d97b5fca2122ee233e6417cdf35673ba586f",
      "bytes": 5678,
      "git_blob": "d096f87197623e333e60230edbd7cdd71211740c"
    },
    "archival_gate_validation": {
      "sha256": "68d56ca1d61a7c7f1787ca5c6193f1b8b360169b44bb1f11ba37901ce76db422",
      "bytes": 15394,
      "git_blob": "0c171c9c4dfadb26c8442d3e4c1b503c22ac30b8"
    },
    "closed_original57": {
      "candidate": "f650b229653b634447a151672d0909807ecaf0b0",
      "run_id": 52400486494,
      "job_id": 162087362548,
      "workflow_id": 470612629,
      "event": "push",
      "attempt": 1,
      "terminal": {
        "sha256": "e972ce041eebce5ddf8053b1afe8c22bb26255976b18647ee4dc847a807640da",
        "bytes": 12666,
        "git_blob": "350f7bb0812e9d2b2a21171c4fbde681d2fad6c5"
      },
      "index": {
        "sha256": "e8ce1137dd57817f42b6ab3a0775e0b6d16128d085f7eae2cc08dc83549e4666",
        "bytes": 11454,
        "git_blob": "13bc82436800be4980d7967858dd40a2bd599314"
      },
      "five_records": {
        "sha256": "f20d00e40fbbd5363e568ac993b4940707230f25053842373d55aeb312e9d9e9",
        "bytes": 41068,
        "git_blob": "a15ef77eb34b808c22c6d0257146e5016031c253"
      },
      "custody": {
        "sha256": "f1fe90094c4d96eebbd5569e779d2508b7f10b798775e5d315085bc7d4d5c7b9",
        "bytes": 8336,
        "git_blob": "bfede1420af77025656eed620c2787dff02bbad8"
      },
      "complete_raw_output_routes": {
        "sha256": "b94028cc1283cbfde0d6f0cb1f9871bec68e08bbe97a10694c34675f6155d0e7",
        "bytes": 68081,
        "git_blob": "6d260453617d49d5ea299feaf5f8e4c860e64026"
      },
      "outcome": "FAILURE_BEFORE_SOLVER_UNDECIDED",
      "solver_queries": 0,
      "artifact_GET_spent": true
    },
    "rank55_native_manifest_raw_unchanged": true,
    "ref_update_mode": "nonforced_exact_parent_continuation",
    "automatic_retry": false,
    "retained_diagnostic_baseline_commit": "0ae6850990d02357db94db86282372b9fbede8d1",
    "retained_diagnostic_baseline_tree": "b2f177e74a311223e198be860f4b916ae8a360cd",
    "model_and_scientific_evidence_unchanged": true
  },
  "closed_original58": {
    "candidate": "8c3a06203e5cf451cfe298a58ce9d857162d638b",
    "run_id": 52418378437,
    "job_id": 162147716597,
    "workflow_id": 470612629,
    "event": "push",
    "attempt": 1,
    "terminal": {
      "sha256": "d91d3dd39a1f45bff211c72f8fee662a0116c813448c33a556b95d6c2a2d54bd",
      "bytes": 9832,
      "git_blob": "fd0652a0520e94a5a5148da7f6abe8e1c3ab99f0"
    },
    "index": {
      "sha256": "2e87e94688d0f4f1eafe178bf5f9a7919e561a52896cae1a0a0ca0315690e3b4",
      "bytes": 17757,
      "git_blob": "9e8d4af3a27c4ebe8034e863d7f5c203ba60fa27"
    },
    "five_records": {
      "sha256": "e0001868bfd888b32cfa109b16ce2db33bc3446a2a95e6af32424999b8f055e4",
      "bytes": 37901,
      "git_blob": "e1f59dd201a44daba8d644fd93acf8f6d1062d90"
    },
    "custody": {
      "sha256": "b10884f8e88e4a7c7c2eca7a0a51351ad54f6127a82dbb2d17d12f883add8dd9",
      "bytes": 8378,
      "git_blob": "77b3129efc2c5c06315eb7313fbdcd2bf754d3bd"
    },
    "materialization": {
      "sha256": "1c3377a7de7baf2c94455ac322426d523d2a7b26299b2275daa6a47ce7c11e3d",
      "bytes": 11048,
      "git_blob": "3ee4a220929db4563ce8352cef6e6d6e832e0a1e"
    },
    "output_reader_peer": {
      "sha256": "f96dacc744d3d7d5c128861837b41af7fe498c9000e51fc855d4782831a64855",
      "bytes": 1851,
      "git_blob": "5c0da7f3b9b5cee88b9e7778fdc5c63cd84ec67a"
    },
    "outcome": "FAILURE_BEFORE_SOLVER_UNDECIDED",
    "solver_queries": 0,
    "artifact_GET_spent": true
  },
  "required_commit_objects": [
    {
      "commit": "8c3a06203e5cf451cfe298a58ce9d857162d638b",
      "tree": "fd1a11d5bca6315cc33722625536f16adb40023d",
      "sole_parent": "f650b229653b634447a151672d0909807ecaf0b0"
    },
    {
      "commit": "f650b229653b634447a151672d0909807ecaf0b0",
      "tree": "555b013e5cd613bd871910b56fdef5245626dc70",
      "sole_parent": "2abd332cc2ea0f5480895d6433c9cce3d549adfc"
    },
    {
      "commit": "2abd332cc2ea0f5480895d6433c9cce3d549adfc",
      "tree": "056db3321e7806d6aa341b0e5f97e515756d22eb",
      "sole_parent": "cfc35253b64e3978dc55c76f2201425e57928719"
    },
    {
      "commit": "cfc35253b64e3978dc55c76f2201425e57928719",
      "tree": "f5894d68af05885cb2259b3fd9b605c7cdc3cb7d",
      "sole_parent": "08e4815adf15954541dbc01d8cbba5417b6c515c"
    },
    {
      "commit": "08e4815adf15954541dbc01d8cbba5417b6c515c",
      "tree": "ebd81d6a76e9cb2988437f8048a318206f92f8a3",
      "sole_parent": "f1c69d73ca14ed1e3b71a13303725cb13de00ffa"
    },
    {
      "commit": "f1c69d73ca14ed1e3b71a13303725cb13de00ffa",
      "tree": "455360d5dc164b1bda61cc398331697ff6e98d49",
      "sole_parent": "0ae6850990d02357db94db86282372b9fbede8d1"
    },
    {
      "commit": "0ae6850990d02357db94db86282372b9fbede8d1",
      "tree": "b2f177e74a311223e198be860f4b916ae8a360cd",
      "sole_parent": null
    }
  ],
  "required_object_hydration": {
    "source": "exact reviewed immutable original and parent commit SHA list only",
    "missing_only": true,
    "fetch_depth": 1,
    "maximum_fetch_processes": 1,
    "fetch_timeout_seconds": 120,
    "automatic_retry": false,
    "repository_refs_modified": false,
    "canonical_history_fetch_unchanged": true
  },
  "raw_parent_component": {
    "sha256": "7d13c6c141ddfdd580314ffad5b648ce4359d0861190266c70ff9375017abe85",
    "bytes": 1835,
    "git_blob": "36c4e48f70816c279de478fd40a6c605a0fb7f41"
  },
  "raw_parent_semantics": "git --no-replace-objects cat-file commit; rehash complete raw commit; read ordered parent headers only",
  "rank55_native_manifest_raw_unchanged": true,
  "ref_update_mode": "nonforced_exact_parent_continuation",
  "automatic_retry": false,
  "retained_diagnostic_baseline_commit": "0ae6850990d02357db94db86282372b9fbede8d1",
  "retained_diagnostic_baseline_tree": "b2f177e74a311223e198be860f4b916ae8a360cd",
  "model_and_scientific_evidence_unchanged": true
}''')
    delta = json.loads(r'''{
  "research/checkpoints/aaec-full-right228-diagnostic-01/diagnostic_input.json": "M",
  "research/checkpoints/aaec-full-right228-diagnostic-01/run_diagnostic.py": "M",
  ".github/workflows/research-aaec-full-right228-diagnostic.yml": "M"
}''')
    require(manifest.get("repository_continuation") == spec,
            "Raw-parent continuation descriptor differs")
    parent = spec["repository_parent_commit"]
    predecessor = spec["repository_parent_sole_parent"]
    require(manifest["parent_commit"] == parent
            and manifest["parent_tree"] == spec["repository_parent_tree"]
            and spec["expected_ref"] == parent,
            "Exact original58 parent or expected-ref lease differs")
    require(commit_parents(head) == [parent]
            and commit_parents(parent) == [predecessor]
            and git("--no-replace-objects", "rev-parse", parent + "^{tree}")
                == spec["repository_parent_tree"],
            "Continuation is not the exact sole child of original58")
    name = manifest_path.relative_to(ROOT).as_posix()
    supervisor_name = supervisor_path.relative_to(ROOT).as_posix()
    raw = subprocess.check_output(
        ["git", "--no-replace-objects", "cat-file", "blob", parent + ":" + name], cwd=ROOT)
    def blob_pin(body):
        return {"sha256": hashlib.sha256(body).hexdigest(), "bytes": len(body),
                "git_blob": hashlib.sha1(b"blob " + str(len(body)).encode()
                                        + b"\0" + body).hexdigest()}
    require(blob_pin(raw) == spec["parent_manifest"],
            "Exact original58 manifest bytes differ")
    previous = json.loads(raw)
    prior_supervisor = subprocess.check_output(
        ["git", "--no-replace-objects", "cat-file", "blob",
         parent + ":" + supervisor_name], cwd=ROOT)
    require(blob_pin(prior_supervisor) == spec["parent_supervisor"]
            and previous["schema"] == "P196.FullRight228.DiagnosticInput.RepositoryContinuation.v2"
            and previous["parent_commit"] == predecessor
            and previous["repository_continuation"]
                == spec["predecessor_repository_continuation"]
            and previous["baseline_commit"] == spec["retained_diagnostic_baseline_commit"]
            and previous["baseline_tree"] == spec["retained_diagnostic_baseline_tree"]
            and previous["supervisor"] == spec["parent_supervisor"],
            "Frozen original58 source or historical scientific basis differs")
    class RetainedSupervisor:
        def read_bytes(self):
            return prior_supervisor
        def relative_to(self, root):
            require(root is ROOT, "Historical supervisor root differs")
            return supervisor_path.relative_to(ROOT)
    prior_result = check_repository_continuation58(
        previous, parent, manifest_path, RetainedSupervisor())
    supervisor_pin = blob_pin(supervisor_path.read_bytes())
    expected = json.loads(raw)
    expected["schema"] = "P196.FullRight228.DiagnosticInput.RawParents.v3"
    expected["parent_commit"] = parent
    expected["parent_tree"] = spec["repository_parent_tree"]
    expected["expected_parent_delta"] = delta
    expected["repository_continuation"] = spec
    expected["future_activation_preconditions"]["expected_branch_head"] = parent
    expected["supervisor"] = supervisor_pin
    expected["payload"][supervisor_name] = supervisor_pin
    require(manifest == expected,
            "Raw-parent continuation contains an unreviewed manifest field change")
    prior_bindings = dict(previous["payload"])
    prior_bindings[name] = spec["parent_manifest"]
    prior_bindings[WORKFLOW] = spec["parent_workflow"]
    require(len(prior_bindings) == 195 and len(manifest["payload"]) == 193,
            "Complete original58 input count differs")
    for path, pin in sorted(prior_bindings.items()):
        require(not path.startswith("/") and ".." not in Path(path).parts,
                "Unsafe original58 input path")
        body = subprocess.check_output(
            ["git", "--no-replace-objects", "cat-file", "blob", parent + ":" + path], cwd=ROOT)
        require(blob_pin(body) == pin, "Original58 input bytes differ: " + path)
        if path not in delta:
            require(manifest["payload"].get(path) == pin
                    and (ROOT / path).read_bytes() == body,
                    "Unchanged original58 input differs: " + path)
    require(set(manifest["payload"]) | {name, WORKFLOW} == set(prior_bindings),
            "Raw-parent continuation adds or removes an input path")
    changed = {}
    for line in git("diff", "--name-status", "--no-renames", parent, head).splitlines():
        status, path = line.split("\t")
        require(status == "M" and path not in changed,
                "Unexpected original58-parent path change")
        changed[path] = status
    require(changed == delta == manifest["expected_parent_delta"],
            "Exact original58-parent delta differs")
    return {"parent": parent, "parent_tree": spec["repository_parent_tree"],
            "actual_parent_delta": changed, "preserved_parent_input_files": prior_bindings,
            "reviewed_repository_ancestry": [
                {"commit": parent, "tree": spec["repository_parent_tree"],
                 "sole_parent": predecessor}] + prior_result["reviewed_repository_ancestry"],
            "preserved_previous_continuation": prior_result}


def prepare(out):
    require(platform.system() == "Linux" and platform.machine() == "x86_64",
            "This input is pinned to Linux x86_64")
    require(os.environ.get("GITHUB_ACTIONS") == "true", "Hosted invocation required")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push", "Only the original push is eligible")
    require(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Refusing a repeated attempt")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "Wrong repository")
    require(os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH, "Wrong branch")
    require(os.environ.get("GITHUB_WORKFLOW_REF") ==
            REPOSITORY + "/" + WORKFLOW + "@refs/heads/" + BRANCH, "Wrong workflow identity")
    head = git("rev-parse", "HEAD")
    require(re.fullmatch(r"[0-9a-f]{40}", head) is not None
            and head == os.environ.get("GITHUB_SHA"), "Head identity mismatch")
    require(not git("status", "--porcelain"), "Checkout is not clean")
    manifest_path = PACKAGE / "diagnostic_input.json"
    manifest_pin = identity(manifest_path)
    require(manifest_pin["sha256"] == os.environ.get("EXPECTED_MANIFEST_SHA256"),
            "Manifest hash differs from the workflow binding")
    supervisor_path = PACKAGE / "run_diagnostic.py"
    require(identity(supervisor_path)["sha256"] == os.environ.get("EXPECTED_SUPERVISOR_SHA256"),
            "Supervisor hash differs from the workflow binding")
    manifest = json.loads(manifest_path.read_bytes())
    payload = check_payload(manifest)
    required_ancestry_objects = ensure_required_ancestry_objects(out, manifest)
    parents = commit_parents(head)
    continuation = check_repository_continuation(manifest, head, manifest_path, supervisor_path)
    repository_parent = continuation["parent"]
    parent = manifest["historical_input_parent_commit"]
    baseline = manifest["baseline_commit"]
    require(parents == [repository_parent], "Not the sole closed-original reviewed input")
    ancestry = manifest["ancestry"]
    require(len(ancestry) == 4
            and len({node["commit"] for node in ancestry}) == 4
            and all(set(node) == {"commit", "tree", "sole_parent"} for node in ancestry),
            "Incomplete four-original ancestry")
    require(ancestry[0] == {"commit": parent, "tree": manifest["historical_input_parent_tree"],
                           "sole_parent": ancestry[1]["commit"]}
            and ancestry[1]["sole_parent"] == ancestry[2]["commit"]
            and ancestry[2]["sole_parent"] == ancestry[3]["commit"]
            and ancestry[3]["sole_parent"] == baseline,
            "Reviewed original ancestry chain differs")
    for node in ancestry:
        require(commit_parents(node["commit"]) == [node["sole_parent"]],
                "An original does not have its exact sole reviewed parent")
        require(git("rev-parse", node["commit"] + "^{tree}") == node["tree"],
                "Reviewed original tree mismatch")
    require(git("rev-parse", baseline + "^{tree}") == manifest["baseline_tree"],
            "Reviewed baseline tree mismatch")
    original_commit = ancestry[3]["commit"]
    original = manifest["original_input_files"]
    archives = manifest["original_input_archives"]
    require(len(original) == 13 and set(archives) == set(original)
            and len(set(archives.values())) == 13, "Incomplete original input preservation")
    archive_prefix = PACKAGE.relative_to(ROOT).as_posix() + "/original_attempt01/"
    original_bindings = {}
    for name, pin in sorted(original.items()):
        require(not name.startswith("/") and ".." not in Path(name).parts,
                "Unsafe original input path")
        archive = archives[name]
        require(archive.startswith(archive_prefix) and archive in payload,
                "Original input archive is outside the reviewed payload")
        require(manifest["payload"][archive] == pin, "Original archive pin differs")
        spec = original_commit + ":" + name
        require(git("rev-parse", spec) == pin["git_blob"], "Original parent blob differs")
        prior = subprocess.check_output(["git", "cat-file", "blob", spec], cwd=ROOT)
        require({"sha256": hashlib.sha256(prior).hexdigest(), "bytes": len(prior)} ==
                {"sha256": pin["sha256"], "bytes": pin["bytes"]},
                "Original parent bytes differ")
        require((ROOT / archive).read_bytes() == prior, "Original archive bytes differ")
        original_bindings[name] = pin
    failure_files = manifest["original_failure_files"]
    require(len(failure_files) == 10 and all(
                name.startswith(archive_prefix) and name in payload
                and manifest["payload"][name] == pin
                for name, pin in failure_files.items()), "First failure evidence scope differs")
    prior_inputs = manifest["prior_input_files"]
    prior_archives = manifest["prior_input_archives"]
    require(len(prior_inputs) == 100 and set(original) <= set(prior_inputs)
            and set(prior_archives) == set(original)
            and len(set(prior_archives.values())) == 13,
            "Incomplete fourth-original input preservation")
    prior_archive_prefix = PACKAGE.relative_to(ROOT).as_posix() + "/original_attempt04/"
    modified = {
        (PACKAGE / "search_right228.py").relative_to(ROOT).as_posix(),
        (PACKAGE / "run_diagnostic.py").relative_to(ROOT).as_posix(),
        (PACKAGE / "workflow_template.yml").relative_to(ROOT).as_posix(),
        (PACKAGE / "README.md").relative_to(ROOT).as_posix(),
        manifest_path.relative_to(ROOT).as_posix(), WORKFLOW}
    require(set(manifest["modified_original_paths"]) == modified,
            "Unreviewed existing-path modification")
    prior_bindings = {}
    prior_manifest_raw = None
    for name, pin in sorted(prior_inputs.items()):
        require(not name.startswith("/") and ".." not in Path(name).parts,
                "Unsafe prior input path")
        spec = parent + ":" + name
        require(git("rev-parse", spec) == pin["git_blob"], "Prior parent blob differs")
        prior = subprocess.check_output(["git", "cat-file", "blob", spec], cwd=ROOT)
        require({"sha256": hashlib.sha256(prior).hexdigest(), "bytes": len(prior)} ==
                {"sha256": pin["sha256"], "bytes": pin["bytes"]},
                "Prior parent bytes differ")
        if name in prior_archives:
            archive = prior_archives[name]
            require(archive.startswith(prior_archive_prefix) and archive in payload
                    and manifest["payload"][archive] == pin,
                    "Fourth-original archive pin or scope differs")
            require((ROOT / archive).read_bytes() == prior,
                    "Fourth-original archive bytes differ")
        if name not in modified:
            require(name in payload and manifest["payload"][name] == pin
                    and (ROOT / name).read_bytes() == prior,
                    "An unchanged prior input or historical archive differs")
        if name == manifest_path.relative_to(ROOT).as_posix():
            prior_manifest_raw = prior
        prior_bindings[name] = pin
    require(prior_manifest_raw is not None, "Prior manifest missing")
    prior_manifest = json.loads(prior_manifest_raw)
    require(prior_manifest["parent_commit"] == ancestry[1]["commit"]
            and prior_manifest["ancestry"] == ancestry[1:]
            and prior_manifest["baseline_commit"] == baseline
            and prior_manifest["original_input_files"] == original
            and prior_manifest["original_input_archives"] == archives
            and prior_manifest["original_failure_files"] == failure_files
            and manifest["first_original"] == prior_manifest["first_original"]
            and manifest["second_original"] == prior_manifest["second_original"]
            and manifest["third_original"] == prior_manifest["previous_original"]
            and manifest["prior_failure_files"] == prior_manifest["prior_failure_files"],
            "Prior manifest or historical-original preservation changed")
    prior_evidence = manifest["prior_original_evidence_files"]
    require(len(prior_evidence) == 54 and all(
                name.startswith(prior_archive_prefix) and name in payload
                and manifest["payload"][name] == pin
                for name, pin in prior_evidence.items()), "Fourth-original evidence scope differs")
    model_inputs = manifest["new_model_input_files"]
    model_prefix = PACKAGE.relative_to(ROOT).as_posix() + "/"
    require(len(model_inputs) == 8 and all(
                name.startswith(model_prefix) and name in payload
                and name not in prior_inputs and manifest["payload"][name] == pin
                for name, pin in model_inputs.items()), "Reviewed BV model-input scope differs")
    rank_evidence = manifest["rank_acceptance_evidence_files"]
    rank_prefix = model_prefix + "rank_acceptance/evidence/"
    require(type(rank_evidence) is dict and all(
                name.startswith(rank_prefix) and name in payload
                and name not in prior_inputs and manifest["payload"][name] == pin
                for name, pin in rank_evidence.items()), "Rank evidence scope differs")
    expected = payload | {manifest_path.relative_to(ROOT).as_posix(), WORKFLOW}
    require(set(prior_inputs) <= expected, "A prior input path was removed")
    additions = expected - set(prior_inputs)
    require(additions == set(prior_archives.values()) | set(prior_evidence)
            | set(model_inputs) | set(rank_evidence), "Unreviewed BV continuation addition")
    expected_parent_delta = {name: "A" for name in additions}
    expected_parent_delta.update({name: "M" for name in modified})
    changed = {}
    for line in git("diff", "--name-status", "--no-renames", parent, head).splitlines():
        status, name = line.split("\t")
        require(status in ("A", "M") and name not in changed,
                "Unexpected closed-parent input delta")
        changed[name] = status
    require(changed == expected_parent_delta == manifest["expected_historical_parent_delta"],
            "Actual historical-input-parent delta differs from the complete manifest")
    prior_delta = {}
    for line in git("diff", "--name-status", "--no-renames",
                    ancestry[1]["commit"], parent).splitlines():
        status, name = line.split("\t")
        require(status in ("A", "M") and name not in prior_delta,
                "Unexpected fourth-original input delta")
        prior_delta[name] = status
    require(prior_delta == manifest["expected_prior_parent_delta"]
            == prior_manifest["expected_parent_delta"],
            "Fourth-original delta differs from its exact original manifest")
    older_delta = {}
    for line in git("diff", "--name-status", "--no-renames",
                    ancestry[2]["commit"], ancestry[1]["commit"]).splitlines():
        status, name = line.split("\t")
        require(status in ("A", "M") and name not in older_delta,
                "Unexpected third-original input delta")
        older_delta[name] = status
    require(older_delta == manifest["expected_older_parent_delta"]
            == prior_manifest["expected_prior_parent_delta"],
            "Third-original delta differs from its exact original manifest")
    earliest_delta = {}
    for line in git("diff", "--name-status", "--no-renames",
                    original_commit, ancestry[2]["commit"]).splitlines():
        status, name = line.split("\t")
        require(status in ("A", "M") and name not in earliest_delta,
                "Unexpected second-original input delta")
        earliest_delta[name] = status
    require(earliest_delta == manifest["expected_earliest_parent_delta"]
            == prior_manifest["expected_older_parent_delta"],
            "Second-original delta differs from its exact original manifest")
    original_delta = {}
    for line in git("diff", "--name-status", "--no-renames",
                    baseline, original_commit).splitlines():
        status, name = line.split("\t")
        require(status == "A" and name not in original_delta,
                "First original changed a baseline path")
        original_delta[name] = status
    require(original_delta == {name: "A" for name in original},
            "First original's complete addition set differs")
    prior_baseline_delta = {}
    for line in git("diff", "--name-status", "--no-renames", baseline, parent).splitlines():
        status, name = line.split("\t")
        require(status == "A" and name not in prior_baseline_delta,
                "Fourth original changed a baseline path")
        prior_baseline_delta[name] = status
    require(prior_baseline_delta == {name: "A" for name in prior_inputs},
            "Fourth original's complete baseline addition set differs")
    baseline_delta = {}
    for line in git("diff", "--name-status", "--no-renames", baseline, head).splitlines():
        status, name = line.split("\t")
        require(status == "A" and name not in baseline_delta,
                "Retry changed a protected baseline path")
        baseline_delta[name] = status
    require(baseline_delta == {name: "A" for name in expected},
            "Actual baseline delta differs from the complete manifest")
    workflow_raw = (ROOT / WORKFLOW).read_text(encoding="utf-8")
    bindings = [
        (os.environ["EXPECTED_MANIFEST_SHA256"], "@MANIFEST_SHA256@"),
        (os.environ["EXPECTED_SUPERVISOR_SHA256"], "@SUPERVISOR_SHA256@")]
    for value, placeholder in bindings:
        require(workflow_raw.count(value) == 1, "Rendered workflow binding count mismatch")
        workflow_raw = workflow_raw.replace(value, placeholder)
    template_raw = (PACKAGE / "workflow_template.yml").read_text(encoding="utf-8")
    require(workflow_raw == template_raw, "Rendered workflow has an unreviewed change")
    require(shutil.disk_usage(out).free >= 512 * 1024**2, "Less than512 MiB free before launch")
    event_path = Path(os.environ["GITHUB_EVENT_PATH"])
    event_raw = event_path.read_bytes()
    event = json.loads(event_raw)
    require(event.get("after") == head and event.get("before") == repository_parent
            and event.get("ref") == "refs/heads/" + BRANCH
            and event.get("created") is False and event.get("deleted") is False,
            "Original closed-parent continuation push event mismatch")
    copied = out / "original_inputs"
    copied.mkdir(exist_ok=False)
    input_pins = {}
    for name in sorted(expected):
        source = ROOT / name
        target = copied / name
        target.parent.mkdir(parents=True, exist_ok=True)
        with target.open("xb") as handle:
            handle.write(source.read_bytes())
        input_pins[name] = identity(target)
    with (out / "original_event.json").open("xb") as handle:
        handle.write(event_raw)
    save(out / "SOURCE_PREFLIGHT.json", {
        "schema": "P196.FullRight228.SourcePreflight.RawParents.v3",
        "status": "PASS_ORIGINAL_INPUT_NO_QUERY_INVOKED", "head": head,
        "sole_parent": repository_parent, "parent_tree": manifest["parent_tree"],
        "historical_input_parent_commit": parent,
        "historical_input_parent_tree": manifest["historical_input_parent_tree"],
        "baseline_commit": baseline, "baseline_tree": manifest["baseline_tree"],
        "branch": BRANCH, "workflow": WORKFLOW, "manifest": manifest_pin,
        "complete_input_files": input_pins,
        "actual_parent_delta": continuation["actual_parent_delta"],
        "actual_historical_parent_delta": changed, "actual_baseline_delta": baseline_delta,
        "original_parent_delta": original_delta,
        "reviewed_ancestry": ancestry,
        "reviewed_repository_ancestry": continuation["reviewed_repository_ancestry"],
        "repository_continuation": manifest["repository_continuation"],
        "required_ancestry_objects": required_ancestry_objects,
        "required_ancestry_objects_file": identity(out / "REQUIRED_ANCESTRY_OBJECTS.json"),
        "preserved_repository_parent_input_files": continuation["preserved_parent_input_files"],
        "prior_parent_delta": prior_delta,
        "older_parent_delta": older_delta,
        "earliest_parent_delta": earliest_delta,
        "prior_baseline_delta": prior_baseline_delta,
        "preserved_prior_input_files": prior_bindings,
        "prior_input_archives": prior_archives,
        "prior_original_evidence_files": prior_evidence,
        "inherited_prior_failure_files": manifest["prior_failure_files"],
        "new_model_input_files": model_inputs,
        "rank_acceptance_evidence_files": rank_evidence,
        "rank_acceptance_requirement": manifest["rank_native_acceptance"],
        "actual_addition_paths": sorted(path for path, status in
                                       continuation["actual_parent_delta"].items() if status == "A"),
        "historical_input_addition_paths": sorted(additions),
        "preserved_original_input_files": original_bindings,
        "original_input_archives": archives,
        "original_failure_files": failure_files,
        "event": identity(out / "original_event.json"),
        "source_model_review": manifest["source_model_review"],
        "selected_source_handoff": manifest["selected_source_handoff"],
        "solver_invocations_so_far": 0, "accepted_Lean_claim": False})
    return manifest


def metadata(out):
    existing = ROOT / ".github/workflows/verify.yml"
    require(identity(existing) == {"sha256": "f9be421adb02c3292040f45a2e9552a9ef2837ece065b847ecd1b69101117341", "bytes": 5093},
            "Pinned canonical history-fetch workflow changed")
    lines = existing.read_text().splitlines()
    starts = [i for i, line in enumerate(lines) if line.strip() == "python3 - <<'PY'"]
    require(len(starts) == 1, "Authoritative history-fetch block changed")
    start = starts[0]
    indent = len(lines[start]) - len(lines[start].lstrip())
    end = next(i for i in range(start + 1, len(lines)) if lines[i].strip() == "PY")
    script = "\n".join(line[indent:] for line in lines[start+1:end]) + "\n"
    history = out / "historical_snapshot_fetch.py"
    with history.open("xb") as handle:
        handle.write(script.encode("utf-8"))
    require(identity(history) == {"sha256": "df56cdaf60bbb1f1735f5d502a7cdf7dd8e47bf6a9d2f40b1a2b7bdcefa98dcc", "bytes": 1240},
            "Canonical history-fetch block identity changed")
    history_plan = {
        "status": "INTENDED_NOT_YET_INVOKED",
        "authoritative_workflow": identity(existing),
        "exact_canonical_script": identity(history),
        "command": ["python3", "-B", str(history)],
        "timeout_seconds": 600,
        "canonical_validation_unchanged": True,
        "expected_digest_changes": False,
        "gate_bypass": False,
        "automatic_retry": False,
        "accepted_Lean_claim": False}
    save(out / "HISTORICAL_FETCH_PLAN.json", history_plan)
    print(json.dumps({"record": "HISTORICAL_FETCH_PLAN.json",
                      "identity": identity(out / "HISTORICAL_FETCH_PLAN.json"),
                      "value": history_plan}, sort_keys=True), flush=True)
    run_process(out, "history_fetch", ["python3", "-B", str(history)], 600)
    discovery = (
        "import json,sys;sys.path.insert(0,'tools');"
        "import research_catalog;"
        "print(json.dumps([str(p) for p in research_catalog.OUTPUTS]))")
    run_process(out, "catalog_output_inventory", [sys.executable, "-B", "-c", discovery], 60)
    names = json.loads((out / "catalog_output_inventory/stdout.log").read_bytes())
    require(isinstance(names, list) and all(isinstance(name, str) for name in names),
            "Canonical catalog output inventory is malformed")
    allowed = []
    for name in names:
        path = Path(name)
        absolute = path if path.is_absolute() else ROOT / path
        relative = absolute.resolve().relative_to(ROOT).as_posix()
        require(relative not in allowed, "Duplicate canonical catalog output")
        allowed.append(relative)
    commands = [
        ("repository_maintenance_tests",
         ["python3", "-B", "-m", "unittest", "discover", "-s", "tools", "-p", "test_*.py"]),
        ("catalog_write", [sys.executable, "-B", "tools/research_catalog.py", "--write"]),
        ("catalog_check", [sys.executable, "-B", "tools/research_catalog.py", "--check"]),
        ("references_check", [sys.executable, "-B", "tools/check_references.py", "--check"]),
        ("checkpoint_check", [sys.executable, "-B", "tools/audit_checkpoints.py", "--check"]),
        ("preservation_check", [sys.executable, "-B", "tools/audit_preservation.py", "--check"]),
        ("documentation_language_check",
         [sys.executable, "-B", "tools/check_documentation_language.py", "--check"])]
    for label, command in commands:
        run_process(out, label, command, 120)
    pins = catalog_state(allowed)
    generated = out / "generated_catalog"
    for relative in sorted(pins):
        target = generated / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        with target.open("xb") as handle:
            handle.write((ROOT / relative).read_bytes())
    save(out / "CATALOG_GATE.json", {
        "status": "PASS_METADATA_ONLY", "canonical_output_paths": allowed,
        "output_identities": pins, "commands": [command for _, command in commands],
        "staged_changes": False, "ref_changes": False, "compiler_invocations": 0})
    return allowed, pins


def main():
    run_id = os.environ.get("GITHUB_RUN_ID", "")
    attempt = os.environ.get("GITHUB_RUN_ATTEMPT", "")
    require(run_id.isdigit() and attempt.isdigit(), "Missing original hosted run identity")
    out = Path(os.environ["RUNNER_TEMP"]) / ("p196-full-right228-" + run_id + "-" + attempt)
    out.mkdir(parents=False, exist_ok=False)
    save(out / "HOST_INTENT.json", {
        "status": "INTENDED_NOT_YET_INVOKED", "repository": os.environ.get("GITHUB_REPOSITORY"),
        "input_commit": os.environ.get("GITHUB_SHA"), "branch_ref": os.environ.get("GITHUB_REF"),
        "workflow_ref": os.environ.get("GITHUB_WORKFLOW_REF"),
        "run_id": run_id, "run_attempt": attempt, "job_label": os.environ.get("GITHUB_JOB"),
        "diagnostic_search_processes_authorized": 1, "automatic_retry": False,
        "widths": WIDTHS, "maximum_sequential_solver_checks": len(WIDTHS),
        "accepted_Lean_claim": False, "P196_decided": False})
    status = "FAILED_BEFORE_QUERY"
    failure = None
    outcome = None
    query_invoked = False
    rank_gate = None
    try:
        affinity = os.sched_getaffinity(0)
        os.sched_setaffinity(0, {min(affinity)})
        resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))
        manifest = prepare(out)
        rank_gate = verify_rank_acceptance(manifest, out)
        allowed, catalog_pins = metadata(out)
        check_payload(manifest)
        environment = Path(os.environ["RUNNER_TEMP"]) / ("p196-full-right228-venv-" + run_id + "-" + attempt)
        require(not environment.exists(), "Refusing an existing diagnostic dependency environment")
        run_process(out, "venv_creation", [sys.executable, "-B", "-m", "venv", str(environment)], 60)
        python = environment / "bin/python"
        wheels = out / "dependency_wheels"
        wheels.mkdir(exist_ok=False)
        requirements = str(PACKAGE / "requirements.txt")
        run_process(out, "dependency_download", [
            str(python), "-I", "-B", "-m", "pip", "--isolated", "download",
            "--require-hashes", "--only-binary=:all:", "--no-deps", "--no-cache-dir",
            "--index-url", "https://pypi.org/simple", "--retries", "0", "--timeout", "30",
            "--dest", str(wheels),
            "-r", requirements], 120)
        wheel_files = list(wheels.iterdir())
        require(len(wheel_files) == 1 and wheel_files[0].name ==
                "z3_solver-5.5.0.0-py3-none-manylinux_2_27_x86_64.whl",
                "Unexpected dependency wheel set")
        require(identity(wheel_files[0])["sha256"] == WHEEL_SHA, "Wheel digest mismatch")
        run_process(out, "dependency_install", [
            str(python), "-I", "-B", "-m", "pip", "--isolated", "install",
            "--no-index", "--find-links", str(wheels), "--require-hashes",
            "--only-binary=:all:", "--no-deps", "--no-cache-dir", "-r", requirements], 120)
        probe = (
            "import importlib.metadata,json,platform,sys,z3;"
            "print(json.dumps({'package':importlib.metadata.version('z3-solver'),"
            "'solver_core':z3.get_version_string(),'python':sys.version,"
            "'platform':platform.platform(),'machine':platform.machine(),"
            "'solver_check_invoked':False},sort_keys=True))")
        run_process(out, "dependency_identity", [str(python), "-I", "-B", "-c", probe], 30)
        dependency = json.loads((out / "dependency_identity/stdout.log").read_bytes())
        require(dependency["package"] == "5.5.0.0" and dependency["machine"] == "x86_64"
                and dependency["solver_check_invoked"] is False, "Dependency identity mismatch")
        save(out / "DEPENDENCY.json", {
            "status": "PINNED_WHEEL_INSTALLED_NO_QUERY_YET", "wheel": identity(wheel_files[0]),
            "wheel_filename": wheel_files[0].name, "runtime": dependency,
            "requirements": identity(PACKAGE / "requirements.txt"),
            "package_environment": "fresh_per_original_run_no_cache_reuse"})
        check_payload(manifest)
        require(catalog_state(allowed) == catalog_pins, "Catalog changed during dependency setup")
        require(not (out / "query").exists(), "A query output directory already exists")
        command = [
            str(python), "-I", "-B", "-u", str(PACKAGE / "search_right228.py"),
            "--frames", str(PACKAGE / "right228_frames.json"),
            "--ranks", str(PACKAGE / "rank_zero_pairs.json"),
            "--output", str(out / "query"), "--timeout-ms", "70000"]
        query_invoked = True
        status = "QUERY_INVOKED_RESULT_NOT_YET_VALIDATED"
        run_process(out, "diagnostic_search", command, 1120)
        outcome = validate_results(out)
        check_payload(manifest)
        require(catalog_state(allowed) == catalog_pins, "Search modified repository files")
        status = outcome["status"]
    except BaseException as exc:
        failure = {"type": type(exc).__name__, "message": str(exc),
                   "traceback": traceback.format_exc()}
        status = "FAILED_OR_INCOMPLETE_QUERY" if query_invoked else "FAILED_BEFORE_QUERY"
    save(out / "HOST_RESULT.json", {
        "status": status, "failure": failure, "diagnostic_result": outcome,
        "search_process_intended": query_invoked, "automatic_retry": False,
        "rank_acceptance_gate_passed": rank_gate is not None
            and rank_gate["status"] == "PASS_EXACT_RANK_SOURCE_NATIVE_REPLAY",
        "rank_acceptance_gate": identity(out / "RANK_ACCEPTANCE_GATE.json")
            if (out / "RANK_ACCEPTANCE_GATE.json").is_file() else None,
        "solver_check_maximum": len(WIDTHS), "solver_scope": "fixed widths only",
        "input_commit": os.environ.get("GITHUB_SHA"), "run_id": run_id,
        "run_attempt": attempt, "compiler_invocations": 0, "official_replays": 0,
        "accepted_Lean_claim": False, "P196_decided": False,
        "qualification": "Only original records and complete raw files support diagnostics. "
                         "SAT is an uncompiled candidate; finite-width UNSAT is not a theorem."})
    finalize(out)
    return 0 if failure is None else 1


if __name__ == "__main__":
    sys.exit(main())

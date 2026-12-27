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
    require(manifest["schema"] == "P196.FullRight228.DiagnosticInput.v1", "Wrong manifest schema")
    require(manifest["branch"] == BRANCH and manifest["workflow_path"] == WORKFLOW, "Input scope changed")
    require(manifest["widths"] == WIDTHS and manifest["rotation"] == 0, "Query scope changed")
    require(manifest["solver_script"]["sha256"] ==
            "8cfc95c5868ebb1d8b73eca096b053450cab3aadc74dc6f6cfad6a7cd40d201a", "Reviewed script changed")
    require(manifest["frames"]["sha256"] ==
            "5e22011fc694a89fca3e860466dfaee0aab3c0bdc31af5da09a71ccc8f8dc2bb", "Frame input changed")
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
    selected = ["HOST_INTENT.json", "SOURCE_PREFLIGHT.json", "DEPENDENCY.json",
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
    parents = git("rev-list", "--parents", "-n", "1", "HEAD").split()
    parent = manifest["parent_commit"]
    baseline = manifest["baseline_commit"]
    require(parents == [head, parent], "Not the sole failed-parent reviewed input")
    ancestry = manifest["ancestry"]
    require(len(ancestry) == 3
            and len({node["commit"] for node in ancestry}) == 3
            and all(set(node) == {"commit", "tree", "sole_parent"} for node in ancestry),
            "Incomplete three-original ancestry")
    require(ancestry[0] == {"commit": parent, "tree": manifest["parent_tree"],
                           "sole_parent": ancestry[1]["commit"]}
            and ancestry[1]["sole_parent"] == ancestry[2]["commit"]
            and ancestry[2]["sole_parent"] == baseline,
            "Reviewed original ancestry chain differs")
    for node in ancestry:
        require(git("rev-list", "--parents", "-n", "1", node["commit"]).split()
                == [node["commit"], node["sole_parent"]],
                "An original does not have its exact sole reviewed parent")
        require(git("rev-parse", node["commit"] + "^{tree}") == node["tree"],
                "Reviewed original tree mismatch")
    require(git("rev-parse", baseline + "^{tree}") == manifest["baseline_tree"],
            "Reviewed baseline tree mismatch")
    original_commit = ancestry[2]["commit"]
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
    require(len(prior_inputs) == 65 and set(original) <= set(prior_inputs)
            and set(prior_archives) == set(original)
            and len(set(prior_archives.values())) == 13,
            "Incomplete third-original input preservation")
    prior_archive_prefix = PACKAGE.relative_to(ROOT).as_posix() + "/original_attempt03/"
    modified = {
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
                    "Third-original archive pin or scope differs")
            require((ROOT / archive).read_bytes() == prior,
                    "Third-original archive bytes differ")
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
            and prior_manifest["original_failure_files"] == failure_files,
            "Prior manifest or first-original preservation changed")
    prior_failures = manifest["prior_failure_files"]
    require(len(prior_failures) == 22 and all(
                name.startswith(prior_archive_prefix) and name in payload
                and manifest["payload"][name] == pin
                for name, pin in prior_failures.items()), "Third failure evidence scope differs")
    expected = payload | {manifest_path.relative_to(ROOT).as_posix(), WORKFLOW}
    require(set(prior_inputs) <= expected, "A prior input path was removed")
    additions = expected - set(prior_inputs)
    require(additions == set(prior_archives.values()) | set(prior_failures),
            "Unreviewed history-timeout retry addition")
    expected_parent_delta = {name: "A" for name in additions}
    expected_parent_delta.update({name: "M" for name in modified})
    changed = {}
    for line in git("diff", "--name-status", "--no-renames", parent, head).splitlines():
        status, name = line.split("\t")
        require(status in ("A", "M") and name not in changed,
                "Unexpected failed-parent input delta")
        changed[name] = status
    require(changed == expected_parent_delta == manifest["expected_parent_delta"],
            "Actual failed-parent delta differs from the complete manifest")
    prior_delta = {}
    for line in git("diff", "--name-status", "--no-renames",
                    ancestry[1]["commit"], parent).splitlines():
        status, name = line.split("\t")
        require(status in ("A", "M") and name not in prior_delta,
                "Unexpected third-original input delta")
        prior_delta[name] = status
    require(prior_delta == manifest["expected_prior_parent_delta"]
            == prior_manifest["expected_parent_delta"],
            "Third-original delta differs from its exact original manifest")
    older_delta = {}
    for line in git("diff", "--name-status", "--no-renames",
                    original_commit, ancestry[1]["commit"]).splitlines():
        status, name = line.split("\t")
        require(status in ("A", "M") and name not in older_delta,
                "Unexpected second-original input delta")
        older_delta[name] = status
    require(older_delta == manifest["expected_older_parent_delta"]
            == prior_manifest["expected_prior_parent_delta"],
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
                "Third original changed a baseline path")
        prior_baseline_delta[name] = status
    require(prior_baseline_delta == {name: "A" for name in prior_inputs},
            "Third original's complete baseline addition set differs")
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
    require(event.get("after") == head and event.get("before") == parent
            and event.get("ref") == "refs/heads/" + BRANCH
            and event.get("created") is False and event.get("deleted") is False,
            "Original failed-parent push event mismatch")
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
        "status": "PASS_ORIGINAL_INPUT_NO_QUERY_INVOKED", "head": head,
        "sole_parent": parent, "parent_tree": manifest["parent_tree"],
        "baseline_commit": baseline, "baseline_tree": manifest["baseline_tree"],
        "branch": BRANCH, "workflow": WORKFLOW, "manifest": manifest_pin,
        "complete_input_files": input_pins,
        "actual_parent_delta": changed, "actual_baseline_delta": baseline_delta,
        "original_parent_delta": original_delta,
        "reviewed_ancestry": ancestry,
        "prior_parent_delta": prior_delta,
        "older_parent_delta": older_delta,
        "prior_baseline_delta": prior_baseline_delta,
        "preserved_prior_input_files": prior_bindings,
        "prior_input_archives": prior_archives,
        "prior_failure_files": prior_failures,
        "actual_addition_paths": sorted(additions),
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
    try:
        affinity = os.sched_getaffinity(0)
        os.sched_setaffinity(0, {min(affinity)})
        resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))
        manifest = prepare(out)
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

#!/usr/bin/env python3
"""Run the frozen retained-adjacency extractor once for one authenticated cut."""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import resource
import shutil
import stat
import subprocess
import sys
import time
import traceback

ROOT = Path(__file__).resolve().parent
MIB = 1024 ** 2


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def regular(root, relative):
    rel = PurePosixPath(relative)
    require(bool(rel.parts) and not rel.is_absolute() and
            ".." not in rel.parts and "." not in rel.parts, "unsafe relative path")
    path = root.joinpath(*rel.parts)
    require(path.resolve().is_relative_to(root.resolve()), "path escaped root")
    current = root
    for part in rel.parts:
        current = current / part
        require(not current.is_symlink(), "symlink input")
    require(stat.S_ISREG(path.stat().st_mode), "input is not a regular file")
    return path


def checked(root, relative, pin):
    path = regular(root, relative)
    raw = path.read_bytes()
    require(len(raw) == pin["bytes"] and sha(raw) == pin["sha256"],
            "source or input pin mismatch: " + relative)
    return raw


def atomic_json(path, value):
    require(not path.exists(), "refusing to replace receipt")
    raw = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()
    temporary = path.with_name(path.name + ".partial")
    with temporary.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temporary, path)
    directory = os.open(path.parent, os.O_RDONLY)
    try:
        os.fsync(directory)
    finally:
        os.close(directory)
    require(path.read_bytes() == raw, "receipt readback")
    return {"bytes": len(raw), "sha256": sha(raw)}


def git(repo, *arguments):
    return subprocess.check_output(
        ["git", "-c", "core.hooksPath=/dev/null", *arguments],
        cwd=repo, text=True).strip()


def inventory(root, maximum_files=2048, maximum_bytes=1024 * MIB):
    entries = []
    total = 0
    for path in sorted(root.rglob("*")):
        require(not path.is_symlink(), "artifact or output symlink")
        if path.is_dir():
            continue
        relative = path.relative_to(root).as_posix()
        raw = regular(root, relative).read_bytes()
        total += len(raw)
        require(len(entries) < maximum_files and total <= maximum_bytes,
                "artifact inventory bound")
        entries.append({"path": relative, "bytes": len(raw), "sha256": sha(raw),
                        "mode": stat.S_IMODE(path.stat().st_mode)})
    return entries


def emit(path, label):
    if not path.exists():
        print("F86_SCC_FILE_ABSENT " + json.dumps({"path": label}), flush=True)
        return
    require(not path.is_symlink() and path.is_file(), "readout must be a file")
    raw = path.read_bytes()
    record = {"path": label, "bytes": len(raw), "sha256": sha(raw),
              "classification": "RETAINED_DATA_ONLY_NOT_A_LEAN_ACCEPTANCE"}
    if len(raw) > 256 * 1024:
        record["body_retained_in_artifact_only"] = True
        print("P196_RAW_METADATA " + json.dumps(record), flush=True)
        return
    encoded = base64.b64encode(raw).decode("ascii")
    width = 12288
    count = (len(encoded) + width - 1) // width
    print("P196_RAW_BEGIN " + json.dumps(
        dict(record, encoding="base64", chunks=count)), flush=True)
    for index in range(count):
        print("P196_RAW_CHUNK " + json.dumps({
            "path": label, "index": index,
            "data": encoded[index * width:(index + 1) * width]}), flush=True)
    print("P196_RAW_END " + json.dumps({
        "path": label, "chunks": count, "sha256": sha(raw)}), flush=True)


def report(work):
    for relative in (
        "receipts/INTENT.json", "receipts/ARTIFACT_INVENTORY.json",
        "receipts/SOURCE_BINDINGS.json", "receipts/EXTERNAL_RECEIPT.json",
        "receipts/FAILURE.json", "receipts/OUTPUT_FILES.json",
        "extraction/OUTCOME.json", "extraction/FAILURE.json",
        "extraction/CERTIFICATE.json", "extraction/root_components.json",
    ):
        emit(work / relative, relative)


def run(cut, original, work):
    require(cut in (0, 1), "only cut0 and cut1 are authorized")
    require(original.is_dir() and original.parent == work, "original/work layout")
    receipts = work / "receipts"
    require(not receipts.exists(), "receipt directory already exists; no retry")
    receipts.mkdir()
    started = time.monotonic()
    stage = "source_and_bootstrap"
    try:
        config_raw = (ROOT / "INPUTS.json").read_bytes()
        config = json.loads(config_raw)
        repo = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
        require(ROOT.is_relative_to(repo), "controller is outside checkout")
        require(os.environ["GITHUB_REPOSITORY"] == config["repository"], "repository")
        require(os.environ["GITHUB_REF"] == "refs/heads/" + config["branch"], "branch")
        require(os.environ["GITHUB_RUN_ATTEMPT"] == "1",
                "reruns require independent outcome reconciliation")
        head = git(repo, "rev-parse", "HEAD")
        require(head == os.environ["GITHUB_SHA"], "checkout/source commit")
        require(git(repo, "show", "-s", "--format=%P", "HEAD") ==
                config["bootstrap_parent"], "bootstrap sole parent")
        changes = git(repo, "diff", "--name-status", config["bootstrap_parent"], head)
        expected = sorted("A\t" + path for path in config["bootstrap_paths"])
        require(sorted(changes.splitlines()) == expected, "additive bootstrap scope")
        require(not git(repo, "status", "--porcelain", "--untracked-files=no"),
                "tracked source modification")
        require(shutil.disk_usage(work).free >= 64 * MIB, "64 MiB output guard")
        sources = []
        for relative, pin in sorted(config["source_files"].items()):
            raw = checked(repo, relative, pin)
            sources.append(dict(pin, path=relative))
            target = work / "sources" / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            with target.open("xb") as stream:
                stream.write(raw)
                stream.flush()
                os.fsync(stream.fileno())
            require(target.read_bytes() == raw, "source preservation")
        config_copy = work / "sources" / ROOT.relative_to(repo) / "INPUTS.json"
        with config_copy.open("xb") as stream:
            stream.write(config_raw)
            stream.flush()
            os.fsync(stream.fileno())
        atomic_json(receipts / "SOURCE_BINDINGS.json", {
            "head": head, "parent": config["bootstrap_parent"],
            "input_record_sha256": sha(config_raw), "source_files": sources})
        pin = config["cuts"][str(cut)]
        pins_path = repo / pin["pins_path"]
        pins_raw = checked(repo, pin["pins_path"], config["source_files"][pin["pins_path"]])
        pins = json.loads(pins_raw)
        require(pins["cut"] == cut and pins["status"] == "PINNED_ACTUAL_PROGRESS_READY",
                "cut pin schema")
        require(str(pin["original_run_id"]) == pins["run_id"] == "51648296506",
                "original run")
        input_path = repo / pin["input_path"]
        outcome_path = repo / pin["compact_outcome_path"]
        checked(repo, pin["input_path"],
                {"sha256": pins["input_sha256"], "bytes": pins["input_bytes"]})
        checked(repo, pin["compact_outcome_path"],
                {"sha256": pins["outcome_sha256"], "bytes": pins["outcome_bytes"]})
        atomic_json(receipts / "INTENT.json", {
            "status": "ONE_RETAINED_ONLY_SCC_EXTRACTION_AUTHORIZED",
            "cut": cut, "source_commit": head,
            "hosted_run_id": os.environ["GITHUB_RUN_ID"], "hosted_run_attempt": "1",
            "original_run_id": pin["original_run_id"],
            "original_artifact_id": pin["original_artifact_id"],
            "pins_sha256": sha(pins_raw), "compact_outcome_sha256": pins["outcome_sha256"],
            "new_physical_transition_evaluations_authorized": False,
            "root_block_analyze_calls_authorized": False,
            "Lean_compilation_authorized": False, "main_or_ref_writes_authorized": False,
            "compressed_original_zip_digest_independently_checked": False,
            "artifact_transport_scope": "Official download-artifact action; actual member hashes checked separately."})
        stage = "authenticate_original_members"
        members = inventory(original)
        atomic_json(receipts / "ARTIFACT_INVENTORY.json", {
            "original_artifact_id": pin["original_artifact_id"],
            "original_run_id": pin["original_run_id"], "files": members,
            "bytes": sum(row["bytes"] for row in members)})
        matches = [row for row in members
                   if PurePosixPath(row["path"]).name == "PROGRESS.json" and
                   row["sha256"] == pins["progress_sha256"] and
                   row["bytes"] == pins["progress_bytes"]]
        require(len(matches) == 1, "unique authenticated PROGRESS required")
        progress_path = regular(original, matches[0]["path"])
        retained_root = progress_path.parent
        require(not (work / "extraction").exists(), "extraction output must be fresh")
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
        resource.setrlimit(resource.RLIMIT_AS, (6 * 1024 ** 3, 6 * 1024 ** 3))
        command = [
            sys.executable, "-I", "-B", str(repo / config["adapter_path"]),
            "--core", str(repo / config["core_path"]),
            "--pins", str(pins_path), "--pins-sha256", sha(pins_raw),
            "--input", str(input_path), "--progress", str(progress_path),
            "--outcome", str(outcome_path), "--retained-root", str(retained_root),
            "--out", str(work / "extraction"),
        ]
        atomic_json(receipts / "SUBPROCESS_INTENT.json", {
            "command": command, "cut": cut, "maximum_invocations": 1,
            "timeout_seconds": 1200, "returncode_not_yet_observed": True,
            "reconciliation_required_if_terminal_receipt_missing": True})
        stage = "single_frozen_adapter_invocation"
        child_started = time.monotonic()
        returncode = None
        exception = None
        stdout = receipts / "extractor.stdout"
        stderr = receipts / "extractor.stderr"
        with stdout.open("xb") as out_stream, stderr.open("xb") as err_stream:
            try:
                completed = subprocess.run(command, cwd=work,
                    stdout=out_stream, stderr=err_stream, timeout=1200, check=False)
                returncode = completed.returncode
            except BaseException as exc:
                exception = {"type": type(exc).__name__, "message": str(exc)}
            finally:
                out_stream.flush()
                err_stream.flush()
                os.fsync(out_stream.fileno())
                os.fsync(err_stream.fileno())
        terminal = {
            "status": ("EXTRACTOR_RETURNED_CANDIDATE_REQUIRING_LEAN"
                       if returncode == 0 else
                       "EXTRACTOR_RETURNED_INSUFFICIENT_CERTIFICATE"
                       if returncode == 2 else "EXTRACTOR_FAILED_OR_INTERRUPTED"),
            "cut": cut, "source_commit": head, "actual_returncode": returncode,
            "subprocess_exception": exception,
            "subprocess_elapsed_seconds": time.monotonic() - child_started,
            "total_elapsed_seconds": time.monotonic() - started,
            "subprocess_start_attempts": 1, "subprocess_completed": returncode is not None,
            "stdout": {"bytes": stdout.stat().st_size, "sha256": sha(stdout.read_bytes())},
            "stderr": {"bytes": stderr.stat().st_size, "sha256": sha(stderr.read_bytes())},
            "new_physical_transition_evaluations": 0, "old_root_block_analysis_calls": 0,
            "Lean_verification_passed": False, "P196_resolved": False,
        }
        atomic_json(receipts / "EXTERNAL_RECEIPT.json", terminal)
        print("F86_OTHER_CUT_SCC_TERMINAL " + json.dumps(terminal), flush=True)
        stage = "post_execution_source_and_status"
        for relative, pin_source in config["source_files"].items():
            checked(repo, relative, pin_source)
        require((ROOT / "INPUTS.json").read_bytes() == config_raw, "config changed")
        if returncode in (0, 2):
            result = json.loads((work / "extraction" / "OUTCOME.json").read_bytes())
            expected_status = ("EXTRACTION_COMPLETE_CANDIDATE" if returncode == 0
                               else "EXTRACTION_COMPLETE_INSUFFICIENT")
            require(result["status"] == expected_status and result["cut"] == cut,
                    "extractor result/exit disagreement")
            require(result["new_physical_evaluations"] == 0 and
                    result["old_root_block_analysis_calls"] == 0 and
                    result["Lean_verification_passed"] is False, "result scope")
            require((result["unresolved_components"] == 0) == (returncode == 0),
                    "unresolved-component status")
        atomic_json(receipts / "OUTPUT_FILES.json", {
            "files": inventory(work), "self_excluded": True,
            "compressed_zip_hash_claimed": False})
        return returncode if returncode in (0, 2) else 1
    except BaseException as exc:
        trace = traceback.format_exc()
        with (receipts / "controller_failure.log").open("x", encoding="utf-8") as stream:
            stream.write(trace)
            stream.flush()
            os.fsync(stream.fileno())
        atomic_json(receipts / "FAILURE.json", {
            "status": "HOSTED_RETAINED_EXTRACTION_FAILED_NO_PROOF_CLAIM",
            "cut": cut, "stage": stage, "exception": type(exc).__name__,
            "message": str(exc), "elapsed_seconds": time.monotonic() - started,
            "Lean_verification_passed": False, "P196_resolved": False})
        print(trace, file=sys.stderr, flush=True)
        return 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode", required=True)
    launch = sub.add_parser("run")
    launch.add_argument("--cut", type=int, choices=(0, 1), required=True)
    launch.add_argument("--original", type=Path, required=True)
    launch.add_argument("--work", type=Path, required=True)
    readout = sub.add_parser("report")
    readout.add_argument("--work", type=Path, required=True)
    args = parser.parse_args()
    if args.mode == "report":
        report(args.work.resolve())
        return 0
    return run(args.cut, args.original.resolve(), args.work.resolve())


if __name__ == "__main__":
    sys.exit(main())

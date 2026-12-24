#!/usr/bin/env python3
"""Export exact previously accepted source/object/trace pairs; execute no Lean.

All source and cache inputs are read-only. Writes are confined to the explicit
RUNNER_TEMP output directory. This program neither creates acceptance-ledger
entries nor invokes a compiler, checker, verifier, or cache-saving action.
"""
from __future__ import annotations

import argparse
import base64
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tarfile
import urllib.request


SCHEMA = "p196-t5-gauge-accepted-cache-export-v1"
REPOSITORY = "taco-jpg/p196-algorithm"
EXPORT_BRANCH = "ci/serotine57-t5-gauge"
SOURCE_COMMIT = "92af573a93dc23479019fd189ca711318fb086a1"
SOURCE_RUN = 51571338698
SOURCE_JOB = 159390537147
EXPECTED_MODULES = 38
TOOLCHAIN = "leanprover/lean4:v4.19.0"
RECEIPT_BLOB = "fe957dc781a172e73ced728f21e2f10a62d5a337"
RECEIPT_SHA256 = "8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d"
RECEIPT_BYTES = 4009636
CACHE_KEY = (
    "lake-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-"
    "92af573a93dc23479019fd189ca711318fb086a1-51571338698-1"
)
MAX_API_BYTES = 8 * 1024**2
MAX_SOURCE_BYTES = 4 * 1024**2
MAX_OBJECT_BYTES = 64 * 1024**2
MAX_TRACE_BYTES = 1024**2
MAX_LEDGER_BYTES = 8 * 1024**2
MAX_TOTAL_BYTES = 128 * 1024**2
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def regular_bytes(path: Path, maximum: int) -> bytes:
    path = path.absolute()
    for part in (path, *path.parents):
        require(not part.is_symlink(), "Symlink input rejected: " + str(part))
    before = path.stat()
    require(stat.S_ISREG(before.st_mode), "Nonregular input rejected: " + str(path))
    require(before.st_size <= maximum, "Input exceeds byte bound: " + str(path))
    with path.open("rb") as handle:
        data = handle.read(maximum + 1)
    after = path.stat()
    require(len(data) <= maximum, "Input exceeds read bound: " + str(path))
    require(
        (before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns)
        == (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns),
        "Input changed during read: " + str(path),
    )
    require(len(data) == before.st_size, "Input size changed: " + str(path))
    return data


def prepare_output(path: Path) -> Path:
    temporary = Path(os.environ["RUNNER_TEMP"]).resolve()
    absolute = path.absolute()
    for part in (absolute, *absolute.parents):
        require(not part.is_symlink(), "Symlink output rejected: " + str(part))
    require(absolute.resolve().is_relative_to(temporary), "Output must be inside RUNNER_TEMP")
    require(absolute.resolve() != temporary, "Use a dedicated output directory")
    absolute.mkdir(parents=True, exist_ok=True)
    return absolute


def write_new(output: Path, name: str, data: bytes) -> None:
    require(re.fullmatch(r"[A-Za-z0-9_.-]+", name) is not None, "Invalid output filename")
    with (output / name).open("xb") as handle:
        handle.write(data)


def json_bytes(value: object) -> bytes:
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def load_manifest(path: Path, expected: str) -> tuple[dict, bytes]:
    require(re.fullmatch(r"[0-9a-f]{64}", expected) is not None, "Invalid manifest digest")
    raw = regular_bytes(path, 256 * 1024)
    require(digest(raw) == expected, "Manifest digest mismatch")
    value = json.loads(raw)
    require(value["schema"] == SCHEMA, "Manifest schema mismatch")
    require(value["repository"] == REPOSITORY, "Repository mismatch")
    require(value["export_branch"] == EXPORT_BRANCH, "Export branch mismatch")
    require(value["source_commit"] == SOURCE_COMMIT, "Source commit mismatch")
    require(value["source_run_id"] == SOURCE_RUN, "Original run mismatch")
    require(value["source_job_id"] == SOURCE_JOB, "Original job mismatch")
    require(value["source_branch"] == "main", "Original cache must be main-scoped")
    require(value["cache_key"] == CACHE_KEY, "Cache key mismatch")
    require(value["toolchain"] == TOOLCHAIN, "Toolchain mismatch")
    receipt = value["receipt"]
    require(receipt == {"git_blob": RECEIPT_BLOB, "sha256": RECEIPT_SHA256,
                        "bytes": RECEIPT_BYTES}, "Receipt identity mismatch")
    modules = value["modules"]
    require(isinstance(modules, dict) and len(modules) == EXPECTED_MODULES,
            "Unexpected selected module count")
    for module, item in modules.items():
        require(re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", module) is not None,
                "Invalid module name")
        require(item["source_path"] == "lean/" + module.replace(".", "/") + ".lean",
                "Source path mismatch")
        require(item["object_path"] == "lean/.lake/build/lib/lean/"
                + module.replace(".", "/") + ".olean", "Object path mismatch")
        require(item["trace_path"] == "lean/.lake/build/lib/lean/"
                + module.replace(".", "/") + ".trace", "Trace path mismatch")
        for key in ("source_sha256", "accepted_kernel_key"):
            require(re.fullmatch(r"[0-9a-f]{64}", item[key]) is not None,
                    "Invalid selected binding")
        require(isinstance(item["p196_imports"], list), "Invalid import list")
        require(set(item["p196_imports"]) <= set(modules), "Incomplete P196 import closure")
    require(set(value["roots"]) <= set(modules), "Missing root module")
    reached: set[str] = set()
    pending = list(value["roots"])
    while pending:
        module = pending.pop()
        if module not in reached:
            reached.add(module)
            pending.extend(modules[module]["p196_imports"])
    require(reached == set(modules), "Manifest contains unrelated modules")
    require(value["exporter_sha256"] == digest(regular_bytes(Path(__file__), 128 * 1024)),
            "Exporter digest mismatch")
    return value, raw


def workflow_context() -> None:
    require(os.environ["GITHUB_REPOSITORY"] == REPOSITORY, "Unexpected workflow repository")
    require(os.environ["GITHUB_REF"] == "refs/heads/" + EXPORT_BRANCH,
            "Unexpected workflow branch")
    require(os.environ["GITHUB_EVENT_NAME"] == "push", "Unexpected workflow event")


def api_json(endpoint: str) -> tuple[dict, bytes]:
    allowed = {
        "actions/runs/" + str(SOURCE_RUN),
        "actions/jobs/" + str(SOURCE_JOB),
        "git/blobs/" + RECEIPT_BLOB,
    }
    require(endpoint in allowed, "Unapproved API read")
    request = urllib.request.Request(
        "https://api.github.com/repos/" + REPOSITORY + "/" + endpoint,
        headers={"Authorization": "Bearer " + os.environ["GH_TOKEN"],
                 "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28"},
        method="GET",
    )
    with urllib.request.urlopen(request, timeout=30) as response:
        raw = response.read(MAX_API_BYTES + 1)
    require(len(raw) <= MAX_API_BYTES, "API response exceeds bound")
    value = json.loads(raw)
    require(isinstance(value, dict), "API response must be an object")
    return value, raw


def authenticate_receipt(raw: bytes, manifest: dict) -> dict:
    require(len(raw) == RECEIPT_BYTES and digest(raw) == RECEIPT_SHA256,
            "Original receipt byte identity mismatch")
    git_digest = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    require(git_digest == RECEIPT_BLOB, "Original receipt Git blob mismatch")
    report = json.loads(raw)
    require(report["source_commit"] == SOURCE_COMMIT, "Receipt source mismatch")
    require(report["status"] == "passed" and report["errors"] == [], "Unaccepted receipt")
    require(report["mode"] == "full" and report["toolchain"] == TOOLCHAIN,
            "Receipt scope or toolchain mismatch")
    require(set(report["allowed_axioms"]) == ALLOWED_AXIOMS, "Axiom policy mismatch")
    for name in ("rules", "build", "kernel_replay", "axioms"):
        require(report["phases"][name]["status"] == "passed", "Failed original phase: " + name)
    require(report["phases"]["build"]["selected_module_count"] == 6784,
            "Original build count mismatch")
    require(report["phases"]["kernel_replay"]["module_count"] == 6784
            and report["phases"]["kernel_replay"]["incomplete_count"] == 0,
            "Original replay scope mismatch")
    keys = report["phases"]["kernel_replay"]["accepted_module_keys"]
    for module, item in manifest["modules"].items():
        require(report["source_modules_sha256"][module] == item["source_sha256"],
                "Unaccepted source: " + module)
        require(keys[module] == item["accepted_kernel_key"], "Unaccepted object key: " + module)
    return report


def validate_checkout(workspace: Path, manifest: dict, require_empty_cache: bool) -> None:
    require(workspace.resolve() == Path(os.environ["GITHUB_WORKSPACE"]).resolve(),
            "Workspace mismatch")
    head = subprocess.check_output(["git", "-C", str(workspace), "rev-parse", "HEAD"],
                                   text=True).strip()
    require(head == SOURCE_COMMIT, "Checkout is not the immutable accepted source")
    if require_empty_cache:
        require(not os.path.lexists(workspace / "lean/.lake"), "Cache path exists before restore")
    toolchain = regular_bytes(workspace / "lean/lean-toolchain", 128)
    require(digest(toolchain) == manifest["toolchain_file_sha256"], "Toolchain file changed")
    require(toolchain.decode().strip() == TOOLCHAIN, "Toolchain text changed")
    for module, item in manifest["modules"].items():
        source = regular_bytes(workspace / item["source_path"], MAX_SOURCE_BYTES)
        require(digest(source) == item["source_sha256"], "Source changed: " + module)


def bind(args: argparse.Namespace, output: Path, manifest: dict, manifest_raw: bytes) -> None:
    workflow_context()
    validate_checkout(args.workspace, manifest, require_empty_cache=True)
    run, run_raw = api_json("actions/runs/" + str(SOURCE_RUN))
    job, job_raw = api_json("actions/jobs/" + str(SOURCE_JOB))
    require(run["id"] == SOURCE_RUN and run["head_sha"] == SOURCE_COMMIT,
            "Original run identity mismatch")
    require(run["head_branch"] == "main" and run["event"] == "push"
            and run["run_attempt"] == 1, "Original run context mismatch")
    require(run["status"] == "completed" and run["conclusion"] == "failure",
            "Original overall workflow outcome mismatch")
    require(job["id"] == SOURCE_JOB and job["run_id"] == SOURCE_RUN
            and job["head_sha"] == SOURCE_COMMIT, "Original job identity mismatch")
    require(job["name"] == "verify" and job["status"] == "completed"
            and job["conclusion"] == "success", "Original proof job was not successful")
    steps = {item["number"]: item for item in job["steps"]}
    expected_steps = {
        6: "Verify",
        7: "Save active verification evidence",
        8: "Save built modules (also after a failure or timeout, so progress is kept)",
    }
    for number, name in expected_steps.items():
        require(steps[number]["name"] == name and steps[number]["status"] == "completed"
                and steps[number]["conclusion"] == "success", "Required original job stage failed")
    blob, _ = api_json("git/blobs/" + RECEIPT_BLOB)
    require(blob["sha"] == RECEIPT_BLOB and blob["encoding"] == "base64",
            "Unexpected receipt blob response")
    report_raw = base64.b64decode("".join(blob["content"].split()), validate=True)
    authenticate_receipt(report_raw, manifest)
    write_new(output, "input-manifest.json", manifest_raw)
    write_new(output, "original-verification.json", report_raw)
    write_new(output, "original-run.json", run_raw)
    write_new(output, "original-job.json", job_raw)
    write_new(output, "binding.json", json_bytes({
        "schema": SCHEMA, "status": "ORIGINAL_ACCEPTANCE_AUTHENTICATED",
        "source_commit": SOURCE_COMMIT, "source_run_id": SOURCE_RUN, "source_job_id": SOURCE_JOB,
        "source_branch": "main", "original_workflow_conclusion": "failure",
        "original_proof_job_conclusion": "success", "receipt_sha256": RECEIPT_SHA256,
        "input_manifest_sha256": digest(manifest_raw), "selected_modules": EXPECTED_MODULES,
        "cache_key": CACHE_KEY, "export_workflow_commit": os.environ["GITHUB_SHA"],
        "export_run_id": os.environ["GITHUB_RUN_ID"], "compiler_checker_verifier_invocations": [],
    }))
    print("Authenticated original acceptance for", EXPECTED_MODULES, "selected modules.")


def package(args: argparse.Namespace, output: Path, manifest: dict, manifest_raw: bytes) -> None:
    workflow_context()
    status = {
        "expected_key": CACHE_KEY, "cache_hit": args.cache_hit,
        "primary_key": args.cache_primary_key, "matched_key": args.cache_matched_key,
        "binding_outcome": args.binding_outcome, "restore_outcome": args.restore_outcome,
        "source_cache_scope": "refs/heads/main", "export_run_id": os.environ["GITHUB_RUN_ID"],
    }
    write_new(output, "cache-status.json", json_bytes(status))
    require(args.binding_outcome == "success" and args.restore_outcome == "success",
            "Binding or cache restore did not succeed")
    require(args.cache_hit == "true" and args.cache_primary_key == CACHE_KEY
            and args.cache_matched_key == CACHE_KEY, "Exact original cache hit required; no fallback")
    validate_checkout(args.workspace, manifest, require_empty_cache=False)
    require(regular_bytes(output / "input-manifest.json", 256 * 1024) == manifest_raw,
            "Manifest changed between stages")
    receipt_raw = regular_bytes(output / "original-verification.json", MAX_API_BYTES)
    authenticate_receipt(receipt_raw, manifest)
    ledger_path = args.workspace / "lean/.lake/kernel-replay-ok.json"
    ledger_raw = regular_bytes(ledger_path, MAX_LEDGER_BYTES)
    ledger = json.loads(ledger_raw)
    require(isinstance(ledger, dict), "Original ledger is not an object")
    members: dict[str, bytes] = {}
    originals: dict[str, tuple[Path, int]] = {}
    total = 0

    def retain(name: str, data: bytes, original: Path | None = None, maximum: int = MAX_TOTAL_BYTES) -> None:
        nonlocal total
        require(name not in members, "Duplicate archive member")
        require(not name.startswith("/") and ".." not in Path(name).parts,
                "Unsafe archive member")
        total += len(data)
        require(total <= MAX_TOTAL_BYTES, "Selected export exceeds 128 MiB bound")
        members[name] = data
        if original is not None:
            originals[name] = (original, maximum)

    bindings = {}
    for module, item in manifest["modules"].items():
        source = regular_bytes(args.workspace / item["source_path"], MAX_SOURCE_BYTES)
        obj = regular_bytes(args.workspace / item["object_path"], MAX_OBJECT_BYTES)
        trace = regular_bytes(args.workspace / item["trace_path"], MAX_TRACE_BYTES)
        actual = digest(TOOLCHAIN.encode() + obj + trace)
        require(digest(source) == item["source_sha256"], "Source mismatch: " + module)
        require(actual == item["accepted_kernel_key"], "Object/trace acceptance mismatch: " + module)
        require(ledger.get(module) == actual, "Original ledger key mismatch: " + module)
        for field, raw, bound in (("source_path", source, MAX_SOURCE_BYTES),
                                  ("object_path", obj, MAX_OBJECT_BYTES),
                                  ("trace_path", trace, MAX_TRACE_BYTES)):
            retain(item[field], raw, args.workspace / item[field], bound)
        bindings[module] = {
            "source_sha256": digest(source), "object_sha256": digest(obj),
            "trace_sha256": digest(trace), "accepted_kernel_key": actual,
            "original_receipt_key_matches": True, "original_ledger_key_matches": True,
        }
    retain("lean/.lake/kernel-replay-ok.json", ledger_raw, ledger_path, MAX_LEDGER_BYTES)
    tc_path = args.workspace / "lean/lean-toolchain"
    retain("lean/lean-toolchain", regular_bytes(tc_path, 128), tc_path, 128)
    retain("evidence/original-verification.json", receipt_raw)
    retain("evidence/input-manifest.json", manifest_raw)
    for name in ("binding.json", "cache-status.json", "original-run.json", "original-job.json"):
        retain("evidence/" + name, regular_bytes(output / name, MAX_API_BYTES))
    archive_path = output / "accepted-t5-imports.tar.gz"
    with archive_path.open("xb") as raw_archive:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw_archive, mtime=0, compresslevel=6) as zipped:
            with tarfile.open(fileobj=zipped, mode="w|") as archive:
                for name, raw in sorted(members.items()):
                    info = tarfile.TarInfo(name)
                    info.size = len(raw)
                    info.mode = 0o644
                    info.mtime = 0
                    archive.addfile(info, io.BytesIO(raw))
    archive_raw = regular_bytes(archive_path, MAX_TOTAL_BYTES)
    with tarfile.open(fileobj=io.BytesIO(archive_raw), mode="r:gz") as archive:
        infos = archive.getmembers()
        require(len(infos) == len(members) and {i.name for i in infos} == set(members),
                "Packaged member set mismatch")
        for info in infos:
            require(info.isfile() and not info.issym() and not info.islnk(), "Nonregular archive member")
            stream = archive.extractfile(info)
            require(stream is not None and stream.read() == members[info.name],
                    "Packaged member bytes mismatch")
    for name, (original, maximum) in originals.items():
        require(regular_bytes(original, maximum) == members[name],
                "Source/cache input changed during packaging: " + name)
    result = {
        "schema": SCHEMA, "status": "EXACT_ACCEPTED_IMPORTS_EXPORTED",
        "source_commit": SOURCE_COMMIT, "source_run_id": SOURCE_RUN, "source_job_id": SOURCE_JOB,
        "receipt_sha256": RECEIPT_SHA256, "input_manifest_sha256": digest(manifest_raw),
        "source_cache_key": CACHE_KEY, "exact_cache_hit": True,
        "export_workflow_commit": os.environ["GITHUB_SHA"], "export_run_id": os.environ["GITHUB_RUN_ID"],
        "objects": bindings, "source_cache_ledger_sha256": digest(ledger_raw),
        "archive": {"file": archive_path.name, "sha256": digest(archive_raw), "bytes": len(archive_raw)},
        "files": [{"path": name, "sha256": digest(raw), "bytes": len(raw)}
                  for name, raw in sorted(members.items())],
        "uncompressed_bytes": total, "compiler_checker_verifier_invocations": [],
        "source_or_cache_files_modified": False, "acceptance_ledger_modified": False,
        "acceptance_ledger_entries_synthesized": False, "cache_saved": False,
        "new_mathematical_acceptance_claimed": False,
    }
    write_new(output, "export-result.json", json_bytes(result))
    print("Exported", EXPECTED_MODULES, "accepted source/object/trace pairs; archive SHA256", digest(archive_raw))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=["bind", "package"])
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--expected-manifest", required=True)
    parser.add_argument("--workspace", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--cache-hit", default="")
    parser.add_argument("--cache-primary-key", default="")
    parser.add_argument("--cache-matched-key", default="")
    parser.add_argument("--binding-outcome", default="")
    parser.add_argument("--restore-outcome", default="")
    args = parser.parse_args()
    output: Path | None = None
    try:
        output = prepare_output(args.output)
        manifest, raw = load_manifest(args.manifest, args.expected_manifest)
        if args.stage == "bind":
            bind(args, output, manifest, raw)
        else:
            package(args, output, manifest, raw)
        return 0
    except Exception as error:
        if output is not None:
            failure = {"schema": SCHEMA, "stage": args.stage, "status": "FAILED",
                       "error_type": type(error).__name__, "message": str(error)[:2000],
                       "compiler_checker_verifier_invocations": [],
                       "new_mathematical_acceptance_claimed": False}
            try:
                write_new(output, "failure-" + args.stage + ".json", json_bytes(failure))
            except OSError:
                pass
        print("Accepted cache export failed:", type(error).__name__, str(error)[:2000], file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())

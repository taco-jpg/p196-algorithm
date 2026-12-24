#!/usr/bin/env python3
"""One bounded metadata-only cache GET. No cache restore/save or proof command."""
import sys
sys.dont_write_bytecode = True
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import shutil
import stat
import traceback
from cache_import import need, member, checked, file_sha, write_json
from process_capture import run_once

HERE = Path(__file__).resolve().parent
REPO = "taco-jpg/p196-algorithm"
REF = "refs/heads/research/f86-cache-metadata-20261224"
ENDPOINT = ("repos/" + REPO + "/actions/caches?ref=refs/heads/main"
            "&per_page=100&sort=created_at&direction=desc")
WORK_NAME = "f86_main_cache_metadata_51685360533_followup"


def source_guard(manifest_sha, activation_sha):
    path = member(HERE, "SOURCE_MANIFEST.json")
    need(file_sha(path) == manifest_sha, "Unreviewed source inventory.")
    manifest = json.loads(path.read_bytes())
    expected = set(manifest["files"]) | {"SOURCE_MANIFEST.json", "ACTIVATION.json"}
    observed = {p.relative_to(HERE).as_posix() for p in HERE.rglob("*") if p.is_file()}
    need(observed == expected, "Source membership differs.")
    for p in HERE.rglob("*"):
        need(not p.is_symlink(), "Source symlink rejected.")
    for name, pin in manifest["files"].items():
        checked(HERE, dict(pin, path=name))
    ap = member(HERE, "ACTIVATION.json")
    need(file_sha(ap) == activation_sha, "Unreviewed readiness bytes.")
    activation = json.loads(ap.read_bytes())
    need(activation["ready"] is True and activation["metadata_get_authorized"] is True,
         "Inactive source-only proposal.")
    review = activation["independent_review"]
    need(isinstance(review, dict) and review["source_manifest_sha256"] == manifest_sha
         and review["controller_sha256"] == file_sha(HERE / "inventory.py")
         and len(review["commit"]) == 40 and len(review["sha256"]) == 64,
         "Exact independent review binding is missing.")
    inputs = json.loads(member(HERE, "INPUTS.json").read_bytes())
    need(inputs["endpoint"] == ENDPOINT and inputs["owned_ref"] == REF,
         "The single metadata scope changed.")
    return manifest


def preserve_source(out, manifest):
    for name in sorted(set(manifest["files"]) | {"SOURCE_MANIFEST.json", "ACTIVATION.json"}):
        src = member(HERE, name)
        before = (src.stat().st_size, file_sha(src), stat.S_IMODE(src.stat().st_mode))
        dest = out / "checked_source" / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open("xb") as f:
            f.write(src.read_bytes())
            f.flush()
            os.fsync(f.fileno())
        os.chmod(dest, before[2])
        need(before == (dest.stat().st_size, file_sha(dest), stat.S_IMODE(dest.stat().st_mode))
             == (src.stat().st_size, file_sha(src), stat.S_IMODE(src.stat().st_mode)),
             "Source copy changed.")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--manifest-sha256", required=True)
    ap.add_argument("--activation-sha256", required=True)
    args = ap.parse_args()
    need(os.environ.get("GITHUB_REPOSITORY") == REPO, "Wrong repository.")
    need(os.environ.get("GITHUB_EVENT_NAME") == "push"
         and os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Single push attempt only.")
    need(os.environ.get("GITHUB_REF") == REF and os.environ.get("GITHUB_JOB") == "inventory",
         "Wrong owned metadata route/job.")
    need(os.environ.get("RUNNER_OS") == "Linux" and os.environ.get("RUNNER_ARCH") == "X64",
         "Pinned Linux x86_64 host required.")
    root = Path(os.environ["RUNNER_TEMP"]) / WORK_NAME
    need(not root.exists() and not root.is_symlink(), "Output is not fresh.")
    out = root / "out"
    out.mkdir(parents=True)
    context = {
        "repository": REPO, "run_id": int(os.environ["GITHUB_RUN_ID"]), "attempt": 1,
        "source_commit": os.environ["GITHUB_SHA"], "ref": REF, "job_key": "inventory",
        "actual_numeric_job_id": None,
        "source_manifest_sha256": args.manifest_sha256,
        "activation_sha256": args.activation_sha256,
        "endpoint": ENDPOINT, "method": "GET", "page_limit": 1, "per_page": 100,
        "runner_os": os.environ["RUNNER_OS"], "runner_arch": os.environ["RUNNER_ARCH"],
        "image_os": os.environ.get("ImageOS"), "image_version": os.environ.get("ImageVersion"),
        "cache_restore_or_save": False, "key_selection_or_fallback": False,
        "new_Lean_or_native_query": False}
    write_json(out / "INTENT.json", dict(context, status="METADATA_INTENT_NO_OUTCOME"))
    try:
        manifest = source_guard(args.manifest_sha256, args.activation_sha256)
        need(shutil.disk_usage(Path(os.environ["GITHUB_WORKSPACE"])).free >= (64 << 20),
             "Unchanged 64MiB workspace headroom guard failed.")
        resource.setrlimit(resource.RLIMIT_AS, (2 << 30, 2 << 30))
        resource.setrlimit(resource.RLIMIT_FSIZE, (32 << 20, 32 << 20))
        allowed = os.sched_getaffinity(0)
        os.sched_setaffinity(0, {min(allowed)})
        preserve_source(out, manifest)
        command = ["gh", "api", "--method", "GET", ENDPOINT]
        receipt = run_once(command, Path(os.environ["GITHUB_WORKSPACE"]),
                           out / "metadata_request", "one_main_cache_metadata_GET",
                           context["source_commit"], 120, env=os.environ.copy(),
                           lean_limits=False)
        path = member(out, "metadata_request/output.log")
        need(path.stat().st_size <= (32 << 20), "Response exceeds metadata bound.")
        body = json.loads(path.read_bytes())
        need(isinstance(body, dict) and isinstance(body.get("actions_caches"), list)
             and isinstance(body.get("total_count"), int)
             and not isinstance(body["total_count"], bool), "Unexpected metadata response schema.")
        returned = len(body["actions_caches"])
        need(0 <= returned <= 100 and body["total_count"] >= returned,
             "Unexpected bounded-page counts.")
        write_json(out / "RESULT.json", dict(
            context, status="CACHE_METADATA_OBSERVED_NOT_OBJECT_RECOVERY",
            actual_api_exit_code=receipt["exit_code"],
            response_sha256=file_sha(path), response_bytes=path.stat().st_size,
            returned_records=returned, provider_total_count=body["total_count"],
            further_pages_exist=body["total_count"] > returned,
            additional_page_requested=False, selected_key=None,
            cache_availability_or_original_object_compatibility_established=False,
            original_carrier_recovered=False, current_acceptance=False,
            note="One provider metadata page only; no restore, key choice, proof, or global absence claim."))
    except BaseException as error:
        write_json(out / "FAILURE.json", dict(
            context, status="METADATA_REQUEST_OR_VALIDATION_FAILED_NO_ABSENCE_INFERENCE",
            error_type=type(error).__name__, message=str(error),
            traceback=traceback.format_exc(), automatic_retry=False,
            source_or_scope_expansion=False, cache_absence_established=False,
            current_acceptance=False))
        raise


if __name__ == "__main__":
    main()

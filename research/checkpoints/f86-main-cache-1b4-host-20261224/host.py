#!/usr/bin/env python3
"""Two-job, read-only historical cache recovery. Source-only until activated."""
import sys
sys.dont_write_bytecode = True
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import resource
import shutil
import stat
import tarfile
import traceback
import zipfile

from cache_import import need, member, checked, file_sha, write_json
from process_capture import run_once

HERE = Path(__file__).resolve().parent
REPOSITORY = "taco-jpg/p196-algorithm"
WORK_NAME = "f86_main_cache_1b4_readonly"
MAX_RAW_BYTES = 2 << 30
MAX_FILES = 100000


def env_context():
    need(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "Wrong repository.")
    need(os.environ.get("GITHUB_EVENT_NAME") == "push", "Only the single owned push is allowed.")
    need(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Workflow reruns are forbidden.")
    need(os.environ.get("RUNNER_OS") == "Linux" and os.environ.get("RUNNER_ARCH") == "X64",
         "Original Linux x86_64 cache boundary required.")
    return {"repository": REPOSITORY, "run_id": int(os.environ["GITHUB_RUN_ID"]),
            "attempt": 1, "bootstrap_sha": os.environ["GITHUB_SHA"],
            "ref": os.environ["GITHUB_REF"], "job_key": os.environ["GITHUB_JOB"],
            "runner_os": os.environ["RUNNER_OS"], "runner_arch": os.environ["RUNNER_ARCH"],
            "image_os": os.environ.get("ImageOS"), "image_version": os.environ.get("ImageVersion")}


def workdir():
    p = Path(os.environ["RUNNER_TEMP"]) / WORK_NAME
    need(p.is_dir() and not p.is_symlink(), "Missing isolated host workspace.")
    return p


def fresh_file_copy(source, target, pin=None):
    need(source.is_file() and not source.is_symlink(), "Missing regular input.")
    before = (source.stat().st_size, file_sha(source), stat.S_IMODE(source.stat().st_mode))
    if pin is not None:
        need(before == (pin["bytes"], pin["sha256"], pin["mode"]), "Source copy binding changed.")
    need(not target.exists() and not target.is_symlink(), "Copy destination is not fresh.")
    for parent in target.parents:
        need(not parent.is_symlink(), "Copy destination has a symlink ancestor.")
    target.parent.mkdir(parents=True, exist_ok=True)
    with source.open("rb") as src, target.open("xb") as dst:
        shutil.copyfileobj(src, dst, 1 << 20)
        dst.flush()
        os.fsync(dst.fileno())
    os.chmod(target, before[2])
    need((source.stat().st_size, file_sha(source), stat.S_IMODE(source.stat().st_mode)) == before
         == (target.stat().st_size, file_sha(target), stat.S_IMODE(target.stat().st_mode)),
         "Copy byte/mode continuity failed.")
    return {"bytes": before[0], "sha256": before[1], "mode": before[2]}


def verify_bundle(root, expected_manifest):
    manifest_path = member(root, "HOST_SOURCE_MANIFEST.json")
    need(file_sha(manifest_path) == expected_manifest, "Unreviewed host source inventory.")
    manifest = json.loads(manifest_path.read_bytes())
    expected = set(manifest["files"]) | {"HOST_SOURCE_MANIFEST.json", "HOST_ACTIVATION.json"}
    observed = {p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file()}
    need(observed == expected, "Unexpected or missing runtime source member.")
    for relative, pin in manifest["files"].items():
        checked(root, dict(pin, path=relative))
    for p in root.rglob("*"):
        need(not p.is_symlink(), "Runtime symlink rejected.")
    return manifest


def context_and_inputs():
    work = workdir()
    context = json.loads(member(work, "CONTEXT.json").read_bytes())
    current = env_context()
    need(all(context[k] == current[k] for k in current), "Actual job context changed.")
    verify_bundle(HERE, context["source_manifest_sha256"])
    inputs = json.loads(member(HERE, "HOST_INPUTS.json").read_bytes())
    need(file_sha(member(HERE, "variant/source_manifest.json")) == inputs["variant_manifest_sha256"],
         "Frozen collector variant identity changed.")
    need(context["ref"] == inputs["owned_ref"], "Wrong owned CI route.")
    return work, context, inputs


def api_file(work, context, relative, name, binary=False):
    need(relative.startswith("repos/" + REPOSITORY + "/actions/"), "Only exact read-only Actions APIs.")
    base = work / ("scratch/api" if binary else "out/api") / name
    command = ["gh", "api", "--method", "GET", relative]
    if relative.startswith(f"repos/{REPOSITORY}/actions/jobs/") and relative.endswith("/logs"):
        command.append("--allow-escape-sequences")
    try:
        receipt = run_once(command, Path(os.environ["GITHUB_WORKSPACE"]), base,
                           "read_only_actions_api", context["bootstrap_sha"], 120,
                           env=os.environ.copy(), lean_limits=False)
    except BaseException:
        if binary and base.exists():
            target = work / "out/failed_binary_transport" / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copytree(base, target)
        raise
    payload = base / "output.log"
    need(payload.is_file(), "Provider returned no payload file.")
    if binary:
        target = work / "out/binary_transport_receipts" / name
        target.mkdir(parents=True, exist_ok=False)
        for filename in ("intent.json", "exit_receipt.json"):
            fresh_file_copy(member(base, filename), target / filename)
        write_json(target / "PAYLOAD_LOCATION.json",
                   {"status": "BINARY_PROVIDER_PAYLOAD_RETAINED_IN_ORIGINAL_PROVIDER_ARTIFACT",
                    "provider_get_path": relative, "sha256": file_sha(payload),
                    "bytes": payload.stat().st_size, "local_scratch_path": str(payload),
                    "included_in_this_diagnostic_directory": False})
    else:
        need(payload.stat().st_size <= (32 << 20), "Oversized metadata/log response.")
    return payload


def api_json(work, context, relative, name):
    return json.loads(api_file(work, context, relative, name).read_bytes())


def safe_zip_members(path, maximum):
    with zipfile.ZipFile(path) as z:
        rows = z.infolist()
        need(len(rows) <= MAX_FILES, "Too many ZIP entries.")
        seen = set()
        total = 0
        for row in rows:
            name = row.filename.rstrip("/")
            p = Path(name)
            need(name and not p.is_absolute() and ".." not in p.parts and "\\" not in name,
                 "Unsafe ZIP path.")
            need(row.filename not in seen, "Duplicate ZIP member.")
            seen.add(row.filename)
            mode = (row.external_attr >> 16) & 0xFFFF
            need(not stat.S_ISLNK(mode), "ZIP symlink rejected.")
            total += row.file_size
        need(total <= maximum, "ZIP exceeds the bounded payload.")
        return rows


def unpack_zip(path, target, maximum):
    rows = safe_zip_members(path, maximum)
    need(shutil.disk_usage(target.parent).free >= sum(r.file_size for r in rows) + (64 << 20),
         "Unchanged 64MiB ZIP extraction headroom failed.")
    target.mkdir(parents=True, exist_ok=False)
    with zipfile.ZipFile(path) as z:
        for row in rows:
            if row.is_dir():
                continue
            out = target / row.filename
            out.parent.mkdir(parents=True, exist_ok=True)
            with z.open(row) as src, out.open("xb") as dst:
                shutil.copyfileobj(src, dst, 1 << 20)
            need(out.stat().st_size == row.file_size, "ZIP member size mismatch.")


def collector_module():
    variant = HERE / "variant"
    manifest = json.loads(member(variant, "source_manifest.json").read_bytes())
    for relative, pin in manifest["files"].items():
        checked(variant, dict(pin, path=relative))
    sys.path.insert(0, str(variant / "runtime"))
    spec = importlib.util.spec_from_file_location(
        "original_full55_collector", variant / "runtime/collect_original_full55.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module, json.loads(member(variant, "AUTHORITY.json").read_bytes())


def original_evidence(work, context, inputs):
    old = inputs["original_full55_artifact"]
    record = api_json(work, context,
        f"repos/{REPOSITORY}/actions/artifacts/{old['id']}", "original_full55_metadata")
    need(record["id"] == old["id"] and record["expired"] is False
         and record["size_in_bytes"] == old["bytes"]
         and record["workflow_run"]["id"] == old["run_id"]
         and record["workflow_run"]["head_sha"] == old["source_commit"],
         "Original artifact unavailable or changed.")
    need(record.get("digest") == "sha256:" + old["sha256"], "Original provider artifact digest differs.")
    path = api_file(work, context,
        f"repos/{REPOSITORY}/actions/artifacts/{old['id']}/zip", "original_full55_archive", True)
    need(path.stat().st_size == old["bytes"] and file_sha(path) == old["sha256"],
         "Original report archive bytes differ.")
    unpack_zip(path, work / "evidence", 8 << 20)
    _, authority = collector_module()
    old_names = {p["path"] for k, p in authority["evidence"].items()
                 if k in ("report", "inputs", "verification_log")}
    actual_names = {p.relative_to(work / "evidence").as_posix()
                    for p in (work / "evidence").rglob("*") if p.is_file()}
    need(actual_names == old_names, "Unexpected original artifact members.")
    fresh_file_copy(member(HERE, "evidence/full55_original_job_159300110002.log"),
                    work / "evidence/full55_original_job_159300110002.log")
    for relative in sorted((HERE / "variant/evidence/candidate").iterdir()):
        fresh_file_copy(relative, work / "evidence/candidate" / relative.name)
    for pin in authority["evidence"].values():
        checked(work / "evidence", pin)
    write_json(work / "out/ORIGINAL_EVIDENCE.json",
               {"status": "EXACT_EXISTING_REPORT_EVIDENCE_ONLY", "artifact": record,
                "original_archive_sha256": file_sha(path),
                "original_job_postprocessor": "FAILED_PRESERVED_SEPARATELY",
                "new_acceptance": False})


def prepare(args):
    context = env_context()
    root = HERE
    manifest = verify_bundle(root, args.manifest_sha256)
    activation_path = member(root, "HOST_ACTIVATION.json")
    need(file_sha(activation_path) == args.activation_sha256, "Unreviewed host readiness bytes.")
    activation = json.loads(activation_path.read_bytes())
    inputs = json.loads(member(root, "HOST_INPUTS.json").read_bytes())
    work = Path(os.environ["RUNNER_TEMP"]) / WORK_NAME
    need(not work.exists() and not work.is_symlink(), "Host workspace is not fresh.")
    work.mkdir()
    (work / "out").mkdir()
    write_json(work / "out/PREPARE_INTENT.json",
               dict(context, status="HOST_PREPARE_INTENT_NO_CACHE_ACCESS",
                    source_manifest_sha256=args.manifest_sha256))
    need(activation["ready"] is True and activation["actual_restore_authorized"] is True
         and isinstance(activation["independent_host_review"], dict),
         "Inactive source-only host; no cache access.")
    review = activation["independent_host_review"]
    need(review["host_source_sha256"] == file_sha(root / "host.py")
         and review["source_manifest_sha256"] == args.manifest_sha256
         and len(review["sha256"]) == 64 and len(review["commit"]) == 40,
         "Actual host review binding is incomplete.")
    need(context["ref"] == inputs["owned_ref"] and context["job_key"] in ("restore", "authenticate"),
         "Wrong owned branch/job.")
    need(shutil.disk_usage(Path(os.environ["GITHUB_WORKSPACE"])).free >= (64 << 20),
         "Unchanged 64MiB workspace guard failed.")
    context.update(source_manifest_sha256=args.manifest_sha256,
                   activation_sha256=args.activation_sha256)
    write_json(work / "CONTEXT.json", context)
    bundle = work / "bundle"
    bundle.mkdir()
    for relative in sorted(set(manifest["files"]) |
                           {"HOST_SOURCE_MANIFEST.json", "HOST_ACTIVATION.json"}):
        fresh_file_copy(member(root, relative), bundle / relative)
    verify_bundle(bundle, args.manifest_sha256)
    # The fixed report input is authenticated before the official cache action.
    if context["job_key"] == "restore":
        original_evidence(work, context, inputs)
    write_json(work / "out/PREPARE_RESULT.json",
               dict(context, status="READONLY_RUNTIME_PREPARED_NO_CACHE_ACCESS"))


def capture():
    work, context, inputs = context_and_inputs()
    need(context["job_key"] == "restore", "Wrong capture job.")
    collector, authority = collector_module()
    expected_key = authority["candidate_caches"]["full55_observed_main_1b4"]["key"]
    outputs = {
        "action_outcome": os.environ.get("CACHE_ACTION_OUTCOME"),
        "cache_hit": os.environ.get("CACHE_HIT") == "true",
        "cache_hit_raw": os.environ.get("CACHE_HIT"),
        "primary_key": os.environ.get("CACHE_PRIMARY_KEY"),
        "matched_key": os.environ.get("CACHE_MATCHED_KEY")}
    write_json(work / "out/CACHE_OUTPUTS.json", dict(outputs, **context))
    need(outputs["action_outcome"] == "success" and outputs["cache_hit"] is True
         and outputs["primary_key"] == outputs["matched_key"] == expected_key,
         "Actual restore failed, missed, or did not match the exact recorded key.")
    repo = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
    report, original_inputs, _ = collector.validate_report(repo, work / "evidence", authority)
    rows, paths, ledger_bytes = collector.validate_closure(repo, report, original_inputs, authority)
    audit_path = member(HERE, "provenance/ORIGINAL_SOURCE_CLOSURE.json")
    need(file_sha(audit_path) == inputs["original_closure_sha256"], "Pinned 11-module inventory changed.")
    audit = json.loads(audit_path.read_bytes())
    expected = {row["module"]: row for row in audit["modules"]}
    need(len(expected) == 11 and set(rows) == set(expected)
         and audit["unresolved_P196_imports"] == [], "Unexpected original import closure.")
    for module, row in rows.items():
        pin = expected[module]
        need(row["source_sha256"] == pin["sha256"] and row["imports"] == pin["imports"]
             and row["official_replay_key"] == pin["accepted_module_key"]
             and member(repo, row["source"]).stat().st_size == pin["bytes"],
             "Original source-closure authority differs: " + module)
    paths.update(authority["tools"])
    paths.update(("lean/lean-toolchain", "lean/lakefile.toml", "lean/lake-manifest.json"))
    plan = []
    for relative in sorted(paths):
        plan.append((member(repo, relative), "original/" + relative,
                     collector.observed_file(repo, relative)))
    for original in sorted((work / "evidence").rglob("*")):
        if original.is_file():
            relative = original.relative_to(work / "evidence").as_posix()
            plan.append((original, "evidence/" + relative,
                         collector.observed_file(work / "evidence", relative)))
    need(len(plan) <= MAX_FILES, "Raw closure file limit exceeded.")
    total = sum(pin["bytes"] for _, _, pin in plan)
    need(total <= MAX_RAW_BYTES, "Raw closure exceeds 2GiB; no full-cache export is allowed.")
    need(shutil.disk_usage(repo).free >= (64 << 20)
         and shutil.disk_usage(work).free >= 2 * total + (64 << 20),
         "Unchanged 64MiB copy headroom failed.")
    snapshot = work / "scratch/raw_snapshot"
    snapshot.mkdir(parents=True)
    copied = []
    for original, relative, pin in plan:
        fresh_file_copy(original, snapshot / relative, pin)
        copied.append(dict(pin, path=relative))
    need(member(snapshot / "original", "lean/.lake/kernel-replay-ok.json").read_bytes() == ledger_bytes,
         "Unaccepted copied ledger differs.")
    for module, row in rows.items():
        need(collector.replay_key(snapshot / "original", module, authority["toolchain"])
             == row["official_replay_key"], "Unaccepted copied object/trace differs.")
    archive = work / "out/UNACCEPTED_RAW_CANDIDATE.tar"
    with tarfile.open(archive, "w") as tar:
        for row in copied:
            tar.add(snapshot / row["path"], arcname=row["path"], recursive=False)
    manifest = {
        "schema": "p196-unaccepted-raw-original-cache-candidate-v1",
        "status": "UNACCEPTED_RAW_CANDIDATE_NOT_AN_ACCEPTANCE_EXPORT",
        "context": context, "cache_outputs": outputs,
        "original_source_commit": authority["source_commit"],
        "variant_manifest_sha256": inputs["variant_manifest_sha256"],
        "requested_roots": sorted(authority["roots"]),
        "closure_modules": sorted(rows), "files": copied, "total_bytes": total,
        "tar_sha256": file_sha(archive), "tar_bytes": archive.stat().st_size,
        "completed_restore_log_authenticated": False,
        "current_acceptance": False, "ledger_entries_created_or_modified": False,
        "new_build": False, "new_replay": False, "new_native_query": False}
    write_json(work / "out/UNACCEPTED_RAW_MANIFEST.json", manifest)
    write_json(work / "out/CAPTURE_RESULT.json",
               {"status": manifest["status"], "native_or_proof_execution": False,
                "manifest_sha256": file_sha(work / "out/UNACCEPTED_RAW_MANIFEST.json")})


def extract_snapshot(archive, manifest, target):
    need(archive.stat().st_size == manifest["tar_bytes"]
         and file_sha(archive) == manifest["tar_sha256"], "Raw TAR bytes changed.")
    rows = {row["path"]: row for row in manifest["files"]}
    need(len(rows) == len(manifest["files"]) <= MAX_FILES
         and sum(row["bytes"] for row in rows.values()) == manifest["total_bytes"]
         <= MAX_RAW_BYTES, "Raw file inventory/limit mismatch.")
    need(shutil.disk_usage(target.parent).free >= manifest["total_bytes"] + (64 << 20),
         "Unchanged 64MiB TAR extraction headroom failed.")
    target.mkdir(parents=True, exist_ok=False)
    with tarfile.open(archive, "r:") as tar:
        members = tar.getmembers()
        need(len(members) == len(rows) and {m.name for m in members} == set(rows),
             "Raw TAR has missing, duplicate, or extra members.")
        for info in members:
            p = Path(info.name)
            need(info.isfile() and not p.is_absolute() and ".." not in p.parts
                 and "\\" not in info.name, "Unsafe raw TAR member.")
            pin = rows[info.name]
            need(info.size == pin["bytes"] and stat.S_IMODE(info.mode) == pin["mode"],
                 "Raw TAR size/mode mismatch.")
            out = target / info.name
            out.parent.mkdir(parents=True, exist_ok=True)
            with tar.extractfile(info) as src, out.open("xb") as dst:
                shutil.copyfileobj(src, dst, 1 << 20)
            os.chmod(out, pin["mode"])
            need(file_sha(out) == pin["sha256"], "Raw TAR content mismatch.")
    return rows


def authenticate():
    work, context, inputs = context_and_inputs()
    need(context["job_key"] == "authenticate", "Wrong authentication job.")
    collector, authority = collector_module()
    run_id = context["run_id"]
    run = api_json(work, context, f"repos/{REPOSITORY}/actions/runs/{run_id}", "actual_run")
    need(run["id"] == run_id and run["run_attempt"] == 1 and run["event"] == "push"
         and run["head_sha"] == context["bootstrap_sha"]
         and "refs/heads/" + run["head_branch"] == context["ref"],
         "Actual run source/attempt differs.")
    jobs = api_json(work, context,
        f"repos/{REPOSITORY}/actions/runs/{run_id}/attempts/1/jobs?per_page=100", "completed_jobs")
    matches = [j for j in jobs["jobs"] if j["name"] == inputs["restore_job_name"]]
    need(len(matches) == 1, "Restore job identity is ambiguous.")
    job_id = matches[0]["id"]
    job_path = api_file(work, context, f"repos/{REPOSITORY}/actions/jobs/{job_id}", "restore_job_record")
    job = json.loads(job_path.read_bytes())
    need(job["run_id"] == run_id and job["status"] == "completed",
         "The restore job has not completed.")
    log_path = api_file(work, context,
        f"repos/{REPOSITORY}/actions/jobs/{job_id}/logs", "completed_restore_job_log")
    write_json(work / "out/COMPLETED_RESTORE_OBSERVATION.json",
               {"job_id": job_id, "run_id": run_id, "conclusion": job["conclusion"],
                "job_record_sha256": file_sha(job_path), "raw_log_sha256": file_sha(log_path)})
    need(job["conclusion"] == "success", "Restore/capture job failed; complete diagnostics retained.")
    steps = [s for s in job["steps"] if s["name"] == inputs["cache_step_name"]]
    need(len(steps) == 1 and steps[0]["status"] == "completed"
         and steps[0]["conclusion"] == "success", "Actual cache step did not succeed.")
    artifacts = api_json(work, context,
        f"repos/{REPOSITORY}/actions/runs/{run_id}/artifacts?per_page=100", "raw_artifact_inventory")
    name = inputs["raw_artifact_prefix"] + str(run_id) + "-1"
    candidates = [a for a in artifacts["artifacts"] if a["name"] == name]
    need(len(candidates) == 1, "Raw candidate artifact is missing or ambiguous.")
    artifact = candidates[0]
    need(artifact["expired"] is False and artifact["workflow_run"]["id"] == run_id
         and artifact["workflow_run"]["head_sha"] == context["bootstrap_sha"],
         "Raw artifact is not from the reviewed restore run.")
    need(artifact["size_in_bytes"] <= MAX_RAW_BYTES + (128 << 20),
         "Raw artifact transport exceeds bound.")
    zip_path = api_file(work, context,
        f"repos/{REPOSITORY}/actions/artifacts/{artifact['id']}/zip", "raw_candidate_archive", True)
    need(zip_path.stat().st_size == artifact["size_in_bytes"]
         and artifact.get("digest") == "sha256:" + file_sha(zip_path),
         "Provider raw artifact digest/size mismatch.")
    downloaded = work / "scratch/downloaded_raw_artifact"
    unpack_zip(zip_path, downloaded, MAX_RAW_BYTES + (128 << 20))
    manifest_path = member(downloaded, "UNACCEPTED_RAW_MANIFEST.json")
    manifest = json.loads(manifest_path.read_bytes())
    need(manifest["status"] == "UNACCEPTED_RAW_CANDIDATE_NOT_AN_ACCEPTANCE_EXPORT"
         and manifest["completed_restore_log_authenticated"] is False
         and manifest["current_acceptance"] is False, "Preliminary bytes were mislabelled accepted.")
    old_context = manifest["context"]
    need(all(old_context[k] == context[k] for k in
             ("repository", "run_id", "attempt", "bootstrap_sha", "ref", "source_manifest_sha256"))
         and old_context["job_key"] == "restore", "Raw candidate host provenance mismatch.")
    need(manifest["variant_manifest_sha256"] == inputs["variant_manifest_sha256"]
         and manifest["original_source_commit"] == authority["source_commit"]
         and manifest["requested_roots"] == sorted(authority["roots"]),
         "Raw candidate source/scope mismatch.")
    outputs = manifest["cache_outputs"]
    key = authority["candidate_caches"]["full55_observed_main_1b4"]["key"]
    need(outputs["action_outcome"] == "success" and outputs["cache_hit"] is True
         and outputs["primary_key"] == outputs["matched_key"] == key,
         "Preliminary action outputs do not prove an exact hit.")
    need(("Cache restored from key: " + key).encode() in log_path.read_bytes(),
         "Completed provider log does not record the exact cache restore.")
    snapshot = work / "scratch/raw_snapshot"
    rows = extract_snapshot(member(downloaded, "UNACCEPTED_RAW_CANDIDATE.tar"), manifest, snapshot)
    repo = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
    need(shutil.disk_usage(repo).free >= manifest["total_bytes"] + (64 << 20),
         "Unchanged 64MiB restore headroom failed.")
    for relative, pin in rows.items():
        source = member(snapshot, relative)
        if relative.startswith("original/"):
            old_relative = relative[len("original/"):]
            if old_relative.startswith("lean/.lake/"):
                fresh_file_copy(source, repo / old_relative, pin)
            else:
                target = member(repo, old_relative)
                need((target.stat().st_size, file_sha(target), stat.S_IMODE(target.stat().st_mode))
                     == (pin["bytes"], pin["sha256"], pin["mode"]),
                     "Checkout source/tool bytes differ from raw snapshot.")
    evidence = work / "complete_evidence"
    evidence.mkdir()
    for original in sorted((snapshot / "evidence").rglob("*")):
        if original.is_file():
            fresh_file_copy(original, evidence / original.relative_to(snapshot / "evidence"))
    fresh_file_copy(log_path, evidence / "restore_action/completed_job.log")
    fresh_file_copy(job_path, evidence / "restore_action/completed_job.json")
    observation = {
        "schema": "p196-exact-cache-restore-observation-v1", "repository": REPOSITORY,
        "action_commit": authority["original_cache_action_commit"], "path": "lean/.lake",
        "primary_key": outputs["primary_key"], "matched_key": outputs["matched_key"],
        "cache_hit": outputs["cache_hit"], "action_outcome": steps[0]["conclusion"],
        "restore_keys": [], "lookup_only": False, "enable_cross_os_archive": False,
        "cache_save_performed": False, "ref_recreated": False,
        "actual_run_id": run_id, "actual_job_id": job_id, "actual_attempt": 1,
        "legitimate_ref": context["ref"], "bootstrap_sha": context["bootstrap_sha"],
        "actual_cache_version": None, "provider_raw_artifact": artifact,
        "pinned_workflow_source_manifest_sha256": context["source_manifest_sha256"],
        "raw_job_log": {"path": "restore_action/completed_job.log", "sha256": file_sha(log_path),
                        "bytes": log_path.stat().st_size},
        "action_step_record": {"path": "restore_action/completed_job.json",
                              "sha256": file_sha(job_path), "bytes": job_path.stat().st_size}}
    write_json(evidence / "CACHE_RESTORE.json", observation)
    activation = json.loads(member(HERE, "variant/activation.DRAFT.json").read_bytes())
    activation.update(ready=True, reviewed_host_bootstrap_sha=context["bootstrap_sha"],
                      reviewed_legitimate_ref=context["ref"],
                      actual_restore_receipt={"path": "CACHE_RESTORE.json",
                          "sha256": file_sha(evidence / "CACHE_RESTORE.json"),
                          "bytes": (evidence / "CACHE_RESTORE.json").stat().st_size})
    activation_path = work / "out/ACTUAL_RECOVERY_INPUTS.json"
    write_json(activation_path, activation)
    final = work / "out/original_full55_carrier"
    need(not final.exists(), "Collector output is not fresh.")
    # Invoke the exact reviewed CLI, including its original intent/failure guards.
    run_once([sys.executable, str(HERE / "variant/runtime/collect_original_full55.py"),
              "--repo", str(repo), "--evidence", str(evidence), "--out", str(final),
              "--activation", str(activation_path),
              "--activation-sha256", file_sha(activation_path)],
             repo, work / "out/collector_process", "unchanged_original_full55_collector",
             context["bootstrap_sha"], 300, env=os.environ.copy(), lean_limits=False)
    write_json(work / "out/HOST_RESULT.json",
        {"status": "ORIGINAL_FULL55_CARRIER_RECOVERED_NOT_CURRENT_EXPORT",
         "actual_restore_job_id": job_id, "raw_artifact": artifact,
         "collector_result_sha256": file_sha(final / "RESULT.json"),
         "current_acceptance": False, "current_export_merge_authorized": False,
         "new_build": False, "new_replay": False, "new_native_query": False})


def invoke_child(operation):
    work, context, _ = context_and_inputs()
    need(operation in ("capture", "authenticate"), "Invalid host operation.")
    return run_once([sys.executable, str(HERE / "host.py"), operation + "-child"],
                    Path(os.environ["GITHUB_WORKSPACE"]), work / "out" / (operation + "_process"),
                    operation + "_historical_cache_only", context["bootstrap_sha"], 600,
                    env=os.environ.copy(), lean_limits=False)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=("prepare", "capture", "authenticate",
                                    "capture-child", "authenticate-child"))
    ap.add_argument("--manifest-sha256")
    ap.add_argument("--activation-sha256")
    args = ap.parse_args()
    try:
        if args.mode == "prepare":
            prepare(args)
        elif args.mode.endswith("-child"):
            resource.setrlimit(resource.RLIMIT_AS, (2 << 30, 2 << 30))
            allowed = os.sched_getaffinity(0)
            os.sched_setaffinity(0, {min(allowed)})
            if args.mode == "capture-child":
                capture()
            else:
                authenticate()
        else:
            invoke_child(args.mode)
    except BaseException as error:
        work = Path(os.environ.get("RUNNER_TEMP", "/tmp")) / WORK_NAME
        if (work / "out").is_dir():
            path = work / "out" / ("FAILURE_" + args.mode + ".json")
            if not path.exists():
                write_json(path, {"status": "ACTUAL_HOST_FAILURE_NO_CURRENT_ACCEPTANCE",
                    "mode": args.mode, "error_type": type(error).__name__, "message": str(error),
                    "traceback": traceback.format_exc(), "automatic_retry": False,
                    "partial_outputs_are_not_acceptance": True})
        raise


if __name__ == "__main__":
    main()

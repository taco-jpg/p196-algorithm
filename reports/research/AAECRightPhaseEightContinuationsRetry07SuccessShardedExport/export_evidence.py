#!/usr/bin/env python3
"""Read-only transport of one immutable hosted artifact. Never runs proof code."""
from __future__ import annotations
import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import resource
import signal
import stat
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPOSITORY = "taco-jpg/p196-algorithm"
EXPORT_BRANCH = "research/aaec-right-phase-eight-continuations-retry07-success-sharded-export-01"
SOURCE_RUN = 51829888569
SOURCE_HEAD = "9bff8893f8dacc0be0266cdac3205e70a7d5cf51"
SOURCE_BRANCH = "research/aaec-right-phase-eight-continuations-native-01"
SOURCE_WORKFLOW = ".github/workflows/research-aaec-right-phase-eight-continuations.yml"
EXPORT_WORKFLOW = ".github/workflows/research-aaec-right-phase-eight-continuations-retry07-success-sharded-export.yml"
EXPORT_CONFIG = "reports/research/AAECRightPhaseEightContinuationsRetry07SuccessShardedExport/export_manifest.json"
PROJECT = "UniformCapRightPhaseEightContinuations"
API_ROOT = "https://api.github.com/repos/" + REPOSITORY
MEMORY = 512 * 1024**2
CPU_SECONDS = 120
WALL_SECONDS = 300
MAX_ZIP = 64 * 1024**2
MAX_MEMBERS = 4096
MAX_EXPANDED = 256 * 1024**2
MAX_FILE = 32 * 1024**2
MAX_SELECTED = 12 * 1024**2
MAX_ENCODED = 16 * 1024**2
CHUNK = 4096
SHARD_COUNT = 4
COHORT_COUNT = 2
MAX_SHARD_LOG = 5 * 1024**2
TOKEN = None

class StopExport(Exception):
    pass

def require(ok, code):
    if not ok:
        raise StopExport(code)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def encoded_json(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode("utf-8")

def emit(value):
    # Only caller-selected metadata or base64 artifact bytes reach stdout.
    print("AAEC_EVIDENCE_V1 " + json.dumps(value, sort_keys=True, separators=(",", ":")), flush=True)

def safe_relative(name):
    require(isinstance(name, str) and name not in ("", ".", "..") and "\\" not in name
            and all(ord(c) >= 32 for c in name),
            "UNSAFE_MEMBER_NAME")
    p = PurePosixPath(name)
    require(not p.is_absolute() and ".." not in p.parts and "." not in p.parts
            and p.as_posix() == name, "NONCANONICAL_MEMBER_NAME")
    return name

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def api_response(suffix):
    require(re.fullmatch(r"/actions/(?:runs/[0-9]+|artifacts/[0-9]+|artifacts/[0-9]+/zip)",
                         suffix) is not None, "API_PATH_NOT_ALLOWED")
    req = urllib.request.Request(API_ROOT + suffix, method="GET", headers={
        "Authorization": "Bearer " + TOKEN,
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "p196-read-only-evidence-export"
    })
    return urllib.request.build_opener(NoRedirect).open(req, timeout=45)

def api_json(suffix):
    with api_response(suffix) as response:
        require(response.status == 200, "API_STATUS")
        raw = response.read(2 * 1024**2 + 1)
    require(len(raw) <= 2 * 1024**2, "API_JSON_TOO_LARGE")
    return json.loads(raw)

def source_run_matches(row, spec):
    return (row.get("id") == SOURCE_RUN and row.get("head_sha") == SOURCE_HEAD
            and row.get("head_branch") == SOURCE_BRANCH
            and row.get("path") == SOURCE_WORKFLOW
            and row.get("event") == "push"
            and row.get("run_attempt") == spec["attempt"]
            and row.get("workflow_id") == spec["workflow_id"]
            and row.get("repository", {}).get("full_name") == REPOSITORY
            and row.get("repository", {}).get("id") == spec["repository_id"]
            and row.get("status") == "completed"
            and row.get("conclusion") == spec["conclusion"])

def artifact_matches(row, spec):
    return (row.get("id") == spec["id"] and row.get("name") == spec["name"]
            and row.get("size_in_bytes") == spec["bytes"]
            and row.get("digest") == "sha256:" + spec["sha256"]
            and row.get("expired") is False
            and row.get("workflow_run", {}).get("id") == SOURCE_RUN
            and row.get("workflow_run", {}).get("head_sha") == SOURCE_HEAD
            and row.get("workflow_run", {}).get("head_branch") == SOURCE_BRANCH)

def download_exact(spec, destination):
    require(0 < spec["bytes"] <= MAX_ZIP, "ZIP_SIZE_BOUND")
    response = None
    try:
        response = api_response("/actions/artifacts/" + str(spec["id"]) + "/zip")
    except urllib.error.HTTPError as exc:
        require(exc.code in (301, 302, 303, 307, 308), "ARTIFACT_REDIRECT_STATUS")
        location = exc.headers.get("Location", "")
        target = urllib.parse.urlsplit(location)
        host = (target.hostname or "").lower()
        require(target.scheme == "https" and target.username is None
                and target.password is None and target.port in (None, 443)
                and (host.endswith(".blob.core.windows.net")
                     or host.endswith(".githubusercontent.com")
                     or host.endswith(".amazonaws.com")),
                "ARTIFACT_STORAGE_ORIGIN")
        # The second request deliberately has no Authorization header.
        request = urllib.request.Request(location, method="GET",
                    headers={"User-Agent": "p196-read-only-evidence-export"})
        response = urllib.request.build_opener(NoRedirect).open(request, timeout=90)
    count = 0
    h = hashlib.sha256()
    with response, destination.open("xb") as stream:
        require(response.status == 200, "ARTIFACT_DOWNLOAD_STATUS")
        while True:
            block = response.read(min(1024**2, spec["bytes"] + 1 - count))
            if not block:
                break
            count += len(block)
            require(count <= spec["bytes"], "ARTIFACT_DOWNLOAD_OVERSIZE")
            stream.write(block)
            h.update(block)
        stream.flush()
        os.fsync(stream.fileno())
    require(count == spec["bytes"] and h.hexdigest() == spec["sha256"],
            "ARTIFACT_ZIP_IDENTITY")
    return {"bytes": count, "sha256": h.hexdigest()}

def json_member(zf, inventory, name):
    require(name in inventory, "REQUIRED_JSON_MEMBER_ABSENT")
    raw = zf.read(inventory[name])
    require(len(raw) == inventory[name].file_size, "JSON_MEMBER_LENGTH")
    return json.loads(raw), raw

def inventory_zip(zf):
    rows = zf.infolist()
    require(len(rows) <= MAX_MEMBERS, "ZIP_MEMBER_COUNT")
    inventory = {}
    seen = set()
    expanded = 0
    for row in rows:
        name = row.filename
        checked = name[:-1] if row.is_dir() and name.endswith("/") else name
        safe_relative(checked)
        require(checked not in seen, "DUPLICATE_ZIP_MEMBER")
        seen.add(checked)
        mode = row.external_attr >> 16
        require(not stat.S_ISLNK(mode) and not (row.flag_bits & 1), "ZIP_LINK_OR_ENCRYPTION")
        if row.is_dir():
            continue
        require(0 <= row.file_size <= MAX_FILE, "ZIP_MEMBER_SIZE")
        require(row.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                "ZIP_COMPRESSION_METHOD")
        expanded += row.file_size
        require(expanded <= MAX_EXPANDED, "ZIP_EXPANSION_BOUND")
        inventory[name] = row
    return inventory

def read_selected(zf, inventory, prefix, index, config):
    files = index.get("files")
    require(isinstance(files, dict) and index.get("input_commit") == SOURCE_HEAD,
            "ARTIFACT_INDEX_SCOPE")
    for name, row in files.items():
        safe_relative(name)
        require(isinstance(row, dict) and re.fullmatch(r"[0-9a-f]{64}", row.get("sha256", ""))
                and type(row.get("bytes")) is int and 0 <= row["bytes"] <= MAX_FILE,
                "ARTIFACT_INDEX_RECORD")
    unindexed_inputs = config["unindexed_input_members"]
    exact_unindexed = {
        "input/reports/research/AAECRightPhaseEightContinuationsHosted/history/attempt01/ARTIFACT_INDEX.json": {
            "sha256": "44fadd93ad595afe3c79d71496d62469a077f2007e215b64cacd6fce5c3d04b7", "bytes": 20442
        }
    }
    require(config["all_unindexed_input_members"] == exact_unindexed
            and unindexed_inputs == {
                name: pin for name, pin in exact_unindexed.items()
                if name in config["selected_members"]
            }, "UNINDEXED_INPUT_SCOPE")
    for relative, expected in unindexed_inputs.items():
        require(relative in config["required_members"]
                and config["input_pins"].get(relative) == expected
                and relative not in files,
                "UNINDEXED_INPUT_SOURCE_PIN_OR_INDEX:" + relative)
    selected = {}
    missing = []
    total = 0
    for relative in config["selected_members"]:
        safe_relative(relative)
        name = prefix + relative
        if name not in inventory:
            missing.append(relative)
            continue
        raw = zf.read(inventory[name])
        total += len(raw)
        require(total <= MAX_SELECTED, "SELECTED_BYTES_BOUND")
        require(len(raw) == inventory[name].file_size, "SELECTED_MEMBER_LENGTH")
        if relative != "ARTIFACT_INDEX.json":
            expected = (unindexed_inputs[relative] if relative in unindexed_inputs
                        else files.get(relative))
            if relative in unindexed_inputs:
                require(stat.S_ISREG(inventory[name].external_attr >> 16),
                        "UNINDEXED_INPUT_NOT_REGULAR:" + relative)
            require(expected is not None and len(raw) == expected["bytes"]
                    and digest(raw) == expected["sha256"], "INDEX_MEMBER_IDENTITY:" + relative)
        selected[relative] = raw
    require(set(config["required_members"]) <= set(selected), "REQUIRED_MEMBER_ABSENT")
    for relative, expected in config["input_pins"].items():
        require(relative in selected, "INPUT_COPY_ABSENT")
        raw = selected[relative]
        require(len(raw) == expected["bytes"] and digest(raw) == expected["sha256"],
                "INPUT_COPY_IDENTITY")
    preflight = json.loads(selected["SOURCE_PREFLIGHT.json"])
    require(preflight.get("status") == "PASS" and preflight.get("input_commit") == SOURCE_HEAD
            and preflight.get("manifest_sha256") == config["source_manifest_sha256"]
            and preflight.get("helper_sha256") == config["source_helper_sha256"]
            and preflight.get("workflow_sha256") == config["source_workflow_sha256"]
            and sorted(preflight.get("input_paths", [])) ==
                sorted(name[len("input/"):] for name in config["all_input_pins"]),
            "SOURCE_PREFLIGHT_BINDING")
    return selected, missing, total

def observed_proof_status(selected, config):
    def read(name):
        return json.loads(selected[name])
    report = read("verification_report.json")
    binding = read("ACCEPTANCE_BINDING.json")
    output = read("OUTPUT_STATUS.json")
    receipt = read("canonical_verify/receipt.json")
    replay = report.get("phases", {}).get("kernel_replay", {})
    require(receipt.get("native_returncode") == 0
            and report.get("status") == "passed"
            and report.get("phases", {}).get("build", {}).get("status") == "passed",
            "ORIGINAL_BUILD_SUCCESS_BINDING")
    require(binding.get("status") == "PASS"
            and binding.get("input_commit") == SOURCE_HEAD
            and binding.get("baseline_commit") == config["original_proof_contract"]["baseline_commit"]
            and binding.get("fresh_replays") == 9
            and binding.get("accepted_unchanged_replays") == 0
            and output.get("status") == "ACCEPTED_BY_BOUND_CANONICAL_GATE",
            "ORIGINAL_SUCCESS_STATUS")
    require(binding.get("raw_report_sha256") == digest(selected["verification_report.json"])
            and binding.get("native_receipt_sha256") == digest(selected["canonical_verify/receipt.json"]),
            "ORIGINAL_RAW_CORRESPONDENCE")
    require(output.get("files") == config["observed_target_outputs"], "ORIGINAL_TARGET_OUTPUT_SET")
    modules = config["original_proof_contract"]["modules"]
    require(len(modules) == 9 and len(set(modules)) == 9
            and binding.get("modules") == modules
            and report.get("requested_build_modules") == modules
            and set(binding.get("module_bindings", {})) == set(modules)
            and replay.get("requested_replay_count") == 9
            and replay.get("accepted_unchanged_count") == 0,
            "NINE_ORIGINAL_MODULE_BINDINGS")
    expected_paths = set()
    module_observations = {}
    for module in modules:
        row = binding["module_bindings"][module]
        require(row.get("source_sha256") == config["original_proof_contract"]["source_sha256"][module]
                and row.get("exported_replay_key_matches") is True,
                "ORIGINAL_MODULE_SOURCE")
        base = "native_output/" + module.rsplit(".", 1)[1]
        for suffix in (".olean", ".trace", ".ilean"):
            name = base + suffix
            expected_paths.add(name)
            require(name in config["observed_target_outputs"], "ALL_TARGET_TRIPLES_PINNED")
            if config["cohort_id"] == "outputs":
                expected = config["observed_target_outputs"][name]
                require(name in selected and len(selected[name]) == expected["bytes"]
                        and digest(selected[name]) == expected["sha256"], "ORIGINAL_TARGET_BYTES")
            else:
                require(name not in selected, "TARGET_ASSIGNED_TO_OTHER_COHORT")
        recomputed = None
        if config["cohort_id"] == "outputs":
            object_raw = selected[base + ".olean"]
            trace_raw = selected[base + ".trace"]
            key = hashlib.sha256(config["original_proof_contract"]["toolchain"].encode("utf-8"))
            key.update(object_raw)
            key.update(trace_raw)
            recomputed = key.hexdigest()
            require(row.get("object_sha256") == digest(object_raw)
                    and row.get("trace_sha256") == digest(trace_raw)
                    and row.get("replay_key") == recomputed
                    and replay.get("accepted_module_keys", {}).get(module) == recomputed,
                    "ORIGINAL_OBJECT_CORRESPONDENCE")
        module_observations[module] = {
            "original_binding": row,
            "recomputed_exported_replay_key": recomputed,
            "output_bytes_checked_in_this_cohort": config["cohort_id"] == "outputs",
            "official_replay_or_acceptance_inferred": False
        }
    require(set(config["observed_target_outputs"]) == expected_paths
            and config["expected_absent_target_members"] == [],
            "EXACT_COMPLETE_TARGET_SET")
    return {
        "proof_acceptance_claimed_here": False,
        "original_report_status": report.get("status"),
        "original_build_status": report.get("phases", {}).get("build"),
        "original_binding_status": binding.get("status"),
        "original_output_status": output.get("status"),
        "original_native_receipt_status": receipt.get("status"),
        "original_native_returncode": receipt.get("native_returncode"),
        "fresh_replay_count": binding.get("fresh_replays"),
        "accepted_unchanged_replay_count": binding.get("accepted_unchanged_replays"),
        "cohort_id": config["cohort_id"],
        "both_cohorts_required_before_complete_intake": True,
        "module_observations": module_observations,
        "unchanged_required_contract": config["original_proof_contract"],
        "raw_original_files_exported_without_edits": True
    }

def main():
    global TOKEN
    require(len(sys.argv) == 4 and sys.argv[1] == EXPORT_CONFIG, "EXPECTED_MANIFEST_ARGUMENT")
    require(sys.argv[2] in ("0", "1"), "COHORT_ARGUMENT")
    require(sys.argv[3] in ("0", "1", "2", "3"), "SHARD_ARGUMENT")
    cohort_index = int(sys.argv[2])
    shard = int(sys.argv[3])
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
            and os.environ.get("GITHUB_EVENT_NAME") == "push"
            and os.environ.get("GITHUB_REF_NAME") == EXPORT_BRANCH, "EXPORT_LIFECYCLE")
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))
    resource.setrlimit(resource.RLIMIT_CPU, (CPU_SECONDS, CPU_SECONDS))
    resource.setrlimit(resource.RLIMIT_FSIZE, (MAX_ZIP, MAX_ZIP))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    signal.signal(signal.SIGALRM, lambda signum, frame: (_ for _ in ()).throw(StopExport("EXPORT_WALL_LIMIT")))
    signal.alarm(WALL_SECONDS)
    start = time.monotonic()
    config_raw = Path(sys.argv[1]).read_bytes()
    require(digest(config_raw) == os.environ.get("EXPECTED_EXPORT_MANIFEST_SHA256"),
            "EXPORT_MANIFEST_IDENTITY")
    config = json.loads(config_raw)
    require(config.get("schema") == "p196.focused_nine.retry07_success.direct_sharded.read_only_artifact_export.v1"
            and config.get("status") == "READY_FOR_REVIEWED_ACTIVATION", "EXPORT_NOT_FROZEN")
    require(config["cohort_contract"] == {
        "cohort_count": COHORT_COUNT, "cohort_ids": ["inputs", "outputs"],
        "all_cohorts_required": True, "shards_per_cohort": SHARD_COUNT,
        "total_jobs": COHORT_COUNT * SHARD_COUNT, "max_parallel_jobs": 1,
        "complete_input_copy_count": 90, "complete_target_output_count": 27,
        "per_cohort_limits_unchanged": True
    }, "COHORT_CONTRACT")
    require(len(config["cohorts"]) == COHORT_COUNT, "COHORT_COUNT")
    cohort = config["cohorts"][cohort_index]
    require(cohort["cohort_index"] == cohort_index
            and cohort["cohort_id"] == config["cohort_contract"]["cohort_ids"][cohort_index]
            and set(cohort) == {"cohort_index", "cohort_id", "selected_members",
                "required_members", "input_pins", "unindexed_input_members",
                "observed_evidence_pins"}, "COHORT_SCOPE")
    require(len(config["all_input_pins"]) == 90
            and set(cohort["input_pins"]) ==
                (set(config["all_input_pins"]) if cohort_index == 0 else set())
            and all(pin == config["all_input_pins"][name]
                    for name, pin in cohort["input_pins"].items())
            and cohort["selected_members"] == cohort["required_members"],
            "COHORT_EXACT_MANDATORY_INPUT_SELECTION")
    config = dict(config, **cohort)
    require(config["delivery_contract"] == {
        "shard_count": SHARD_COUNT,
        "max_parallel_jobs": 1,
        "partition": "global_frame_ordinal_modulo_shard_count",
        "all_shards_required": True,
        "every_original_frame_exactly_once": True,
        "per_shard_console_bytes_max": MAX_SHARD_LOG,
        "global_frame_count_max": 8192
    }, "DELIVERY_CONTRACT")
    own_sha = digest(Path(__file__).read_bytes())
    require(own_sha == config["exporter_sha256"] == os.environ.get("EXPECTED_EXPORTER_SHA256"),
            "EXPORTER_IDENTITY")
    workflow = Path(EXPORT_WORKFLOW).read_text()
    for value, token in ((digest(config_raw), "@EXPORT_MANIFEST_SHA256@"),
                         (own_sha, "@EXPORTER_SHA256@")):
        require(workflow.count(value) == 1, "EXPORT_WORKFLOW_CONTROL_COUNT")
        workflow = workflow.replace(value, token)
    require(digest(workflow.encode("utf-8")) == config["workflow_template_sha256"],
            "EXPORT_WORKFLOW_IDENTITY")
    spec = config["source_run"]
    require(spec["id"] == SOURCE_RUN and spec["head_sha"] == SOURCE_HEAD
            and spec["attempt"] == 1 and spec["conclusion"] in
                ("success", "failure", "cancelled", "timed_out"),
            "FROZEN_RUN_SCOPE")
    artifact = config["artifact"]
    require(type(artifact["id"]) is int and artifact["id"] > 0
            and type(artifact["bytes"]) is int
            and re.fullmatch(r"[0-9a-f]{64}", artifact["sha256"]) is not None
            and artifact["name"] == "aaec-right-phase-eight-continuations-51829888569-1", "FROZEN_ARTIFACT_SCOPE")
    require(len(config["selected_members"]) == len(set(config["selected_members"]))
            and len(config["selected_members"]) + len(config["external_members"]) <= 128,
            "SELECTION_INVENTORY")
    TOKEN = os.environ.pop("GH_TOKEN", None)
    require(isinstance(TOKEN, str) and len(TOKEN) > 0, "READ_TOKEN_ABSENT")
    run_before = api_json("/actions/runs/" + str(SOURCE_RUN))
    require(source_run_matches(run_before, spec), "SOURCE_RUN_BINDING")
    artifact_before = api_json("/actions/artifacts/" + str(artifact["id"]))
    require(artifact_matches(artifact_before, artifact), "SOURCE_ARTIFACT_BINDING")
    output = Path(os.environ["RUNNER_TEMP"]) / ("aaec-phase-eight-continuations-retry07-success-evidence-export-" + str(cohort_index))
    output.mkdir(parents=True, exist_ok=False)
    archive_path = output / "source_artifact.zip"
    archive_identity = download_exact(artifact, archive_path)
    with zipfile.ZipFile(archive_path) as zf:
        inventory = inventory_zip(zf)
        prefix = "aaec-right-phase-eight-continuations/run_51829888569_attempt_1/"
        require(config["artifact_output_prefix"] == prefix
                and prefix + "ARTIFACT_INDEX.json" in inventory, "ARTIFACT_ROOT_BINDING")
        index, index_raw = json_member(zf, inventory, prefix + "ARTIFACT_INDEX.json")
        require(digest(index_raw) == config["observed_artifact_index_sha256"]
                and len(index.get("files", {})) == config["observed_artifact_index_file_count"],
                "ORIGINAL_CONSOLE_INDEX_BINDING")
        selected, missing, total = read_selected(zf, inventory, prefix, index, config)
        external = config["external_members"]
        require(set(external) == {"aaec-right-phase-eight-continuations-setup/CHECKER_SETUP.json"},
                "EXTERNAL_SELECTION_SCOPE")
        for name, expected in external.items():
            safe_relative(name)
            require(name in inventory and name not in selected, "EXTERNAL_MEMBER_ABSENT")
            row = inventory[name]
            require(not row.is_dir() and stat.S_ISREG(row.external_attr >> 16),
                    "EXTERNAL_MEMBER_NOT_REGULAR")
            require(type(expected["bytes"]) is int and 0 <= expected["bytes"] <= MAX_FILE
                    and re.fullmatch(r"[0-9a-f]{64}", expected["sha256"]) is not None,
                    "EXTERNAL_PIN_SHAPE")
            require(row.file_size == expected["bytes"], "EXTERNAL_MEMBER_SIZE")
            raw = zf.read(row)
            require(len(raw) == expected["bytes"] and digest(raw) == expected["sha256"],
                    "EXTERNAL_MEMBER_IDENTITY")
            total += len(raw)
            require(total <= MAX_SELECTED, "SELECTED_BYTES_BOUND")
            selected[name] = raw
        for name, expected in config["observed_evidence_pins"].items():
            require(name in selected and digest(selected[name]) == expected["sha256"],
                    "OBSERVED_EVIDENCE_PIN")
            if "bytes" in expected:
                require(len(selected[name]) == expected["bytes"], "OBSERVED_EVIDENCE_BYTES")
        require(selected.get("ARTIFACT_INDEX.json") == index_raw, "INDEX_SELECTION")
    # A rerun, expiry or metadata change during download refuses export.
    run_after = api_json("/actions/runs/" + str(SOURCE_RUN))
    artifact_after = api_json("/actions/artifacts/" + str(artifact["id"]))
    require(source_run_matches(run_after, spec) and artifact_matches(artifact_after, artifact),
            "SOURCE_METADATA_CHANGED")
    TOKEN = None
    observed = observed_proof_status(selected, config)
    manifest = {
        "schema": "p196.focused_nine.retry07_success.direct_sharded.actual_artifact_export.v1",
        "status": "SOURCE_ARTIFACT_BYTES_VALIDATED",
        "cohort_index": cohort_index, "cohort_id": config["cohort_id"],
        "cohort_count": COHORT_COUNT, "all_cohorts_required": True,
        "source_run": spec,
        "export_execution": {"run_id": os.environ["GITHUB_RUN_ID"],
            "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
            "head_sha": os.environ["GITHUB_SHA"], "branch": EXPORT_BRANCH},
        "source_artifact": artifact,
        "downloaded_zip": archive_identity,
        "artifact_member_prefix": prefix,
        "external_zip_members": sorted(config["external_members"]),
        "unindexed_original_input_members": sorted(config["unindexed_input_members"]),
        "artifact_index_sha256": digest(index_raw),
        "exporter_sha256": own_sha,
        "export_config_sha256": digest(config_raw),
        "selected_raw_bytes": total,
        "missing_optional_members": missing,
        "observed_original_evidence": observed,
        "compiler_or_checker_invocations": 0,
        "solver_invocations": 0,
        "repository_write_requests": 0,
        "token_or_environment_export": False,
        "native_proof_contract_changed": False,
        "files": {}
    }
    encoded_total = 0
    transport = {}
    for name in sorted(selected):
        raw = selected[name]
        encoded = base64.b64encode(raw).decode("ascii")
        encoded_total += len(encoded)
        require(encoded_total <= MAX_ENCODED, "ENCODED_OUTPUT_BOUND")
        chunks = [encoded[i:i+CHUNK] for i in range(0, len(encoded), CHUNK)]
        manifest["files"][name] = {
            "bytes": len(raw), "sha256": digest(raw),
            "transport": "raw-base64", "base64_characters": len(encoded),
            "chunks": len(chunks)
        }
        transport[name] = chunks
    manifest["encoded_characters"] = encoded_total
    # Each cohort's first-delivery manifest is identical across its four jobs.
    # Actual timings remain in each separately retained SHARD_RECEIPT.json.
    manifest_raw = encoded_json(manifest)
    (output / "EXPORT_MANIFEST.json").write_bytes(manifest_raw)
    (output / "EXPORT_CONFIG.json").write_bytes(config_raw)
    # No artifact text is interpreted as a workflow command or executable.
    manifest_base64 = base64.b64encode(manifest_raw).decode("ascii")
    require(encoded_total + len(manifest_base64) <= MAX_ENCODED, "TOTAL_BASE64_OUTPUT_BOUND")
    frames = [{"type": "BEGIN", "manifest_sha256": digest(manifest_raw),
               "manifest_bytes": len(manifest_raw), "manifest_base64": manifest_base64}]
    for name in sorted(transport):
        for number, data in enumerate(transport[name]):
            frames.append({"type": "CHUNK", "name": name, "index": number,
                           "total": len(transport[name]), "data": data})
    frames.append({"type": "END", "manifest_sha256": digest(manifest_raw),
                   "file_count": len(transport), "encoded_characters": encoded_total,
                   "proof_acceptance_claimed_here": False})
    require(len(frames) <= 8192, "GLOBAL_FRAME_COUNT_BOUND")
    frame_texts = [json.dumps(frame, sort_keys=True, separators=(",", ":")) for frame in frames]
    frame_hashes = [digest(raw.encode("utf-8")) for raw in frame_texts]
    sequence_sha = digest(("".join(value + "\n" for value in frame_hashes)).encode("ascii"))
    ordinals = [i for i in range(len(frames)) if i % SHARD_COUNT == shard]
    header = {
        "type": "SHARD_BEGIN", "schema": "p196.focused_nine.retry07_success.direct_sharded.original_frame_partition.v1",
        "shard_index": shard, "shard_count": SHARD_COUNT,
        "cohort_index": cohort_index, "cohort_id": config["cohort_id"],
        "cohort_count": COHORT_COUNT, "all_cohorts_required": True,
        "partition": "global_frame_ordinal_modulo_shard_count",
        "global_frame_count": len(frames), "global_frame_sequence_sha256": sequence_sha,
        "original_manifest_sha256": digest(manifest_raw),
        "native_artifact_first_delivery": True,
        "source_run_id": SOURCE_RUN, "source_artifact": artifact,
        "source_artifact_zip": archive_identity,
        "delivery_execution": {"run_id": os.environ["GITHUB_RUN_ID"],
            "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
            "head_sha": os.environ["GITHUB_SHA"], "branch": EXPORT_BRANCH},
        "delivery_helper_sha256": own_sha, "delivery_config_sha256": digest(config_raw),
        "proof_acceptance_claimed_here": False
    }
    wire = [header]
    for ordinal in ordinals:
        wire.append({"type": "SHARD_FRAME", "shard_index": shard,
                     "frame_ordinal": ordinal, "frame_sha256": frame_hashes[ordinal],
                     "frame_json": frame_texts[ordinal]})
    shard_sequence = digest(("".join(str(i) + ":" + frame_hashes[i] + "\n"
                                      for i in ordinals)).encode("ascii"))
    end = {"type": "SHARD_END", "shard_index": shard, "shard_count": SHARD_COUNT,
           "frame_count": len(ordinals), "global_frame_count": len(frames),
           "global_frame_sequence_sha256": sequence_sha,
           "shard_frame_sequence_sha256": shard_sequence,
           "original_manifest_sha256": digest(manifest_raw),
           "proof_acceptance_claimed_here": False}
    wire.append(end)
    wire_bytes = sum(len(("AAEC_EVIDENCE_V1 " +
                         json.dumps(row, sort_keys=True, separators=(",", ":")) +
                         "\n").encode("utf-8")) for row in wire)
    require(wire_bytes <= MAX_SHARD_LOG, "SHARD_CONSOLE_BYTES_BOUND")
    receipt = {"schema": "p196.focused_nine.retry07_success.direct_sharded.shard_delivery_receipt.v1",
               "status": "ORIGINAL_ARTIFACT_AND_FRAME_PARTITION_VALIDATED",
               "header": header, "end": end, "emitted_console_bytes": wire_bytes,
               "elapsed_seconds": time.monotonic() - start,
               "compiler_or_checker_invocations": 0, "solver_invocations": 0,
               "repository_write_requests": 0, "token_or_environment_export": False}
    (output / "SHARD_RECEIPT.json").write_bytes(encoded_json(receipt))
    # Only framed metadata and exact original base64 records reach stdout.
    for row in wire:
        emit(row)
    signal.alarm(0)
    return 0

if __name__ == "__main__":
    try:
        sys.exit(main())
    except BaseException as exc:
        if isinstance(exc, SystemExit) and exc.code == 0:
            raise
        # Do not print exceptions containing redirect URLs, request headers or tokens.
        code = str(exc) if isinstance(exc, StopExport) else type(exc).__name__
        emit({"type": "EXPORT_FAILED", "code": code,
              "proof_acceptance_claimed_here": False})
        sys.exit(1)

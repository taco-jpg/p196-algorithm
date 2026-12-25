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
EXPORT_BRANCH = "research/aaec-right-phase-eight-six-closing-cut-sharded-export-01"
SOURCE_RUN = 51777663125
SOURCE_HEAD = "9ce2ccab3365dd14c0b0719ff3516b0f88dca7da"
SOURCE_BRANCH = "research/aaec-right-phase-eight-six-closing-cut-native-01"
SOURCE_WORKFLOW = ".github/workflows/research-aaec-right-phase-eight-six-closing-cut.yml"
EXPORT_WORKFLOW = ".github/workflows/research-aaec-right-phase-eight-six-closing-cut-sharded-export.yml"
EXPORT_CONFIG = "reports/research/AAECRightPhaseEightSixClosingCutShardedExport/export_manifest.json"
MODULE = "P196.UniformCapGluing.RightPhaseEightSixClosingCut"
PROJECT = "UniformCapRightPhaseEightSixClosingCut"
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
MAX_SHARD_LOG = 5 * 1024**2
ORIGINAL_EXPORT_RUN = 51779671666
ORIGINAL_EXPORT_HEAD = "e0f89edb65e25df295df0b2b4c42cd66ac6f7b4a"
ORIGINAL_EXPORT_BRANCH = "research/aaec-right-phase-eight-six-closing-cut-success-export-01"
ORIGINAL_EXPORT_WORKFLOW = ".github/workflows/research-aaec-right-phase-eight-six-closing-cut-success-export.yml"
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
            expected = files.get(relative)
            require(expected is not None and len(raw) == expected["bytes"]
                    and digest(raw) == expected["sha256"], "INDEX_MEMBER_IDENTITY")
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
            and preflight.get("workflow_sha256") == config["source_workflow_sha256"],
            "SOURCE_PREFLIGHT_BINDING")
    return selected, missing, total

def observed_proof_status(selected, config):
    def read(name):
        return json.loads(selected[name]) if name in selected else {}
    report = read("verification_report.json")
    binding = read("ACCEPTANCE_BINDING.json")
    output = read("OUTPUT_STATUS.json")
    receipt = read("canonical_verify/receipt.json")
    replay = report.get("phases", {}).get("kernel_replay", {})
    object_raw = selected.get("native_output/RightPhaseEightSixClosingCut.olean")
    trace_raw = selected.get("native_output/RightPhaseEightSixClosingCut.trace")
    recomputed = None
    if object_raw is not None:
        key = hashlib.sha256(config["original_proof_contract"]["toolchain"].encode("utf-8"))
        key.update(object_raw)
        if trace_raw is not None:
            key.update(trace_raw)
        recomputed = key.hexdigest()
    matches = {
        "raw_report": ("verification_report.json" in selected and
            binding.get("raw_report_sha256") == digest(selected["verification_report.json"])),
        "raw_receipt": ("canonical_verify/receipt.json" in selected and
            binding.get("native_receipt_sha256") == digest(selected["canonical_verify/receipt.json"])),
        "raw_object": (object_raw is not None and binding.get("object_sha256") == digest(object_raw)),
        "raw_trace": (binding.get("trace_sha256") == (digest(trace_raw) if trace_raw is not None else None)),
        "replay_key": (recomputed is not None and binding.get("replay_key") == recomputed
            and replay.get("accepted_module_keys", {}).get(MODULE) == recomputed)
    }
    # These are unchanged historical assertions and byte correspondences, never a new proof verdict.
    return {
        "proof_acceptance_claimed_here": False,
        "original_report_status": report.get("status"),
        "original_binding_status": binding.get("status"),
        "original_output_status": output.get("status"),
        "original_native_receipt_status": receipt.get("status"),
        "original_native_returncode": receipt.get("native_returncode"),
        "fresh_replay_count": replay.get("requested_replay_count"),
        "accepted_unchanged_replay_count": replay.get("accepted_unchanged_count"),
        "recomputed_exported_replay_key": recomputed,
        "byte_correspondences": matches,
        "unchanged_required_contract": config["original_proof_contract"],
        "raw_original_files_exported_without_edits": True
    }

def original_export_run_matches(row, spec):
    return (row.get("id") == ORIGINAL_EXPORT_RUN
            and row.get("head_sha") == ORIGINAL_EXPORT_HEAD
            and row.get("head_branch") == ORIGINAL_EXPORT_BRANCH
            and row.get("path") == ORIGINAL_EXPORT_WORKFLOW
            and row.get("event") == "push" and row.get("run_attempt") == 1
            and row.get("workflow_id") == spec["workflow_id"]
            and row.get("repository", {}).get("full_name") == REPOSITORY
            and row.get("repository", {}).get("id") == spec["repository_id"]
            and row.get("status") == "completed"
            and row.get("conclusion") == "success")

def original_export_artifact_matches(row, spec):
    return (row.get("id") == spec["id"] and row.get("name") == spec["name"]
            and row.get("size_in_bytes") == spec["bytes"]
            and row.get("digest") == "sha256:" + spec["sha256"]
            and row.get("expired") is False
            and row.get("workflow_run", {}).get("id") == ORIGINAL_EXPORT_RUN
            and row.get("workflow_run", {}).get("head_sha") == ORIGINAL_EXPORT_HEAD
            and row.get("workflow_run", {}).get("head_branch") == ORIGINAL_EXPORT_BRANCH)

def main():
    global TOKEN
    require(len(sys.argv) == 3 and sys.argv[1] == EXPORT_CONFIG
            and sys.argv[2] in ("0", "1", "2", "3"), "EXPECTED_MANIFEST_ARGUMENT")
    shard = int(sys.argv[2])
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
    require(config.get("schema") == "p196.q6.sharded_read_only_artifact_export.v1"
            and config.get("status") == "READY_FOR_REVIEWED_ACTIVATION", "EXPORT_NOT_FROZEN")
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
            and artifact["name"] == "aaec-right-phase-eight-six-closing-cut-51777663125-1", "FROZEN_ARTIFACT_SCOPE")
    require(len(config["selected_members"]) == len(set(config["selected_members"]))
            and len(config["selected_members"]) + len(config["external_members"]) <= 128,
            "SELECTION_INVENTORY")
    TOKEN = os.environ.pop("GH_TOKEN", None)
    require(isinstance(TOKEN, str) and len(TOKEN) > 0, "READ_TOKEN_ABSENT")
    run_before = api_json("/actions/runs/" + str(SOURCE_RUN))
    require(source_run_matches(run_before, spec), "SOURCE_RUN_BINDING")
    artifact_before = api_json("/actions/artifacts/" + str(artifact["id"]))
    require(artifact_matches(artifact_before, artifact), "SOURCE_ARTIFACT_BINDING")
    record_run = config["original_export_run"]
    record_artifact = config["original_export_record_artifact"]
    require(record_run["id"] == ORIGINAL_EXPORT_RUN
            and record_run["head_sha"] == ORIGINAL_EXPORT_HEAD
            and record_run["head_branch"] == ORIGINAL_EXPORT_BRANCH
            and record_run["path"] == ORIGINAL_EXPORT_WORKFLOW
            and record_run["attempt"] == 1 and record_run["conclusion"] == "success"
            and record_artifact["id"] == 17846372634
            and record_artifact["name"] ==
                "aaec-phase-eight-six-closing-cut-export-record-51779671666-1"
            and type(record_artifact["bytes"]) is int
            and 0 < artifact["bytes"] + record_artifact["bytes"] <= MAX_ZIP,
            "ORIGINAL_EXPORT_SCOPE")
    require(original_export_run_matches(
                api_json("/actions/runs/" + str(ORIGINAL_EXPORT_RUN)), record_run)
            and original_export_artifact_matches(
                api_json("/actions/artifacts/" + str(record_artifact["id"])), record_artifact),
            "ORIGINAL_EXPORT_API_BINDING")
    output = Path(os.environ["RUNNER_TEMP"]) / "aaec-phase-eight-six-closing-cut-evidence-export"
    output.mkdir(parents=True, exist_ok=False)
    archive_path = output / "source_artifact.zip"
    archive_identity = download_exact(artifact, archive_path)
    record_path = output / "original_export_record.zip"
    record_archive_identity = download_exact(record_artifact, record_path)
    with zipfile.ZipFile(record_path) as record_zip:
        record_inventory = inventory_zip(record_zip)
        require(set(record_inventory) == {"EXPORT_MANIFEST.json", "EXPORT_CONFIG.json"},
                "ORIGINAL_EXPORT_RECORD_MEMBERS")
        for row in record_inventory.values():
            require(stat.S_ISREG(row.external_attr >> 16), "ORIGINAL_EXPORT_RECORD_REGULAR")
        record_expanded = sum(row.file_size for row in record_inventory.values())
        original_manifest, original_manifest_raw = json_member(
            record_zip, record_inventory, "EXPORT_MANIFEST.json")
        original_config, original_config_raw = json_member(
            record_zip, record_inventory, "EXPORT_CONFIG.json")
    require(digest(original_config_raw) == config["original_export_config_sha256"]
            and original_config["exporter_sha256"] == config["original_exporter_sha256"],
            "ORIGINAL_EXPORT_CONTROL_BINDING")
    for key in ("source_run", "artifact", "artifact_output_prefix",
                "observed_artifact_index_sha256", "observed_artifact_index_file_count",
                "observed_evidence_pins", "source_manifest_sha256", "source_helper_sha256",
                "source_workflow_sha256", "input_pins", "selected_members", "required_members",
                "original_proof_contract", "export_resource_contract", "external_members"):
        require(original_config[key] == config[key], "ORIGINAL_VALIDATION_CONTRACT_CHANGED")
    with zipfile.ZipFile(archive_path) as zf:
        inventory = inventory_zip(zf)
        require(record_expanded + sum(row.file_size for row in inventory.values()) <= MAX_EXPANDED,
                "AGGREGATE_ZIP_EXPANSION_BOUND")
        prefix = "aaec-right-phase-eight-six-closing-cut/run_51777663125_attempt_1/"
        require(config["artifact_output_prefix"] == prefix
                and prefix + "ARTIFACT_INDEX.json" in inventory, "ARTIFACT_ROOT_BINDING")
        index, index_raw = json_member(zf, inventory, prefix + "ARTIFACT_INDEX.json")
        require(digest(index_raw) == config["observed_artifact_index_sha256"]
                and len(index.get("files", {})) == config["observed_artifact_index_file_count"],
                "ORIGINAL_CONSOLE_INDEX_BINDING")
        selected, missing, total = read_selected(zf, inventory, prefix, index, config)
        external = config["external_members"]
        require(set(external) == {"aaec-right-phase-eight-six-closing-cut-setup/CHECKER_SETUP.json"},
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
    require(original_export_run_matches(
                api_json("/actions/runs/" + str(ORIGINAL_EXPORT_RUN)), record_run)
            and original_export_artifact_matches(
                api_json("/actions/artifacts/" + str(record_artifact["id"])), record_artifact),
            "ORIGINAL_EXPORT_METADATA_CHANGED")
    TOKEN = None
    observed = observed_proof_status(selected, config)
    manifest = {
        "schema": "p196.q6.actual_artifact_export.v1",
        "status": "SOURCE_ARTIFACT_BYTES_VALIDATED",
        "source_run": spec,
        "export_execution": {"run_id": str(ORIGINAL_EXPORT_RUN),
            "run_attempt": "1", "head_sha": ORIGINAL_EXPORT_HEAD,
            "branch": ORIGINAL_EXPORT_BRANCH},
        "source_artifact": artifact,
        "downloaded_zip": archive_identity,
        "artifact_member_prefix": prefix,
        "external_zip_members": sorted(config["external_members"]),
        "artifact_index_sha256": digest(index_raw),
        "exporter_sha256": config["original_exporter_sha256"],
        "export_config_sha256": config["original_export_config_sha256"],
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
    elapsed = original_manifest.get("elapsed_seconds")
    require(type(elapsed) in (int, float) and 0 <= elapsed <= WALL_SECONDS,
            "ORIGINAL_EXPORT_RECORDED_TIME")
    manifest["elapsed_seconds"] = elapsed
    require(encoded_json(manifest) == original_manifest_raw,
            "COMPLETE_ORIGINAL_MANIFEST_CORRESPONDENCE")
    # The retained manifest bytes are read from the original data artifact, not invented.
    manifest_raw = original_manifest_raw
    (output / "EXPORT_MANIFEST.json").write_bytes(manifest_raw)
    (output / "EXPORT_CONFIG.json").write_bytes(original_config_raw)
    (output / "DELIVERY_CONFIG.json").write_bytes(config_raw)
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
        "type": "SHARD_BEGIN", "schema": "p196.q6.original_frame_partition.v1",
        "shard_index": shard, "shard_count": SHARD_COUNT,
        "partition": "global_frame_ordinal_modulo_shard_count",
        "global_frame_count": len(frames), "global_frame_sequence_sha256": sequence_sha,
        "original_manifest_sha256": digest(manifest_raw),
        "original_export_run_id": ORIGINAL_EXPORT_RUN,
        "original_export_record_artifact": record_artifact,
        "original_export_record_zip": record_archive_identity,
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
    receipt = {"schema": "p196.q6.shard_delivery_receipt.v1",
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

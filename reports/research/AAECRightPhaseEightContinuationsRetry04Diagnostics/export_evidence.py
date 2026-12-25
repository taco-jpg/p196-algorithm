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
EXPORT_BRANCH = "research/aaec-right-phase-eight-continuations-retry04-diagnostics-01"
SOURCE_RUN = 51818016928
SOURCE_HEAD = "ffad3667a9a16026f8c88d65bfefd5b4a2949e31"
SOURCE_BRANCH = "research/aaec-right-phase-eight-continuations-native-01"
SOURCE_WORKFLOW = ".github/workflows/research-aaec-right-phase-eight-continuations.yml"
EXPORT_WORKFLOW = ".github/workflows/research-aaec-right-phase-eight-continuations-retry04-diagnostics.yml"
EXPORT_CONFIG = "reports/research/AAECRightPhaseEightContinuationsRetry04Diagnostics/export_manifest.json"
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
MAX_DIAGNOSTIC_BYTES = 32 * 1024
MAX_DIAGNOSTIC_LOG = 256 * 1024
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

def read_diagnostic_inputs(zf, inventory, prefix, index, config):
    files = index.get("files")
    require(isinstance(files, dict) and index.get("input_commit") == SOURCE_HEAD,
            "ARTIFACT_INDEX_SCOPE")
    for name, row in files.items():
        safe_relative(name)
        require(isinstance(row, dict) and re.fullmatch(r"[0-9a-f]{64}", row.get("sha256", ""))
                and type(row.get("bytes")) is int and 0 <= row["bytes"] <= MAX_FILE,
                "ARTIFACT_INDEX_RECORD")
    names = {
        "verification_report.json", "canonical_verify/receipt.json",
        "canonical_verify/stdout.log", "canonical_verify/stderr.log",
        "SOURCE_PREFLIGHT.json", "ACCEPTANCE_BINDING.json",
        "input/reports/research/AAECRightPhaseEightContinuationsHosted/input_manifest.json",
        "input/lean/P196/UniformCapGluing/RightPhaseEightPair173To20.lean",
        "input/lean/P196/UniformCapGluing/RightPhaseEightFourteenStructure.lean"
    }
    require(type(config["selected_members"]) is list
            and len(config["selected_members"]) == len(names)
            and set(config["selected_members"]) == names
            and set(config["observed_evidence_pins"]) == names, "DIAGNOSTIC_SELECTION_SCOPE")
    selected = {}
    total = 0
    for relative in sorted(names):
        safe_relative(relative)
        name = prefix + relative
        require(name in inventory and relative in files, "REQUIRED_INDEXED_MEMBER_ABSENT")
        row = inventory[name]
        require(stat.S_ISREG(row.external_attr >> 16) and not row.is_dir(),
                "DIAGNOSTIC_MEMBER_NOT_REGULAR")
        raw = zf.read(row)
        total += len(raw)
        require(total <= MAX_SELECTED, "SELECTED_BYTES_BOUND")
        require(len(raw) == row.file_size == files[relative]["bytes"]
                and digest(raw) == files[relative]["sha256"], "INDEX_MEMBER_IDENTITY")
        pin = config["observed_evidence_pins"][relative]
        require(digest(raw) == pin["sha256"]
                and ("bytes" not in pin or len(raw) == pin["bytes"]),
                "OBSERVED_MEMBER_IDENTITY")
        selected[relative] = raw
    return selected, total

def extract_exact_tail(selected, config):
    report = json.loads(selected["verification_report.json"])
    native = json.loads(selected["canonical_verify/receipt.json"])
    preflight = json.loads(selected["SOURCE_PREFLIGHT.json"])
    binding = json.loads(selected["ACCEPTANCE_BINDING.json"])
    manifest = json.loads(selected[
        "input/reports/research/AAECRightPhaseEightContinuationsHosted/input_manifest.json"])
    require(report.get("source_commit") == SOURCE_HEAD
            and report.get("base") == config["baseline_commit"]
            and report.get("mode") == "changed" and report.get("status") == "failed",
            "ORIGINAL_REPORT_SCOPE")
    require(report.get("requested_build_modules") == config["modules"]
            and report.get("requested_audit_projects") == [PROJECT]
            and report.get("toolchain") == config["toolchain"]
            and report.get("verification_script_sha256") == config["verifier_sha256"]
            and report.get("verification_support_sha256", {}).get("lean_source.py")
                == config["parser_sha256"], "ORIGINAL_REPORT_CONTROLS")
    require(manifest.get("baseline_commit") == config["baseline_commit"]
            and manifest.get("project") == PROJECT
            and manifest.get("modules") == config["modules"]
            and manifest.get("source_sha256") == config["target_source_hashes"]
            and manifest.get("resources") == config["original_native_resources"]
            and manifest.get("acceptance") == config["original_native_acceptance"],
            "ORIGINAL_INPUT_MANIFEST_SCOPE")
    require(len(config["modules"]) == len(set(config["modules"])) == 9
            and set(config["target_source_hashes"]) == set(config["modules"]),
            "ORIGINAL_NINE_TARGET_SCOPE")
    for module, expected in config["target_source_hashes"].items():
        require(report.get("source_modules_sha256", {}).get(module) == expected,
                "ORIGINAL_REPORT_SOURCE_HASH")
    require(preflight.get("status") == "PASS" and preflight.get("input_commit") == SOURCE_HEAD
            and preflight.get("baseline_commit") == config["baseline_commit"]
            and preflight.get("manifest_sha256") == config["source_manifest_sha256"]
            and preflight.get("helper_sha256") == config["source_helper_sha256"]
            and preflight.get("workflow_sha256") == config["source_workflow_sha256"],
            "ORIGINAL_PREFLIGHT_BINDING")
    require(binding.get("input_commit") == SOURCE_HEAD
            and binding.get("baseline_commit") == config["baseline_commit"]
            and binding.get("status") == "FAILED_OR_INCOMPLETE"
            and binding.get("raw_report_sha256") == digest(selected["verification_report.json"])
            and binding.get("native_receipt_sha256") == digest(selected["canonical_verify/receipt.json"])
            and binding.get("fresh_replays") is None
            and binding.get("accepted_unchanged_replays") is None,
            "ORIGINAL_FAILED_BINDING")
    require(native.get("native_returncode") == 1
            and native.get("status") == "FAILED_OR_INCOMPLETE"
            and native.get("stdout_sha256") == digest(selected["canonical_verify/stdout.log"])
            and native.get("stderr_sha256") == digest(selected["canonical_verify/stderr.log"]),
            "ORIGINAL_NATIVE_RECEIPT_BINDING")
    build = report.get("phases", {}).get("build", {})
    require(build.get("status") == "failed" and build.get("returncode") == 1,
            "ORIGINAL_BUILD_FAILURE")
    tail = build.get("diagnostic_tail")
    require(isinstance(tail, str) and len(tail) <= 8000, "ORIGINAL_DIAGNOSTIC_FIELD")
    raw = tail.encode("utf-8")
    require(len(raw) <= MAX_DIAGNOSTIC_BYTES, "DIAGNOSTIC_BYTE_BOUND")
    return raw, {
        "original_report_status": report["status"], "native_returncode": native["native_returncode"],
        "build_status": build["status"], "build_returncode": build["returncode"],
        "diagnostic_characters": len(tail), "diagnostic_utf8_bytes": len(raw),
        "source_commit": report["source_commit"], "baseline_commit": report["base"],
        "requested_build_modules": report["requested_build_modules"],
        "fresh_replays_observed": binding["fresh_replays"],
        "accepted_unchanged_replays_observed": binding["accepted_unchanged_replays"],
        "original_native_wall_seconds": native.get("wall_seconds"),
        "full_report_is_original_artifact_bytes": True,
        "proof_acceptance_claimed_here": False
    }

def main():
    global TOKEN
    require(len(sys.argv) == 2 and sys.argv[1] == EXPORT_CONFIG, "EXPECTED_MANIFEST_ARGUMENT")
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
    require(config.get("schema") == "p196.focused_nine.retry04.fixed_diagnostic_export.v1"
            and config.get("status") == "READY_FOR_REVIEWED_ACTIVATION", "EXPORT_NOT_FROZEN")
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
            and spec["attempt"] == 1 and spec["conclusion"] == "failure", "FROZEN_RUN_SCOPE")
    artifact = config["artifact"]
    require(artifact["id"] == 17861686053 and artifact["bytes"] == 8263836
            and artifact["sha256"] == "5966d950cf892df91b7b8d8ff18dd2154b97f6c2746fbb9107a04fa5d12a0864"
            and artifact["name"] == "aaec-right-phase-eight-continuations-51818016928-1",
            "FROZEN_ARTIFACT_SCOPE")
    TOKEN = os.environ.pop("GH_TOKEN", None)
    require(isinstance(TOKEN, str) and len(TOKEN) > 0, "READ_TOKEN_ABSENT")
    require(source_run_matches(api_json("/actions/runs/" + str(SOURCE_RUN)), spec),
            "SOURCE_RUN_BINDING")
    require(artifact_matches(api_json("/actions/artifacts/" + str(artifact["id"])), artifact),
            "SOURCE_ARTIFACT_BINDING")
    output = Path(os.environ["RUNNER_TEMP"]) / "aaec-phase-eight-continuations-retry04-diagnostics"
    output.mkdir(parents=True, exist_ok=False)
    archive_identity = download_exact(artifact, output / "source_artifact.zip")
    with zipfile.ZipFile(output / "source_artifact.zip") as zf:
        inventory = inventory_zip(zf)
        prefix = "aaec-right-phase-eight-continuations/run_51818016928_attempt_1/"
        require(config["artifact_output_prefix"] == prefix
                and prefix + "ARTIFACT_INDEX.json" in inventory, "ARTIFACT_ROOT_BINDING")
        require(stat.S_ISREG(inventory[prefix + "ARTIFACT_INDEX.json"].external_attr >> 16),
                "ORIGINAL_INDEX_NOT_REGULAR")
        index, index_raw = json_member(zf, inventory, prefix + "ARTIFACT_INDEX.json")
        require(digest(index_raw) == config["observed_artifact_index_sha256"]
                == "af7f6cfc2e7c2ce7b6965feca5a7b7175ef011127476aa0016f569c99731d09e"
                and len(index.get("files", {})) == config["observed_artifact_index_file_count"] == 148,
                "ORIGINAL_CONSOLE_INDEX_BINDING")
        selected, total = read_diagnostic_inputs(zf, inventory, prefix, index, config)
    require(source_run_matches(api_json("/actions/runs/" + str(SOURCE_RUN)), spec)
            and artifact_matches(api_json("/actions/artifacts/" + str(artifact["id"])), artifact),
            "SOURCE_METADATA_CHANGED")
    TOKEN = None
    tail_raw, observed = extract_exact_tail(selected, config)
    name = "phases.build.diagnostic_tail.utf8"
    encoded = base64.b64encode(tail_raw).decode("ascii")
    chunks = [encoded[i:i+CHUNK] for i in range(0, len(encoded), CHUNK)]
    manifest = {
        "schema": "p196.focused_nine.retry04.original_diagnostic_delivery.v1",
        "status": "EXACT_ORIGINAL_FAILED_DIAGNOSTIC_FIELD_EXTRACTED",
        "source_run": spec, "source_artifact": artifact, "downloaded_zip": archive_identity,
        "artifact_index_sha256": digest(index_raw), "artifact_index_bytes": len(index_raw),
        "artifact_index_file_count": len(index["files"]), "artifact_member_prefix": prefix,
        "export_execution": {"run_id": os.environ["GITHUB_RUN_ID"],
            "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
            "head_sha": os.environ["GITHUB_SHA"], "branch": EXPORT_BRANCH},
        "exporter_sha256": own_sha, "export_config_sha256": digest(config_raw),
        "selected_raw_bytes": total, "selected_original_members": {
            key: {"sha256": digest(raw), "bytes": len(raw)} for key, raw in sorted(selected.items())},
        "extraction_json_pointer": "/phases/build/diagnostic_tail",
        "extraction_encoding": "Exact JSON string value encoded as UTF-8; no trimming or diagnostic reconstruction",
        "observed_original_status": observed,
        "files": {name: {"sha256": digest(tail_raw), "bytes": len(tail_raw),
            "transport": "raw-base64", "base64_characters": len(encoded), "chunks": len(chunks)}},
        "encoded_characters": len(encoded), "partial_native_outputs_transported": 0,
        "compiler_or_checker_invocations": 0, "solver_invocations": 0,
        "repository_write_requests": 0, "token_or_environment_export": False,
        "native_proof_contract_changed": False, "proof_acceptance_claimed_here": False
    }
    manifest_raw = encoded_json(manifest)
    frames = [{"type": "BEGIN", "manifest_sha256": digest(manifest_raw),
        "manifest_bytes": len(manifest_raw),
        "manifest_base64": base64.b64encode(manifest_raw).decode("ascii")}]
    for number, data in enumerate(chunks):
        frames.append({"type": "CHUNK", "name": name, "index": number,
            "total": len(chunks), "data": data})
    frames.append({"type": "END", "manifest_sha256": digest(manifest_raw),
        "file_count": 1, "encoded_characters": len(encoded), "proof_acceptance_claimed_here": False})
    wire_bytes = sum(len(("AAEC_EVIDENCE_V1 " +
        json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n").encode("utf-8")) for row in frames)
    require(wire_bytes <= MAX_DIAGNOSTIC_LOG, "DIAGNOSTIC_CONSOLE_BOUND")
    (output / "DIAGNOSTIC_TAIL.log").write_bytes(tail_raw)
    (output / "EXPORT_MANIFEST.json").write_bytes(manifest_raw)
    (output / "EXPORT_CONFIG.json").write_bytes(config_raw)
    (output / "ORIGINAL_ARTIFACT_INDEX.json").write_bytes(index_raw)
    (output / "ORIGINAL_VERIFICATION_REPORT.json").write_bytes(selected["verification_report.json"])
    (output / "ORIGINAL_NATIVE_RECEIPT.json").write_bytes(selected["canonical_verify/receipt.json"])
    receipt = {"status": "EXACT_DIAGNOSTIC_FIELD_READY", "manifest_sha256": digest(manifest_raw),
        "diagnostic_sha256": digest(tail_raw), "emitted_console_bytes": wire_bytes,
        "elapsed_seconds": time.monotonic() - start, "proof_acceptance_claimed_here": False,
        "compiler_or_checker_invocations": 0, "solver_invocations": 0, "repository_write_requests": 0}
    (output / "DELIVERY_RECEIPT.json").write_bytes(encoded_json(receipt))
    for row in frames:
        emit(row)
    signal.alarm(0)
    return 0

if __name__ == "__main__":
    try:
        sys.exit(main())
    except BaseException as exc:
        if isinstance(exc, SystemExit) and exc.code == 0:
            raise
        code = str(exc) if isinstance(exc, StopExport) else type(exc).__name__
        emit({"type": "EXPORT_FAILED", "code": code, "proof_acceptance_claimed_here": False})
        sys.exit(1)

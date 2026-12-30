#!/usr/bin/env python3
"""One bounded first acquisition of the exact Native21 original artifact; no Lean execution."""
import base64
import datetime
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import resource
import re
import stat
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "evidence"
MARKER = "P196_Z3_WIDTH14_DATA_INTAKE_RECORD="
LOG_BYTES = 0
ACQUISITION = {}
CFG = {}
OWNED_OUTPUT = False

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def pin(data):
    return {"git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
            "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}

def dump(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()

def save_json(name, value):
    data = dump(value)
    path = OUT / name
    temporary = path.with_name(path.name + ".pending")
    temporary.write_bytes(data)
    os.replace(temporary, path)
    return data

def emit(kind, name, data):
    global LOG_BYTES
    require(len(data) <= 262144, "record raw-byte bound")
    record = {"kind": kind, "name": name, "pin": pin(data),
              "base64": base64.b64encode(data).decode("ascii")}
    line = MARKER + json.dumps(record, sort_keys=True, separators=(",", ":"))
    LOG_BYTES += len(line.encode()) + 1
    require(LOG_BYTES <= 32 * 1024 * 1024, "complete log-record bound")
    print(line, flush=True)

def member_name(name):
    require(isinstance(name, str) and 0 < len(name) <= 600, "member-name bound")
    require("\\" not in name and "\0" not in name and ":" not in name, "member-name characters")
    require(not name.startswith("/") and not name.endswith("/"), "regular member path")
    bits = name.split("/")
    require(all(x not in ("", ".", "..") for x in bits), "member path traversal")
    allowed = ("p196-z3-width14-source-fixtures/", "p196-z3-width14-source-control/",
               "p196-z3-width14-source-evidence/", "p196-z3-width14-source-work/new-lib/")
    require(name.startswith(allowed), "member outside original upload scope")
    require(str(PurePosixPath(name)) == name, "member path normalization")
    return name

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        raise RuntimeError("unexpected metadata redirect")

class ArtifactRedirect(urllib.request.HTTPRedirectHandler):
    def __init__(self):
        super().__init__()
        self.count = 0
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        self.count += 1
        parsed = urllib.parse.urlparse(newurl)
        host = (parsed.hostname or "").lower()
        allowed = (host == "api.github.com" or host.endswith(".blob.core.windows.net")
                   or host.endswith(".actions.githubusercontent.com")
                   or host.endswith(".s3.amazonaws.com")
                   or host.endswith(".githubusercontent.com"))
        require(self.count <= 3 and parsed.scheme == "https" and allowed
                and parsed.username is None and parsed.password is None,
                "artifact redirect boundary")
        # A storage redirect never receives the GitHub authorization header.
        return urllib.request.Request(newurl, headers={"User-Agent": "p196-read-only-evidence-intake",
                                                       "Accept": "application/octet-stream"})

def request(path, limit, artifact=False):
    require(path.startswith("/") and "://" not in path and "\n" not in path, "API path")
    url = "https://api.github.com/repos/" + CFG["repository"] + path
    headers = {"Authorization": "Bearer " + os.environ["GH_TOKEN"],
               "Accept": "application/vnd.github+json",
               "X-GitHub-Api-Version": "2022-11-28",
               "User-Agent": "p196-read-only-evidence-intake"}
    handler = ArtifactRedirect() if artifact else NoRedirect()
    opener = urllib.request.build_opener(handler)
    req = urllib.request.Request(url, headers=headers)
    try:
        with opener.open(req, timeout=30) as response:
            require(response.status == 200, "unexpected HTTP status")
            data = response.read(limit + 1)
            require(len(data) <= limit, "HTTP response bound")
            return data
    except urllib.error.HTTPError as exc:
        raise RuntimeError("HTTP status " + str(exc.code)) from None
    except urllib.error.URLError:
        raise RuntimeError("HTTP transport failed; no automatic retry") from None

def metadata(path, name):
    data = request(path, 512 * 1024)
    value = json.loads(data)
    (OUT / name).write_bytes(data)
    return value


def check_context():
    require(CFG["schema"] == "p196-z3-width14-original-artifact-data-intake-inputs-v1", "configuration schema")
    require(CFG["ready"] is True, "inert configuration")
    require(os.environ.get("GITHUB_REPOSITORY") == CFG["repository"], "repository identity")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push", "push only")
    require(os.environ.get("GITHUB_REF") == "refs/heads/" + CFG["branch"], "dedicated branch")
    require(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "repeated reader run refused")
    require(os.environ.get("GITHUB_WORKFLOW_REF") ==
            CFG["repository"] + "/" + CFG["workflow"] + "@refs/heads/" + CFG["branch"],
            "workflow identity")
    require(os.environ.get("GITHUB_RUN_ID") != str(CFG["original"]["run_id"]), "distinct data-only run")
    require(bool(os.environ.get("GH_TOKEN")), "read-only token absent")
    require(pin(Path(__file__).read_bytes()) == CFG["controller"], "controller bytes")
    require(CFG["limits"] == {"wall_seconds": 300, "address_space_bytes": 2147483648,
            "cpu_seconds": 120, "archive_bytes": 100663296, "members": 512,
            "member_bytes": 100663296, "total_member_bytes": 268435456,
            "base64_log_bytes": 33554432, "part_bytes": 262144,
            "metadata_log_member_bytes": 2097152, "object_log_member_bytes": 8388608},
            "fixed bounds")
    subjects = CFG["subjects"]
    require(len(subjects) == 21 and len({row["module"] for row in subjects}) == 21,
            "exact original subject set")
    require(sum(len(row["axiom_commands"]) for row in subjects) == 46, "original print inventory")
    require(CFG["ownership"]["original_artifact_acquisitions_before_activation"] == 0
            and CFG["ownership"]["original_log_request_attempts_before_activation"] == 1
            and CFG["ownership"]["original_log_bytes_received"] == 0,
            "recorded first-acquisition boundary")

def authenticate_metadata():
    reader_path = "/actions/workflows/" + CFG["workflow"].rsplit("/", 1)[-1] + "/runs?branch="
    reader_path += urllib.parse.quote(CFG["branch"], safe="") + "&event=push&per_page=100"
    readers = metadata(reader_path, "READER_RUNS.json")
    require(readers["total_count"] == 1 and len(readers["workflow_runs"]) == 1,
            "a prior data-only reader run exists")
    current_reader = readers["workflow_runs"][0]
    require(str(current_reader["id"]) == os.environ["GITHUB_RUN_ID"]
            and current_reader["head_sha"] == os.environ["GITHUB_SHA"]
            and current_reader["run_attempt"] == 1, "first reader-run identity")
    original = CFG["original"]
    run = metadata("/actions/runs/" + str(original["run_id"]), "ORIGINAL_RUN.json")
    require(run["id"] == original["run_id"] and run["head_sha"] == original["head_sha"]
            and run["run_attempt"] == 1 and run["status"] == "completed"
            and run["conclusion"] == "failure" and run["path"] == original["workflow"],
            "original run identity")
    require(run["head_branch"] == original["branch"], "original branch")
    job = metadata("/actions/jobs/" + str(original["job_id"]), "ORIGINAL_JOB.json")
    require(job["id"] == original["job_id"] and job["run_id"] == original["run_id"]
            and job["status"] == "completed" and job["conclusion"] == "failure", "original job")
    steps = {row["name"]: row for row in job["steps"]}
    for name, conclusion in original["step_conclusions"].items():
        require(steps.get(name, {}).get("conclusion") == conclusion, "exact original step outcome")
    artifact = metadata("/actions/artifacts/" + str(original["artifact_id"]), "ORIGINAL_ARTIFACT.json")
    require(artifact["id"] == original["artifact_id"] and artifact["name"] == original["artifact_name"]
            and artifact["size_in_bytes"] == original["zip"]["bytes"] and artifact["expired"] is False
            and artifact["digest"] == "sha256:" + original["zip"]["sha256"], "original artifact identity")
    require(artifact["workflow_run"]["id"] == original["run_id"]
            and artifact["workflow_run"]["head_sha"] == original["head_sha"], "artifact run binding")

def acquire_once():
    require(ACQUISITION["original_acquisition_attempts"] == 0, "second acquisition refused")
    ACQUISITION["original_acquisition_attempts"] = 1
    ACQUISITION["status"] = "ORIGINAL_DOWNLOAD_STARTED"
    ACQUISITION["download_bytes_observed"] = 0
    save_json("ACQUISITION.json", ACQUISITION)
    original = CFG["original"]
    url = "https://api.github.com/repos/" + CFG["repository"] + "/actions/artifacts/"
    url += str(original["artifact_id"]) + "/zip"
    request_object = urllib.request.Request(url, headers={
        "Authorization": "Bearer " + os.environ["GH_TOKEN"],
        "Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "p196-read-only-evidence-intake"})
    opener = urllib.request.build_opener(ArtifactRedirect())
    digest = hashlib.sha256()
    total = 0
    try:
        with opener.open(request_object, timeout=30) as response:
            require(response.status == 200, "unexpected artifact HTTP status")
            with (OUT / "original.zip").open("xb") as destination:
                while True:
                    chunk = response.read(min(1024 * 1024, CFG["limits"]["archive_bytes"] + 1 - total))
                    if not chunk:
                        break
                    destination.write(chunk)
                    destination.flush()
                    digest.update(chunk)
                    total += len(chunk)
                    ACQUISITION["download_bytes_observed"] = total
                    require(total <= CFG["limits"]["archive_bytes"], "original artifact response bound")
                    if total % (8 * 1024 * 1024) == 0:
                        save_json("ACQUISITION.json", ACQUISITION)
    except urllib.error.HTTPError as exc:
        raise RuntimeError("HTTP status " + str(exc.code)) from None
    except urllib.error.URLError:
        raise RuntimeError("HTTP transport failed; original partial bytes preserved; no retry") from None
    require(total == original["zip"]["bytes"] and digest.hexdigest() == original["zip"]["sha256"],
            "original ZIP streamed identity")
    data = (OUT / "original.zip").read_bytes()
    identity = pin(data)
    require(identity["bytes"] == original["zip"]["bytes"]
            and identity["sha256"] == original["zip"]["sha256"], "original ZIP retained bytes")
    ACQUISITION["zip"] = identity
    ACQUISITION["status"] = "ORIGINAL_ZIP_AUTHENTICATED"
    save_json("ACQUISITION.json", ACQUISITION)
    return data

def inspect_once(data):
    require(ACQUISITION["original_zip_opens"] == 0, "second original ZIP open refused")
    ACQUISITION["original_zip_opens"] = 1
    save_json("ACQUISITION.json", ACQUISITION)
    rows, seen = [], set()
    total = 0
    materialized = OUT / "materialized"
    materialized.mkdir(exist_ok=False)
    with zipfile.ZipFile(io.BytesIO(data), "r") as archive:
        infos = archive.infolist()
        require(0 < len(infos) <= CFG["limits"]["members"], "ZIP entry count")
        for info in infos:
            name = member_name(info.filename)
            require(name not in seen, "duplicate ZIP member")
            seen.add(name)
            mode = info.external_attr >> 16
            require(not info.is_dir() and (stat.S_IFMT(mode) in (0, stat.S_IFREG)),
                    "non-regular ZIP member")
            require(not (info.flag_bits & 1), "encrypted ZIP member")
            require(info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED), "ZIP compression")
            require(0 <= info.file_size <= CFG["limits"]["member_bytes"], "member-size bound")
            total += info.file_size
            require(total <= CFG["limits"]["total_member_bytes"], "total member bound")
            with archive.open(info, "r") as stream:
                member = stream.read(info.file_size + 1)
            require(len(member) == info.file_size, "exact member length")
            identity = pin(member)
            rows.append({"path": name, "zip_crc32": info.CRC, "zip_mode": mode, **identity})
            destination = materialized.joinpath(*name.split("/"))
            destination.parent.mkdir(parents=True, exist_ok=True)
            require(destination.resolve().is_relative_to(materialized.resolve()), "confined materialization")
            with destination.open("xb") as output:
                output.write(member)
            if name in CFG["expected_members"]:
                require(identity == CFG["expected_members"][name], "expected member bytes: " + name)
            # This is a new progress receipt, never an invented original member.
            save_json("MEMBERS.progress.json", {"schema": "p196-z3-width14-reader-member-progress-v1",
                "status": "INCOMPLETE_ORIGINAL_ZIP_PASS", "files": rows,
                "file_count": len(rows), "file_bytes": total})
    require(CFG["result_path"] in seen, "original native result missing")
    manifest = {"schema": "p196-z3-width14-original-artifact-member-manifest-v1",
                "original": CFG["original"], "zip": ACQUISITION["zip"],
                "files": rows, "file_count": len(rows), "file_bytes": total,
                "original_acquisition_attempts": 1, "original_zip_opens": 1,
                "inner_opens": 0, "native_invocations": 0}
    save_json("MEMBERS.json", manifest)
    return manifest

def authenticate_result(manifest):
    rows = {row["path"]: row for row in manifest["files"]}
    materialized = OUT / "materialized"
    def body(name):
        require(name in rows, "missing retained member: " + name)
        data = materialized.joinpath(*name.split("/")).read_bytes()
        require(pin(data) == {key: rows[name][key] for key in ("git_blob", "bytes", "sha256")},
                "retained materialized member changed")
        return data
    result = json.loads(body(CFG["result_path"]))
    require(result["schema"] == "p196-z3-width14-source-verification-result-v1"
            and result["official_subjects"] == 21, "original native result schema/scope")
    require([row["module"] for row in result["subjects"]] ==
            [row["module"] for row in CFG["subjects"]], "complete original subject order")
    require(result["ledger_changed"] is False and result["canonical_acceptance"] is False
            and result["old_source_compiles"] == 0 and result["old_proof_replays"] == 0
            and result["old_kernel_object_keys_recomputed"] == 0, "original native boundary")
    if "activation" in result:
        require(result["activation"]["commit"] == CFG["original"]["head_sha"]
                and result["activation"]["run_id"] == str(CFG["original"]["run_id"])
                and result["activation"]["run_attempt"] == 1, "original activation identity")
    evidence = "p196-z3-width14-source-evidence/"
    library = "p196-z3-width14-source-work/new-lib/"
    modules = {row["module"] for row in CFG["subjects"]}
    library_rows = {name for name in rows if name.startswith(library)}
    require(library_rows <= {library + module.replace(".", "/") + ".olean" for module in modules},
            "new-library objects confined to original subjects")
    expected_statuses = {"NOT_INVOKED", "BLOCKED_BY_FAILED_SUBJECT", "OFFICIAL_INVOCATION_STARTED",
        "OFFICIAL_COMPILE_FAILED", "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
        "OFFICIAL_AXIOM_OUTPUT_REJECTED"}
    authenticated, successful, envelopes, diagnostics = [], [], [], []
    invocation_count = 0
    for original, expected in zip(result["subjects"], CFG["subjects"]):
        module = original["module"]
        require(original["source_git_blob"] == expected["source"]["git_blob"]
                and original["status"] in expected_statuses, "original source/status identity")
        prefix = evidence + "subjects/" + module + "/"
        source_path = evidence + "sources/" + module + ".lean.txt"
        checked = {"module": module, "source": expected["source"], "status": original["status"],
                   "original_subject_record": original, "original_bytes_authenticated": False,
                   "new_native_invocations": 0}
        if "source" in original:
            require(original["source"] == expected["source"], "original complete source pin")
        if "execution" in original:
            invocation_count += 1
            require("activation" in result, "invocation without original activation")
            for name in CFG["expected_members"]:
                require(name in rows, "invoked cohort missing original pinned source/config")
            require(pin(body(source_path)) == expected["source"], "invoked original source bytes")
            process = original["execution"]
            require(process["wall_limit_seconds"] == 1200
                    and process["address_space_limit_bytes"] == 6442450944, "original execution limits")
            require(json.loads(body(prefix + "PROCESS.json")) == process, "original complete process record")
            for filename, field in (("STDOUT.txt", "stdout"), ("STDERR.txt", "stderr")):
                name = prefix + filename
                require(pin(body(name)) == process[field], "original subject diagnostic bytes")
                diagnostics.append(name)
            if prefix + "EXECUTION.json" in rows:
                require(json.loads(body(prefix + "EXECUTION.json")) == original,
                        "original final subject record")
            checked["execution"] = process
        if original["status"] == "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS":
            require("execution" in original and original["execution"]["returncode"] == 0
                    and original["execution"]["termination"] is None, "original successful process")
            object_name = prefix + "ORIGINAL.olean.bin"
            object_pin = pin(body(object_name))
            require(object_pin == original["object"] == original["retained_original_object"],
                    "original successful object identity")
            require(object_pin["bytes"] <= 67108864, "original object bound")
            output_name = library + module.replace(".", "/") + ".olean"
            require(pin(body(output_name)) == object_pin, "original successful library copy")
            envelope_name = prefix + "ORIGINAL_OBJECT.json"
            envelope = json.loads(body(envelope_name))
            require(envelope["schema"] == "p196-cp114-original-official-object-v1"
                    and envelope["module"] == module and envelope["source"] == expected["source"]
                    and envelope["original_object"] == object_pin
                    and envelope["execution"] == original["execution"]
                    and envelope["encoding"] == "gzip+base64"
                    and envelope["old_object_recompiled"] is False
                    and envelope["canonical_acceptance"] is False
                    and envelope["inherited_research_distribution_qualification_preserved"] is True,
                    "original object envelope metadata")
            compressed = base64.b64decode(envelope["data"], validate=True)
            require(len(compressed) == envelope["compressed_bytes"] <= 67108864
                    and hashlib.sha256(compressed).hexdigest() == envelope["compressed_sha256"],
                    "original compressed envelope bytes")
            # Compressed bytes remain opaque: no gzip/inner decode or object installation.
            text = body(prefix + "STDOUT.txt").decode("utf-8")
            pattern = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                                 re.MULTILINE)
            audit = []
            for match in pattern.finditer(text):
                axioms = [] if match.group(2) is None else [
                    value.strip() for value in match.group(2).split(",") if value.strip()]
                require(set(axioms) <= {"propext", "Classical.choice", "Quot.sound"},
                        "original printed axiom membership")
                audit.append({"declaration": match.group(1), "axioms": axioms})
            require(audit == original["axioms"]
                    and len(audit) == len(expected["axiom_commands"]), "original printed axiom records")
            for record, command in zip(audit, expected["axiom_commands"]):
                require(record["declaration"] == command or record["declaration"].endswith("." + command),
                        "original printed declaration identity")
            successful.append(module)
            envelopes.append(envelope_name)
            checked.update(original_bytes_authenticated=True, object=object_pin,
                           envelope=pin(body(envelope_name)), printed_axioms=audit,
                           compressed_bytes_decoded=False, raw_object_installed=False)
        authenticated.append(checked)
    if "successful_subjects" in result:
        require(result["successful_subjects"] == sorted(successful), "original completed success list")
    if "native_invocations" in result:
        require(result["native_invocations"] == invocation_count, "original invocation count")
    if invocation_count:
        require(result["restored_original_count"] == 171
                and result["restored_prior_official_success_count"] == 2, "original restored scope")
    metadata_names = [name for name in rows if name.endswith(".json")
                      and not name.endswith("/ORIGINAL_OBJECT.json")]
    diagnostics = list(dict.fromkeys(diagnostics + [name for name in rows if
        name.endswith("/STDOUT.txt") or name.endswith("/STDERR.txt")
        or name.endswith("/CONTROLLER_TRACEBACK.txt")]))
    priority = [CFG["result_path"]]
    priority += sorted(name for name in diagnostics if "/subjects/" in name)
    priority += sorted(name for name in metadata_names if name != CFG["result_path"])
    priority += sorted(name for name in diagnostics if "/subjects/" not in name)
    priority = list(dict.fromkeys(priority))
    authentication = {"schema": "p196-z3-width14-original-artifact-authentication-v1",
        "status": "AUTHENTICATED_ORIGINAL_RESULT_AND_RETAINED_BYTES",
        "original": CFG["original"], "result": pin(body(CFG["result_path"])),
        "original_result_status": result["status"], "subjects": authenticated,
        "successful_subjects": sorted(successful),
        "original_native_invocations": result.get("native_invocations"),
        "original_completed_execution_records": invocation_count,
        "original_pending_invocation_starts": [row["module"] for row in result["subjects"]
            if row["status"] == "OFFICIAL_INVOCATION_STARTED" and "execution" not in row],
        "original_invocation_count_qualification": "FINAL_COUNT_FROM_ORIGINAL_RESULT"
            if "native_invocations" in result else
            "FINAL_COUNT_ABSENT_COMPLETED_RECORDS_ONLY_UNKNOWN_STARTS_PRESERVED",
        "original_local_or_interrupted_outcomes_preserved": True,
        "new_native_invocations": 0, "original_artifact_acquisitions": 1,
        "original_zip_opens": 1, "gzip_or_inner_decodes": 0, "object_installations": 0,
        "ledger_changed": False, "canonical_acceptance": False}
    save_json("AUTHENTICATION.json", authentication)
    return priority, sorted(envelopes), authentication

def plan_log_copies(priority, envelopes, start_index=0):
    materialized = OUT / "materialized"
    plans, budget = [], LOG_BYTES
    # Reserve two MiB for the final manifest/authentication/acquisition records.
    maximum = CFG["limits"]["base64_log_bytes"] - 2 * 1024 * 1024
    for name in priority + envelopes:
        data = materialized.joinpath(*name.split("/")).read_bytes()
        limit = CFG["limits"]["object_log_member_bytes"] if name in envelopes else CFG["limits"]["metadata_log_member_bytes"]
        identity = pin(data)
        row = {"path": name, "whole": identity, "original_member": True}
        if len(data) > limit:
            row.update(status="COMPLETE_ORIGINAL_MEMBER_RETAINED_IN_READER_ARTIFACT_ONLY",
                       log_emitted=False, member_log_limit=limit, remaining_log_budget=maximum-budget)
            plans.append(row)
            continue
        parts, byte_cost = [], 0
        selected_index = start_index + len(plans)
        for offset in range(0, max(1, len(data)), CFG["limits"]["part_bytes"]):
            part = data[offset:offset + CFG["limits"]["part_bytes"]]
            number = len(parts)
            record_name = str(selected_index).zfill(3) + "/" + str(number).zfill(3) + ".bin"
            record = {"kind": "selected-original-member-part", "name": record_name,
                      "pin": pin(part), "base64": base64.b64encode(part).decode("ascii")}
            byte_cost += len((MARKER + json.dumps(record, sort_keys=True, separators=(",", ":"))).encode()) + 1
            parts.append({"part": number, "offset": offset, **pin(part)})
        if budget + byte_cost <= maximum:
            row.update(status="PLANNED_EXACT_LOG_COPY", selected_index=selected_index, parts=parts)
            budget += byte_cost
        else:
            row.update(status="COMPLETE_ORIGINAL_MEMBER_RETAINED_IN_READER_ARTIFACT_ONLY",
                       log_emitted=False, member_log_limit=limit, remaining_log_budget=maximum-budget)
        plans.append(row)
    return plans

def emit_planned_copies(plans):
    for row in plans:
        if row["status"] != "PLANNED_EXACT_LOG_COPY":
            continue
        member = (OUT / "materialized").joinpath(*row["path"].split("/")).read_bytes()
        require(pin(member) == row["whole"], "selected retained copy changed")
        for part in row["parts"]:
            payload = member[part["offset"]:part["offset"] + part["bytes"]]
            require(pin(payload) == {key: part[key] for key in ("git_blob", "bytes", "sha256")},
                    "planned original part changed")
            emit("selected-original-member-part",
                 str(row["selected_index"]).zfill(3) + "/" + str(part["part"]).zfill(3) + ".bin",
                 payload)
        row["status"] = "EXACT_ORIGINAL_LOG_COPY_COMPLETE"
        row["log_emitted"] = True
        save_json("ACQUISITION.json", ACQUISITION)

def main():
    global CFG, ACQUISITION, OWNED_OUTPUT
    os.umask(0o077)
    CFG = json.loads((ROOT / "INPUTS.json").read_bytes())
    OUT.mkdir(exist_ok=False)
    OWNED_OUTPUT = True
    resource.setrlimit(resource.RLIMIT_AS, (2147483648, 2147483648))
    resource.setrlimit(resource.RLIMIT_CPU, (120, 120))
    resource.setrlimit(resource.RLIMIT_FSIZE, (128 * 1024 * 1024, 128 * 1024 * 1024))
    check_context()
    ACQUISITION = {"schema": "p196-z3-width14-single-original-artifact-acquisition-v1",
                   "status": "AUTHENTICATING_METADATA", "original": CFG["original"],
                   "reader_run_id": os.environ["GITHUB_RUN_ID"],
                   "reader_run_attempt": 1, "reader_commit": os.environ["GITHUB_SHA"],
                   "started_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
                   "original_acquisition_attempts": 0, "original_zip_opens": 0,
                   "inner_opens": 0, "native_invocations": 0, "old_proof_replays": 0,
                   "kernel_object_keys_recomputed": 0, "ledger_changed": False,
                   "canonical_acceptance": False, "selected_member_parts": []}
    save_json("ACQUISITION.json", ACQUISITION)
    authenticate_metadata()
    data = acquire_once()
    manifest = inspect_once(data)
    manifest_bytes = (OUT / "MEMBERS.json").read_bytes()
    ACQUISITION["member_manifest"] = pin(manifest_bytes)
    discovery = [CFG["result_path"]] + sorted(row["path"] for row in manifest["files"]
        if "/subjects/" in row["path"] and row["path"].endswith(("/STDOUT.txt", "/STDERR.txt")))
    early = plan_log_copies(discovery, [])
    require(early and early[0]["status"] == "PLANNED_EXACT_LOG_COPY",
            "original result must be emitted first")
    ACQUISITION["selected_member_parts"] = early
    ACQUISITION["status"] = "ORIGINAL_ZIP_VERIFIED_RESULT_AND_DIAGNOSTIC_DISCOVERY"
    save_json("ACQUISITION.json", ACQUISITION)
    # These are authenticated archive-member copies, before result interpretation.
    emit_planned_copies(early)
    priority, envelopes, authentication = authenticate_result(manifest)
    later = plan_log_copies([name for name in priority if name not in discovery], envelopes, len(early))
    ACQUISITION["selected_member_parts"].extend(later)
    ACQUISITION["authentication"] = pin((OUT / "AUTHENTICATION.json").read_bytes())
    ACQUISITION["status"] = "ORIGINAL_RESULT_AUTHENTICATED_RETAINING_COPIES"
    save_json("ACQUISITION.json", ACQUISITION)
    emit_planned_copies(later)
    ACQUISITION["status"] = "PASS_DATA_ONLY_EXACT_ORIGINAL_CUSTODY"
    ACQUISITION["ended_utc"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    ACQUISITION["original_zip_log_copies"] = 0
    ACQUISITION["whole_original_zip_retained_in_reader_artifact"] = True
    ACQUISITION["all_original_members_materialized"] = True
    ACQUISITION["reader_artifact_only_members"] = [row["path"] for row in ACQUISITION["selected_member_parts"]
        if not row.get("log_emitted", False)]
    receipt = save_json("ACQUISITION.json", ACQUISITION)
    emit("member-manifest", "MEMBERS.json", manifest_bytes)
    emit("original-result-authentication", "AUTHENTICATION.json", (OUT / "AUTHENTICATION.json").read_bytes())
    emit("acquisition-receipt", "ACQUISITION.json", receipt)
    print("P196_Z3_WIDTH14_DATA_INTAKE_COMPLETE=PASS", flush=True)

if __name__ == "__main__":
    try:
        main()
    except BaseException as exc:
        if OWNED_OUTPUT and OUT.is_dir():
            ACQUISITION["status"] = "FAILED_WITH_ORIGINAL_STATE_PRESERVED"
            ACQUISITION["error_type"] = type(exc).__name__
            # No signed URL, token or exception request object is serialized.
            ACQUISITION["error"] = str(exc)[:1000] if isinstance(exc, RuntimeError) else type(exc).__name__
            raw = save_json("ACQUISITION.json", ACQUISITION)
            try:
                emit("acquisition-failure", "ACQUISITION.json", raw)
            except BaseException:
                pass
        raise SystemExit(1)

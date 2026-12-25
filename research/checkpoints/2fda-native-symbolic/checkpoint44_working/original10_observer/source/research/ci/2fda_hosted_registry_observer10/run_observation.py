#!/usr/bin/env python3
"""Observe immutable original Gate10 artifacts; never execute proof-stage code."""
from pathlib import Path
import base64
import datetime
import hashlib
import json
import os
import shutil
import stat
import subprocess
import sys
import urllib.error
import urllib.parse
import urllib.request
import zlib

REPOSITORY = "taco-jpg/p196-algorithm"
ORIGINAL_SOURCE = "966a79953336884a051b362486f6fb65e64d4d75"
ORIGINAL_RUN = 51766594474
BRANCH = "research/2fda-hosted-registry-observer10"
ROOT = Path(__file__).resolve().parent
PACKET_ROOT = Path("/dev/shm/p196_orbit_hosted_continuation10_2fda1e9ac317")
API = "https://api.github.com/repos/" + REPOSITORY
MAX_REPORT_PART = 2 * 1024 * 1024
DIRECT_REPORT_LIMIT = 4 * 1024 * 1024

def digest(data):
    return hashlib.sha256(data).hexdigest()

def bind(data):
    return {"sha256": digest(data), "bytes": len(data)}

def file_binding(path):
    h = hashlib.sha256()
    size = 0
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1048576), b""):
            h.update(block)
            size += len(block)
    return {"sha256": h.hexdigest(), "bytes": size}

def json_bytes(value):
    return (json.dumps(value, indent=2, ensure_ascii=True) + "\n").encode()

def exact_write(path, data, mode=0o444):
    assert not path.exists() and not path.is_symlink()
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    path.chmod(mode)
    assert path.read_bytes() == data
    return bind(data)

def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def api_bytes(suffix):
    assert suffix.startswith("/") and not suffix.startswith("//")
    request = urllib.request.Request(
        API + suffix,
        headers={"Authorization": "Bearer " + os.environ["GH_TOKEN"],
                 "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28",
                 "User-Agent": "p196-original10-data-observer"})
    with urllib.request.urlopen(request, timeout=60) as response:
        assert response.status == 200
        return response.read()

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def download_original(artifact_id, destination, expected):
    request = urllib.request.Request(
        API + "/actions/artifacts/" + str(artifact_id) + "/zip",
        headers={"Authorization": "Bearer " + os.environ["GH_TOKEN"],
                 "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28",
                 "User-Agent": "p196-original10-data-observer"})
    redirect = {}
    try:
        response = urllib.request.build_opener(NoRedirect()).open(request, timeout=60)
    except urllib.error.HTTPError as error:
        if error.code not in (301, 302, 303, 307, 308):
            raise
        location = error.headers["Location"]
        parsed = urllib.parse.urlparse(location)
        assert parsed.scheme == "https" and parsed.hostname and not parsed.username and not parsed.password
        assert not parsed.fragment
        redirect = {"status": error.code, "download_host": parsed.hostname,
                    "signed_transfer_url_preserved": False}
        # Do not forward API credentials to the signed download URL.
        response = urllib.request.urlopen(
            urllib.request.Request(location, headers={"User-Agent": "p196-original10-data-observer"}),
            timeout=60)
    h = hashlib.sha256()
    size = 0
    assert not destination.exists() and not destination.is_symlink()
    with response, destination.open("xb") as output:
        assert response.status == 200
        while True:
            block = response.read(1048576)
            if not block:
                break
            size += len(block)
            assert size <= expected["artifact_bytes"], "Artifact exceeds frozen official size"
            h.update(block)
            output.write(block)
        output.flush()
        os.fsync(output.fileno())
    destination.chmod(0o444)
    actual = {"sha256": h.hexdigest(), "bytes": size}
    assert actual == {"sha256": expected["artifact_sha256"], "bytes": expected["artifact_bytes"]}
    assert file_binding(destination) == actual
    return {"artifact": actual, "redirect": redirect,
            "retrieval_is_original_artifact_data_only": True, "original_workflow_reinvoked": False}

def export_records(report, records):
    assert not report.exists() and not report.is_symlink()
    report.mkdir(parents=True)
    transport = {"schema": "p196.original10.observer.report-transport.v1",
                 "original_source": ORIGINAL_SOURCE, "original_run": ORIGINAL_RUN,
                 "original_attempt": 1, "records": {}, "lossless": True,
                 "proof_invocations": 0, "acceptance_delta": 0}
    for name, data in sorted(records.items()):
        assert "/" not in name and "\\" not in name
        entry = bind(data)
        if len(data) <= DIRECT_REPORT_LIMIT:
            exact_write(report / name, data)
            entry.update({"encoding": "identity", "file": name})
        else:
            compressed = zlib.compress(data, 9)
            encoded = base64.b64encode(compressed)
            parts = []
            for index, start in enumerate(range(0, len(encoded), MAX_REPORT_PART)):
                part = encoded[start:start + MAX_REPORT_PART]
                part_name = name + ".zlib-base64.part" + str(index).zfill(4)
                exact_write(report / part_name, part)
                parts.append({"file": part_name, **bind(part)})
            assert base64.b64decode(encoded, validate=True) == compressed
            assert zlib.decompress(compressed) == data
            entry.update({"encoding": "zlib-base64-parts", "compressed": bind(compressed),
                          "encoded": bind(encoded), "parts": parts})
        transport["records"][name] = entry
    exact_write(report / "REPORT_TRANSPORT.json", json_bytes(transport))
    return transport

def frozen_packet_bytes(pins):
    transport_raw = (ROOT / "FROZEN_CONTROL_TRANSPORT.json").read_bytes()
    transport_pin = pins["files"]["FROZEN_CONTROL_TRANSPORT.json"]
    assert bind(transport_raw) == {"sha256": transport_pin["sha256"], "bytes": transport_pin["bytes"]}
    transport = json.loads(transport_raw)
    assert transport["schema"] == "p196.lossless-json-packet-transport.v1"
    assert transport["encoding"] == "UTF-8 string concatenation in ascending part index"
    assert transport["whole_standalone_blob_publication_claimed"] is False
    expected = pins["original_frozen_controls"]
    assert transport["packet"] == {key: expected[key] for key in ("blob", "sha256", "bytes")}
    assert expected["bytes"] < 16 * 1024 * 1024
    assert transport["part_count"] == len(transport["parts"]) == 7
    assert transport["accepted_pairs"] == 322
    assert transport["target_count"] == 54 and transport["printed_endpoint_count"] == 130
    chunks = []
    for index, item in enumerate(transport["parts"]):
        assert item["index"] == index
        name = item["path"]
        assert name and "/" not in name and "\\" not in name and name not in (".", "..")
        assert 0 < item["bytes"] <= 1500000
        control = pins["files"]["frozen_controls/" + name]
        assert all(control[key] == item[key] for key in ("blob", "sha256", "bytes"))
        path = ROOT / "frozen_controls" / name
        assert not path.is_symlink() and stat.S_ISREG(path.stat().st_mode)
        data = path.read_bytes()
        assert bind(data) == {"sha256": item["sha256"], "bytes": item["bytes"]}
        assert hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == item["blob"]
        chunks.append(data)
    raw = b"".join(chunks)
    assert bind(raw) == {"sha256": expected["sha256"], "bytes": expected["bytes"]}
    assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == expected["blob"]
    return raw

def main():
    assert len(sys.argv) == 2, "GROUP"
    group = sys.argv[1]
    assert os.environ["GITHUB_REPOSITORY"] == REPOSITORY
    assert os.environ["GITHUB_REF_NAME"] == BRANCH
    assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"
    run_id = os.environ["GITHUB_RUN_ID"]
    assert run_id.isdigit()
    wrapper_commit = os.environ["GITHUB_SHA"]
    assert len(wrapper_commit) == 40 and all(c in "0123456789abcdef" for c in wrapper_commit)
    pins_raw = (ROOT / "observer_pins.json").read_bytes()
    assert digest(pins_raw) == os.environ["OBSERVER_PINS_SHA256"]
    pins = json.loads(pins_raw)
    assert pins["branch"] == BRANCH and pins["repository"] == REPOSITORY
    assert pins["original_source_commit"] == ORIGINAL_SOURCE
    assert pins["original_run_id"] == ORIGINAL_RUN and pins["original_run_attempt"] == 1
    assert group in pins["groups"] and pins["accepted_additions_by_wrapper"] == 0
    for relative, expected in pins["files"].items():
        candidate = ROOT / relative
        assert not candidate.is_symlink() and stat.S_ISREG(candidate.stat().st_mode)
        assert file_binding(candidate) == {"sha256": expected["sha256"], "bytes": expected["bytes"]}
    assert Path(__file__).resolve() == ROOT / "run_observation.py"
    expected = pins["groups"][group]
    assert expected["group"] == group and expected["artifact_bytes"] < 256 * 1024 * 1024
    ram = Path("/dev/shm").resolve()
    base = ram / ("p196-original10-observer-" + run_id + "_1_" + group)
    assert not base.exists() and not base.is_symlink() and base.resolve(strict=False).is_relative_to(ram)
    assert not PACKET_ROOT.exists() and not PACKET_ROOT.is_symlink()
    assert PACKET_ROOT.resolve(strict=False).is_relative_to(ram)
    assert shutil.disk_usage(ram).free >= 1024**3
    base.mkdir()
    invocation = {
        "schema": "p196.original10.hosted-observer-invocation.v1",
        "created_at": now(), "group": group, "wrapper_source_commit": wrapper_commit,
        "wrapper_run_id": int(run_id), "wrapper_run_attempt": 1,
        "wrapper_branch": BRANCH, "original_source_commit": ORIGINAL_SOURCE,
        "original_run_id": ORIGINAL_RUN, "original_run_attempt": 1,
        "artifact": expected, "pins": bind(pins_raw),
        "observer": pins["files"]["original_observer.py"],
        "frozen_controls": pins["original_frozen_controls"],
        "observer_source_review": pins["observer_source_review"],
        "observer_invocation_count": 0, "acceptance_delta": 0,
        "compiler_checker_replay_audit_controller_hydrator_calls": 0,
        "original_proof_runs_redispatched": False}
    exact_write(base / "INVOCATION.json", json_bytes(invocation))
    records = {"INVOCATION.json": json_bytes(invocation), "OBSERVER_PINS.json": pins_raw}
    execution = {
        "schema": "p196.original10.hosted-observer-execution.v1",
        "status": "DATA_ONLY_WRAPPER_STARTED", "started_at": now(), "group": group,
        "original_run_id": ORIGINAL_RUN, "original_run_attempt": 1,
        "original_source_commit": ORIGINAL_SOURCE, "wrapper_source_commit": wrapper_commit,
        "wrapper_run_id": int(run_id), "wrapper_run_attempt": 1,
        "observer_invocation_count": 0, "observer_process_exit_code": None,
        "observer_wall_timeout": False, "acceptance_delta": 0,
        "root_admission_required": True, "original_outcomes_modified": False,
        "compiler_checker_replay_audit_controller_hydrator_calls": 0}
    archive = base / "ORIGINAL_ARTIFACT.zip"
    observer_output = base / "observer_output"
    stdout_path = base / "OBSERVER_STDOUT.log"
    successful = False
    try:
        api_records = {}
        for name, suffix in (
            ("ORIGINAL_RUN_API.json", "/actions/runs/" + str(ORIGINAL_RUN)),
            ("ORIGINAL_JOBS_API.json", "/actions/runs/" + str(ORIGINAL_RUN) + "/jobs?per_page=100"),
            ("ORIGINAL_ARTIFACT_API.json", "/actions/artifacts/" + str(expected["artifact_id"]))):
            raw = api_bytes(suffix)
            exact_write(base / name, raw)
            records[name] = raw
            api_records[name] = json.loads(raw)
        original_run = api_records["ORIGINAL_RUN_API.json"]
        original_jobs = api_records["ORIGINAL_JOBS_API.json"]
        artifact = api_records["ORIGINAL_ARTIFACT_API.json"]
        assert original_run["id"] == ORIGINAL_RUN and original_run["run_attempt"] == 1
        assert original_run["head_sha"] == ORIGINAL_SOURCE and original_run["status"] == "completed"
        assert original_run["conclusion"] == pins["original_run_conclusion"]
        jobs = [x for x in original_jobs["jobs"] if x["id"] == expected["original_job_id"]]
        assert len(jobs) == 1 and jobs[0]["name"] == expected["original_job_name"]
        assert jobs[0]["status"] == "completed" and jobs[0]["conclusion"] == expected["original_job_conclusion"]
        assert original_jobs["total_count"] == len(original_jobs["jobs"]) == 4
        assert artifact["id"] == expected["artifact_id"] and artifact["name"] == expected["artifact_name"]
        assert artifact["size_in_bytes"] == expected["artifact_bytes"]
        assert artifact["digest"] == "sha256:" + expected["artifact_sha256"]
        assert artifact["expired"] is False
        assert artifact["workflow_run"]["id"] == ORIGINAL_RUN
        assert artifact["workflow_run"]["head_sha"] == ORIGINAL_SOURCE
        assert artifact["workflow_run"]["head_branch"] == pins["original_branch"]
        assert artifact["workflow_run"]["repository_id"] == pins["repository_id"]
        execution["download"] = download_original(expected["artifact_id"], archive, expected)
        metadata = {
            "run_id": ORIGINAL_RUN, "run_attempt": 1, "group": group,
            "source_commit": ORIGINAL_SOURCE, "artifact_id": expected["artifact_id"],
            "artifact_name": expected["artifact_name"], "artifact_bytes": expected["artifact_bytes"],
            "artifact_sha256": expected["artifact_sha256"], "original_job_id": expected["original_job_id"],
            "official_runtime_api_bindings": {
                key: bind(records[name]) for key, name in (
                    ("run", "ORIGINAL_RUN_API.json"), ("jobs", "ORIGINAL_JOBS_API.json"),
                    ("artifact", "ORIGINAL_ARTIFACT_API.json"))},
            "new_hosted_data_retrieval": True,
            "prior_managed_or_library_retrieval": expected.get("prior_retrieval"),
            "original_workflow_reinvoked": False}
        metadata_raw = json_bytes(metadata)
        exact_write(base / "ARTIFACT_METADATA.json", metadata_raw)
        records["ARTIFACT_METADATA.json"] = metadata_raw
        PACKET_ROOT.mkdir()
        packet_raw = frozen_packet_bytes(pins)
        exact_write(PACKET_ROOT / "HOSTED_CONTINUATION10_FROZEN_CONTROLS.json", packet_raw)
        command = [sys.executable, str(ROOT / "original_observer.py"), group,
                   str(archive), str(base / "ARTIFACT_METADATA.json"), str(observer_output)]
        execution["observer_command"] = command
        execution["observer_invocation_count"] = 1
        clean_env = {"PATH": os.environ.get("PATH", ""), "LANG": "C.UTF-8", "PYTHONIOENCODING": "utf-8"}
        with stdout_path.open("xb") as stdout:
            try:
                process = subprocess.run(command, cwd=ROOT, env=clean_env,
                                         stdout=stdout, stderr=subprocess.STDOUT,
                                         timeout=1200, check=False)
                execution["observer_process_exit_code"] = process.returncode
            except subprocess.TimeoutExpired:
                execution["observer_wall_timeout"] = True
        stdout_path.chmod(0o444)
        records["OBSERVER_STDOUT.log"] = stdout_path.read_bytes()
        for name in ("ORIGINAL_OBSERVATION.json", "ORIGINAL_COMPACT.json"):
            path = observer_output / name
            if path.exists():
                assert not path.is_symlink() and stat.S_ISREG(path.stat().st_mode)
                records[name] = path.read_bytes()
        assert execution["observer_process_exit_code"] == 0 and not execution["observer_wall_timeout"]
        assert "ORIGINAL_OBSERVATION.json" in records and "ORIGINAL_COMPACT.json" in records
        observation = json.loads(records["ORIGINAL_OBSERVATION.json"])
        compact = json.loads(records["ORIGINAL_COMPACT.json"])
        assert observation["group"] == compact["group"] == group
        assert observation["artifact"] == compact["artifact"] == metadata
        assert observation["accepted_additions_by_this_reader"] == 0
        assert observation["root_acceptance_required"] is True
        assert observation["original_bytes_modified"] is False
        assert observation["archive_full_hash_rechecked_before_exports"] is True
        assert compact["original_terminal_state_synthesized"] is False
        assert file_binding(archive) == {"sha256": expected["artifact_sha256"], "bytes": expected["artifact_bytes"]}
        execution["original_archive_rechecked_after_observer"] = file_binding(archive)
        execution["observer_outputs"] = {
            name: bind(records[name]) for name in ("ORIGINAL_OBSERVATION.json", "ORIGINAL_COMPACT.json")}
        execution["original_master_status"] = observation["original_master_status"]
        execution["reported_persisted_prefix_count"] = len(observation["verified_persisted_prefix"])
        execution["reported_endpoint_count"] = observation["verified_endpoint_count"]
        execution["root_admission_findings_preserved"] = {
            key: observation[key] for key in (
                "binding_findings", "completed_prefix_validation_errors", "artifact_manifest_checks")}
        execution["status"] = "DATA_ONLY_OBSERVER_EXIT0_ORIGINAL_BYTES_PRESERVED"
        successful = True
    except Exception as error:
        execution["status"] = "DATA_ONLY_WRAPPER_FAILED_NO_ACCEPTANCE"
        execution["error_type"] = type(error).__name__
        message = str(error)
        execution["error_message"] = (
            "Transfer or metadata operation failed; sensitive URL details omitted."
            if "http" in message.lower() or "token" in message.lower() else message[:1200])
        if stdout_path.exists() and not stdout_path.is_symlink():
            records.setdefault("OBSERVER_STDOUT.log", stdout_path.read_bytes())
        for name in ("ORIGINAL_OBSERVATION.json", "ORIGINAL_COMPACT.json"):
            path = observer_output / name
            if path.exists() and not path.is_symlink() and path.is_file():
                records.setdefault(name, path.read_bytes())
    finally:
        execution["finished_at"] = now()
        execution["preserved_record_bindings"] = {name: bind(data) for name, data in records.items()}
        execution_raw = json_bytes(execution)
        exact_write(base / "EXECUTION.json", execution_raw)
        records["EXECUTION.json"] = execution_raw
        report = (Path(os.environ["GITHUB_WORKSPACE"]) / "reports/research/TwoFdaOriginal10Observer"
                  / (run_id + "_1") / group)
        transport = export_records(report, records)
        print(json.dumps({"group": group, "status": execution["status"],
                          "observer_process_exit_code": execution["observer_process_exit_code"],
                          "report_transport": bind(json_bytes(transport)), "acceptance_delta": 0}))
    return 0 if successful else 1

if __name__ == "__main__":
    sys.exit(main())

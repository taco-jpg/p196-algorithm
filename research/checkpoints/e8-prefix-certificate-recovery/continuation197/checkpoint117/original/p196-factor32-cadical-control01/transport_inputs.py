#!/usr/bin/env python3
"""Read-only exact Factor32 original generation artifact transport. No encoder, solver or Lean.
Only the GitHub metadata/archive redirect request receives the read-only token.
The signed storage download receives no Authorization header.
"""
from pathlib import Path, PurePosixPath
from datetime import datetime, timezone
import argparse
import hashlib
import json
import os
import re
import signal
import stat
import sys
import urllib.error
import urllib.parse
import urllib.request
import zipfile

def need(ok, message):
    if not ok:
        raise ValueError(message)

def pin_file(path):
    p = Path(path)
    before = p.stat()
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(before.st_size).encode("ascii") + b"\0")
    size = 0
    with p.open("rb") as stream:
        while True:
            block = stream.read(1048576)
            if not block:
                break
            size += len(block)
            sha.update(block)
            git.update(block)
    after = p.stat()
    need(size == before.st_size and
         (before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns) ==
         (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns),
         "file changed during exact readback")
    return {"git_blob": git.hexdigest(), "bytes": size, "sha256": sha.hexdigest()}

def equal_pin(actual, expected):
    return all(actual.get(key) == value for key, value in expected.items())

def save_json(path, value):
    raw = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode("utf-8")
    with Path(path).open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    return pin_file(path)

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def api_request(opener, url, token):
    need(url.startswith("https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/"),
         "unexpected API destination")
    request = urllib.request.Request(url, headers={
        "Authorization": "Bearer " + token,
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "p196-factor32-exact-artifact-intake",
    })
    try:
        return opener.open(request, timeout=60)
    except urllib.error.HTTPError as error:
        if error.code == 302:
            return error
        raise ValueError("GitHub artifact API failed with status " + str(error.code)) from None
    except Exception as error:
        raise ValueError("GitHub artifact API transport failed: " + type(error).__name__) from None

def check_binding(cfg):
    need(cfg["schema"] == "p196.local-factor.solver-descriptor.v1" and
         cfg["status"] == "QUALIFIED_EXACT_FACTOR32_SINGLE_SOLVER",
         "HELD: fresh Factor32 solver descriptor")
    binding = cfg["input_artifact"]
    need(binding["status"] == "QUALIFIED_EXACT_FACTOR32_GENERATION_ARTIFACT",
         "HELD: Factor32 original generation artifact")
    need(binding["repository"] == "taco-jpg/p196-algorithm" and
         binding["generation_attempt_id"] == "r32-u0-t240-terminal12-family-local-factor-inputs-original01",
         "wrong original Factor32 generation")
    need(type(binding["artifact_id"]) is int and binding["artifact_id"] > 0 and
         type(binding["run_id"]) is int and binding["run_id"] > 0 and
         re.fullmatch(r"[0-9a-f]{40}", binding["head_sha"] or "") is not None,
         "unbound original artifact/run identity")
    need(binding["artifact_name"] == "root197-factor32-inputs-" + str(binding["run_id"]) + "-attempt-1",
         "wrong original Factor32 artifact name")
    archive = binding["archive_pin"]
    need(set(archive) == {"bytes", "sha256"} and type(archive["bytes"]) is int and
         0 < archive["bytes"] <= binding["maximum_archive_bytes"] and
         re.fullmatch(r"[0-9a-f]{64}", archive["sha256"]) is not None,
         "unbound exact original archive pin")
    members = binding["exact_members"]
    need(isinstance(members, dict) and set(members) == set(cfg["input_names"].values()),
         "unbound complete selected archive members")
    for key, filename in cfg["input_names"].items():
        row = members[filename]
        need(filename == Path(filename).name and filename not in ("", ".", "..") and
             row["pin"] == cfg["input_pins"][key] and
             isinstance(row["pin"], dict) and set(row["pin"]) == {"git_blob", "bytes", "sha256"} and
             type(row["pin"]["bytes"]) is int and row["pin"]["bytes"] > 0 and
             re.fullmatch(r"[0-9a-f]{40}", row["pin"]["git_blob"]) is not None and
             re.fullmatch(r"[0-9a-f]{64}", row["pin"]["sha256"]) is not None,
             "unbound member identity")
    need(len({row["member"] for row in members.values()}) == len(members),
         "duplicate selected archive member")
    return binding

def extract_exact(archive, binding, inputs):
    with zipfile.ZipFile(archive, "r") as packed:
        rows = packed.infolist()
        need(len(rows) <= binding["maximum_member_count"], "archive member count limit")
        names = [row.filename for row in rows]
        need(len(names) == len(set(names)), "duplicate ZIP member")
        need(sum(row.file_size for row in rows) <= binding["maximum_extracted_bytes"],
             "archive expanded-size limit")
        by_name = {}
        for row in rows:
            name = row.filename
            path = PurePosixPath(name)
            need("\\" not in name and "\0" not in name and not path.is_absolute() and
                 all(part not in ("", ".", "..") for part in path.parts) and
                 path.as_posix() == name.rstrip("/"), "unsafe ZIP member path")
            mode = row.external_attr >> 16
            kind = stat.S_IFMT(mode)
            need(kind in (0, stat.S_IFREG, stat.S_IFDIR) and not (row.flag_bits & 1),
                 "special/encrypted ZIP member")
            by_name[name] = row
        extracted = {}
        for filename, selected in binding["exact_members"].items():
            need(selected["member"] in by_name, "selected original member absent: " + filename)
            row = by_name[selected["member"]]
            need(not row.is_dir() and row.file_size == selected["pin"]["bytes"],
                 "selected member size/type differs")
            target = inputs / filename
            count = 0
            with packed.open(row, "r") as incoming, target.open("xb") as outgoing:
                while True:
                    block = incoming.read(1048576)
                    if not block:
                        break
                    count += len(block)
                    need(count <= selected["pin"]["bytes"], "selected member exceeds exact size")
                    outgoing.write(block)
                outgoing.flush()
                os.fsync(outgoing.fileno())
            need(count == selected["pin"]["bytes"], "short selected member")
            actual = pin_file(target)
            need(actual == selected["pin"], "selected original member identity differs: " + filename)
            target.chmod(0o444)
            extracted[filename] = actual
    return extracted

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--descriptor", required=True)
    parser.add_argument("--evidence-dir", required=True)
    parser.add_argument("--inputs-dir", required=True)
    args = parser.parse_args()
    evidence, inputs = Path(args.evidence_dir).resolve(), Path(args.inputs_dir).resolve()
    evidence.mkdir(parents=True, exist_ok=False)
    inputs.mkdir(parents=True, exist_ok=False)
    receipt = {"schema": "p196.exact-preparation-artifact-transport.v1",
               "status": "PRECHECK_NO_DOWNLOAD", "encoder_calls": 0, "solver_calls": 0,
               "started_utc": datetime.now(timezone.utc).isoformat()}
    code = 2
    def interrupted(signum, _frame):
        raise InterruptedError("transport interrupted by signal " + str(signum))
    signal.signal(signal.SIGTERM, interrupted)
    try:
        descriptor = Path(args.descriptor).resolve()
        need(descriptor.stat().st_size <= 2097152, "oversized descriptor")
        cfg = json.loads(descriptor.read_text(encoding="utf-8"))
        own_pin = pin_file(Path(__file__).resolve())
        need(own_pin == cfg["input_transport"]["pin"], "transport source identity differs")
        binding = check_binding(cfg)
        receipt["binding"] = binding
        receipt["descriptor_pin"] = pin_file(descriptor)
        receipt["transport_source_pin"] = own_pin
        token = os.environ.pop("GH_TOKEN", "")
        need(bool(token), "read-only GitHub artifact token absent")
        opener = urllib.request.build_opener(NoRedirect())
        api = "https://api.github.com/repos/" + binding["repository"] + "/actions/artifacts/" + str(binding["artifact_id"])
        with api_request(opener, api, token) as response:
            need(response.status == 200, "artifact metadata HTTP status")
            metadata_raw = response.read(2097153)
        need(len(metadata_raw) <= 2097152, "oversized artifact metadata")
        metadata = json.loads(metadata_raw)
        need(metadata["id"] == binding["artifact_id"] and
             metadata["name"] == binding["artifact_name"] and metadata["expired"] is False and
             metadata["size_in_bytes"] == binding["archive_pin"]["bytes"] and
             metadata["digest"] == "sha256:" + binding["archive_pin"]["sha256"] and
             metadata["workflow_run"]["id"] == binding["run_id"] and
             metadata["workflow_run"]["head_sha"] == binding["head_sha"],
             "original artifact API identity differs")
        with (evidence / "ARTIFACT_METADATA.json").open("xb") as stream:
            stream.write(metadata_raw)
            stream.flush()
            os.fsync(stream.fileno())
        receipt["metadata_pin"] = pin_file(evidence / "ARTIFACT_METADATA.json")
        with api_request(opener, api + "/zip", token) as response:
            need(response.status == 302, "archive API did not return original redirect")
            storage_url = response.headers.get("Location", "")
        token = ""
        url = urllib.parse.urlsplit(storage_url)
        need(url.scheme == "https" and url.hostname and not url.username and not url.password and
             not url.fragment, "invalid authenticated artifact redirect")
        archive = evidence / "input-artifact.zip"
        request = urllib.request.Request(storage_url, headers={
            "User-Agent": "p196-factor32-exact-artifact-intake"})
        try:
            response = opener.open(request, timeout=60)
        except Exception as error:
            raise ValueError("artifact storage transport failed: " + type(error).__name__) from None
        count = 0
        with response, archive.open("xb") as stream:
            need(response.status == 200, "artifact storage HTTP status")
            while True:
                try:
                    block = response.read(1048576)
                except Exception as error:
                    raise ValueError("artifact storage read failed: " + type(error).__name__) from None
                if not block:
                    break
                count += len(block)
                need(count <= binding["archive_pin"]["bytes"], "archive exceeds exact byte count")
                stream.write(block)
            stream.flush()
            os.fsync(stream.fileno())
        need(count == binding["archive_pin"]["bytes"], "short original archive download")
        archive_pin = pin_file(archive)
        need(equal_pin(archive_pin, binding["archive_pin"]), "original archive digest differs")
        archive.chmod(0o444)
        receipt["archive_pin"] = archive_pin
        receipt["extracted_files"] = extract_exact(archive, binding, inputs)
        receipt.update(status="VERIFIED_EXACT_PREPARATION_ARTIFACT",
                       storage_request_authorization_header=False,
                       source_archive_retained=True, archive_path=str(archive),
                       token_removed_from_transport_environment=True)
        code = 0
    except BaseException as error:
        receipt.update(status="UNKNOWN_INPUT_TRANSPORT_NO_SOLVER",
                       error_type=type(error).__name__, error=str(error))
    finally:
        receipt["ended_utc"] = datetime.now(timezone.utc).isoformat()
        try:
            pin = save_json(evidence / "INPUT_TRANSPORT.json", receipt)
            print(json.dumps({"status": receipt["status"], "receipt": pin,
                              "encoder_calls": 0, "solver_calls": 0}), flush=True)
        except BaseException as error:
            print(json.dumps({"status": "UNKNOWN_TRANSPORT_EXPORT_FAILURE_NO_SOLVER",
                              "error_type": type(error).__name__}), flush=True)
            code = 2
    return code

if __name__ == "__main__":
    sys.exit(main())

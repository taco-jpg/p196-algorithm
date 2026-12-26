#!/usr/bin/env python3
"""Authenticate one pinned original237 ZIP and its exact complete member inventory."""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import stat
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile

sys.dont_write_bytecode = True
REPOSITORY = "taco-jpg/p196-algorithm"
RUNTIME = "serotine90-thirteen-post220-streamed"
ORIGINAL = {
    "source_commit": "e8403346fad64923719fb5bbada01cb3fcceda06",
    "run_id": 51934057440,
    "job_id": 160569420275,
    "run_attempt": 1,
    "artifact": {
        "id": 17906942833,
        "name": "serotine90-original233-data-evidence-51934057440-1",
        "bytes": 1642941145,
        "sha256": "19359a9baee5967aed12048ed9808a947e21310eb038a7279fc0ffbc6ec7ed32"
    }
}
BINDING_PIN = {
    "bytes": 8783257,
    "computed_git_blob": "64141d3b65b30e92db82f3f0f3c82d345f688d57",
    "sha256": "a2c7d3fdee8b413dbabcacbf028743d31ce102d02e5d9651588f6222866dedbb"
}
EXPECTED_PAYLOADS = 20810
MAX_SECONDS = 290
MAX_EXPANDED_BYTES = 16 * 1024 ** 3

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def record(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "computed_git_blob": hashlib.sha1(
                b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def unique_object(items):
    result = {}
    for key, value in items:
        require(key not in result, "Duplicate JSON object key")
        result[key] = value
    return result

def canonical_name(name):
    require(isinstance(name, str) and name and "\0" not in name and "\\" not in name,
            "Unsafe ZIP member spelling")
    path = PurePosixPath(name)
    require(not path.is_absolute() and path.as_posix() == name
            and all(part not in ("", ".", "..") and ":" not in part for part in path.parts),
            "Noncanonical ZIP member path: " + name)
    return path

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def main():
    tmp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    root = Path(os.environ["GITHUB_WORKSPACE"]).resolve(strict=True)
    require(os.environ.get("RUNNER_ENVIRONMENT") == "github-hosted"
            and os.environ.get("RUNNER_OS") == "Linux"
            and str(tmp).startswith("/home/runner/work/")
            and str(root).startswith("/home/runner/work/"),
            "Only isolated Linux GitHub-hosted storage is allowed")
    token = os.environ["GH_TOKEN"]
    require(bool(token), "Read-only artifact credential is absent")
    receipt_path = tmp / (RUNTIME + "-original237-download.json")
    metadata_path = tmp / (RUNTIME + "-original237-artifact-metadata.json")
    zip_path = tmp / (RUNTIME + "-original237.zip")
    directory = tmp / (RUNTIME + "-compiled237-donor")
    require(all(not p.exists() and not p.is_symlink()
                for p in (receipt_path, metadata_path, zip_path, directory)),
            "Original237 download destination already exists")
    deadline = time.monotonic() + MAX_SECONDS
    state = {"schema": "p196-original237-authenticated-download-v1", "status": "STARTED",
             "source_commit": os.environ["GITHUB_SHA"], "original": ORIGINAL,
             "archive_acquisitions": 0, "member_bytes_rewritten": 0,
             "case_aliases_synthesized": 0, "ledger_entries_synthesized": 0}
    def save():
        receipt_path.write_text(json.dumps(state, indent=2) + "\n")
    def remaining():
        left = deadline - time.monotonic()
        require(left > 0, "Original237 download/extraction deadline expired")
        return min(30, left)
    save()
    try:
        headers = {"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
                   "X-GitHub-Api-Version": "2022-11-28"}
        api = "https://api.github.com/repos/" + REPOSITORY + "/actions/artifacts/" + str(ORIGINAL["artifact"]["id"])
        with urllib.request.urlopen(urllib.request.Request(api, headers=headers),
                                    timeout=remaining()) as response:
            metadata_raw = response.read(1024 * 1024 + 1)
        require(len(metadata_raw) <= 1024 * 1024, "Artifact metadata exceeds its bound")
        metadata = json.loads(metadata_raw.decode("utf-8"), object_pairs_hook=unique_object)
        artifact = ORIGINAL["artifact"]
        require(metadata["id"] == artifact["id"] and metadata["name"] == artifact["name"]
                and metadata["size_in_bytes"] == artifact["bytes"]
                and metadata["digest"] == "sha256:" + artifact["sha256"]
                and metadata["expired"] is False
                and metadata["workflow_run"]["id"] == ORIGINAL["run_id"]
                and metadata["workflow_run"]["head_sha"] == ORIGINAL["source_commit"],
                "The exact original237 artifact metadata differs")
        metadata_path.write_bytes(metadata_raw)
        state["artifact_metadata"] = record(metadata_raw)
        opener = urllib.request.build_opener(NoRedirect())
        state["archive_acquisitions"] = 1
        save()
        try:
            response = opener.open(urllib.request.Request(api + "/zip", headers=headers),
                                   timeout=remaining())
            response.close()
            raise RuntimeError("Artifact ZIP endpoint did not return a redirect")
        except urllib.error.HTTPError as redirect:
            require(redirect.code in (301, 302, 303, 307, 308),
                    "Artifact ZIP redirect failed: " + str(redirect.code))
            location = redirect.headers["Location"]
            redirect.close()
        signed = urllib.parse.urlsplit(location)
        require(signed.scheme == "https" and signed.hostname
                and signed.username is None and signed.password is None,
                "Artifact redirect is not an HTTPS download")
        digest, byte_count = hashlib.sha256(), 0
        # The API credential is deliberately not forwarded to the storage host.
        with urllib.request.urlopen(urllib.request.Request(location), timeout=remaining()) as response:
            with zip_path.open("xb") as output:
                while True:
                    remaining()
                    chunk = response.read(1024 * 1024)
                    if not chunk:
                        break
                    byte_count += len(chunk)
                    require(byte_count <= artifact["bytes"], "Original ZIP exceeds its exact byte size")
                    digest.update(chunk)
                    output.write(chunk)
        require(byte_count == artifact["bytes"] and digest.hexdigest() == artifact["sha256"],
                "Original237 ZIP bytes/SHA256 differ")
        state["archive"] = {"path": zip_path.name, "bytes": byte_count, "sha256": digest.hexdigest()}
        state["status"] = "EXACT_ORIGINAL237_ZIP_VERIFIED"
        save()
        with zipfile.ZipFile(zip_path) as archive:
            entries, all_names, total = {}, set(), 0
            for info in archive.infolist():
                remaining()
                require(info.filename == info.orig_filename, "Truncated ZIP member name")
                spelling = info.filename[:-1] if info.is_dir() else info.filename
                canonical_name(spelling)
                require(spelling not in all_names, "Duplicate ZIP member path: " + spelling)
                all_names.add(spelling)
                mode = info.external_attr >> 16
                kind = stat.S_IFMT(mode)
                require(kind in (0, stat.S_IFDIR if info.is_dir() else stat.S_IFREG),
                        "Special or symlink ZIP member: " + spelling)
                require(not (info.flag_bits & 1), "Encrypted ZIP member")
                if info.is_dir():
                    continue
                require(info.file_size >= 0 and info.compress_size >= 0,
                        "Negative ZIP size")
                entries[spelling] = info
                total += info.file_size
            require(len(entries) == EXPECTED_PAYLOADS + 1
                    and total <= MAX_EXPANDED_BYTES
                    and shutil.disk_usage(tmp).free >= total + 512 * 1024 ** 2,
                    "Original237 complete file count or isolated storage bound differs")
            for name in entries:
                require(not any(parent.as_posix() in entries
                                for parent in PurePosixPath(name).parents
                                if parent.as_posix() != "."),
                        "File/directory ZIP path collision")
            require("artifact-bindings.json" in entries
                    and entries["artifact-bindings.json"].file_size == BINDING_PIN["bytes"],
                    "Original binding member is absent or has a different size")
            binding_raw = archive.read(entries["artifact-bindings.json"])
            require(record(binding_raw) == BINDING_PIN, "Original raw binding bytes differ")
            binding = json.loads(binding_raw.decode("utf-8"), object_pairs_hook=unique_object)
            files = binding["files"]
            require(isinstance(files, dict) and len(files) == EXPECTED_PAYLOADS
                    and set(entries) == set(files) | {"artifact-bindings.json"}
                    and binding["source_commit"] == ORIGINAL["source_commit"]
                    and str(binding["run_id"]) == str(ORIGINAL["run_id"])
                    and str(binding["run_attempt"]) == str(ORIGINAL["run_attempt"])
                    and binding.get("custody_errors") == [],
                    "Original237 exact bound inventory differs; no missing case alias is manufactured")
            directory.mkdir()
            (directory / "artifact-bindings.json").write_bytes(binding_raw)
            for name, identity in sorted(files.items()):
                remaining()
                canonical_name(name)
                require(isinstance(identity, dict) and set(identity) == {"bytes", "sha256"}
                        and entries[name].file_size == identity["bytes"],
                        "Original bound member size differs: " + name)
                destination = directory.joinpath(*PurePosixPath(name).parts)
                destination.parent.mkdir(parents=True, exist_ok=True)
                digest, count = hashlib.sha256(), 0
                with archive.open(entries[name]) as source, destination.open("xb") as output:
                    while True:
                        remaining()
                        chunk = source.read(1024 * 1024)
                        if not chunk:
                            break
                        count += len(chunk)
                        require(count <= identity["bytes"], "Expanded original member exceeds its bound")
                        digest.update(chunk)
                        output.write(chunk)
                require(count == identity["bytes"] and digest.hexdigest() == identity["sha256"],
                        "Original237 bound member bytes differ: " + name)
            actual = set()
            for path in directory.rglob("*"):
                require(not path.is_symlink(), "Symlink after original extraction")
                if path.is_file():
                    actual.add(path.relative_to(directory).as_posix())
                else:
                    require(path.is_dir(), "Special file after original extraction")
            require(actual == set(entries), "Extracted original237 inventory differs")
        state.update({"status": "EXACT_ORIGINAL237_ZIP_AND_COMPLETE_MEMBERS_VERIFIED",
                      "directory": directory.name, "original_binding": BINDING_PIN,
                      "bound_payloads": EXPECTED_PAYLOADS, "total_files": EXPECTED_PAYLOADS + 1,
                      "expanded_bytes": total, "exact_case_sensitive_inventory": True,
                      "instruction_files_synthesized": 0})
        save()
        print(json.dumps({"status": state["status"], "artifact_id": artifact["id"],
                          "zip_bytes": byte_count, "zip_sha256": artifact["sha256"],
                          "bound_payloads": EXPECTED_PAYLOADS, "case_aliases_synthesized": 0},
                         sort_keys=True))
    except BaseException as error:
        state["failed_at"] = state["status"]
        state["status"] = "FAILED_CLOSED"
        state["failure"] = {"type": type(error).__name__, "message": str(error)}
        save()
        raise

if __name__ == "__main__":
    main()

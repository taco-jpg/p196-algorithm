#!/usr/bin/env python3
"""Authenticate one original247 carrier; retain its unchanged original239 and423 views."""
import base64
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
RUNTIME = "serotine90-ten-four-eighteen-nine-nine-source"
CARRIER_SPEC_BLOB = "ff816dc39c016e2a2674e6a7d3aa1238514080ef"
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

_SPEC_PATH = Path(__file__).resolve(strict=True).parent / "original247-spec.json"
require(_SPEC_PATH.is_file() and not _SPEC_PATH.is_symlink(), "Missing immutable original247 specification")
_SPEC_RAW = _SPEC_PATH.read_bytes()
require(len(_SPEC_RAW) <= 4 * 1024 * 1024 and record(_SPEC_RAW)["computed_git_blob"] == CARRIER_SPEC_BLOB,
        "Original247 specification differs")
SPEC = json.loads(_SPEC_RAW.decode("utf-8"), object_pairs_hook=unique_object)
ORIGINAL = SPEC["original247"]
BINDING_PIN = SPEC["binding"]
EXPECTED_PAYLOADS = SPEC["expected_payloads"]
require(EXPECTED_PAYLOADS == 22818 and SPEC["expected_total_files"] == 22819
        and len(SPEC["expected_missing"]) == 518 and SPEC["original239_files"] == 22643
        and SPEC["current247_acquisitions"] == 1 and SPEC["original239_acquisitions"] == 0,
        "Original247 exact transport scope differs")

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

def validate_retained_inputs(directory, binding, remaining):
    """Validate real nested views; this function performs no acquisition or installation."""
    prefix = SPEC["original239_prefix"]
    files = binding["files"]
    parent_name = prefix + "artifact-bindings.json"
    require(parent_name in files and files[parent_name] == {
                "bytes": SPEC["original239_binding"]["bytes"],
                "sha256": SPEC["original239_binding"]["sha256"]},
            "Original247 does not bind the exact original239 raw binding")
    parent_path = directory.joinpath(*canonical_name(parent_name).parts)
    require(parent_path.is_file() and not parent_path.is_symlink()
            and parent_path.stat().st_size == SPEC["original239_binding"]["bytes"],
            "Nested original239 binding file differs")
    parent_raw = parent_path.read_bytes()
    require(record(parent_raw) == SPEC["original239_binding"], "Nested original239 binding bytes differ")
    parent = json.loads(parent_raw.decode("utf-8"), object_pairs_hook=unique_object)
    parent_files = parent["files"]
    old = SPEC["original239"]
    require(len(parent_files) == SPEC["original239_files"] - 1
            and parent["source_commit"] == old["source_commit"]
            and str(parent["run_id"]) == str(old["run_id"])
            and str(parent["run_attempt"]) == str(old["run_attempt"])
            and parent["missing"] == [] and parent["custody_errors"] == [],
            "Retained original239 complete binding differs")
    nested = {name[len(prefix):]: pin for name, pin in files.items() if name.startswith(prefix)}
    expected_nested = {**parent_files, "artifact-bindings.json": {
        "bytes": len(parent_raw), "sha256": hashlib.sha256(parent_raw).hexdigest()}}
    require(nested == expected_nested and len(nested) == SPEC["original239_files"],
            "Original247's nested original239 view is incomplete or rewritten")
    require(binding["original239_artifact"] == old["artifact"]
            and binding["original239_complete"] is True
            and binding["original239_verified_zip_fallback"] is None
            and binding["native_acceptance_claimed_by_collector"] is False
            and binding["preserved_original_view_prefixes"]["original239"] == prefix,
            "Original247 is not the complete failed-before-Lean transport")
    require(not set(SPEC["expected_missing"]) & set(files),
            "Original247 unexpectedly contains a recorded absent current product or receipt")
    for name, expected in SPEC["original247_fixed_source_files"].items():
        remaining()
        require(name in files, "Original247 omits a fixed historical source: " + name)
        path = directory.joinpath(*canonical_name(name).parts)
        require(path.is_file() and not path.is_symlink(), "Fixed original247 source redirected")
        raw = path.read_bytes()
        require(record(raw)["computed_git_blob"] == expected
                and {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()} == files[name],
                "Fixed original247 source differs: " + name)
    zip_name = SPEC["original423_zip_member"]
    metadata_name = SPEC["original423_metadata_member"]
    expected_zip = SPEC["original423_zip"]
    require(files[zip_name] == {"bytes": expected_zip["bytes"], "sha256": expected_zip["sha256"]}
            and files[metadata_name]["bytes"] <= 4 * 1024 * 1024,
            "Original247 lacks the exact retained423 publication")
    zip_path = directory.joinpath(*canonical_name(zip_name).parts)
    metadata_path = directory.joinpath(*canonical_name(metadata_name).parts)
    require(zip_path.is_file() and not zip_path.is_symlink()
            and metadata_path.is_file() and not metadata_path.is_symlink(),
            "Retained423 publication path is redirected")
    raw_zip = zip_path.read_bytes()
    raw_metadata = metadata_path.read_bytes()
    require(record(raw_zip) == expected_zip, "Retained423 ZIP raw/Git/SHA identity differs")
    row = json.loads(raw_metadata.decode("utf-8"), object_pairs_hook=unique_object)
    require(row["sha"] == expected_zip["computed_git_blob"] and row["encoding"] == "base64"
            and row["size"] == expected_zip["bytes"] and isinstance(row["content"], str),
            "Retained423 original Git metadata differs")
    encoded = row["content"].replace("\n", "")
    decoded = base64.b64decode(encoded, validate=True)
    require(base64.b64encode(decoded).decode("ascii") == encoded and decoded == raw_zip,
            "Retained423 metadata does not encode the SAME published ZIP")
    return {
        "original239": {
            "source": "AUTHENTICATED_ORIGINAL247_MEMBER_VIEW", "relative_path": prefix,
            "binding": record(parent_raw), "files": len(nested), "original_provider_acquisitions": 0},
        "original423": {
            "source": "AUTHENTICATED_ORIGINAL247_RETAINED_PUBLICATION",
            "repository": REPOSITORY, "member": zip_name, "metadata_member": metadata_name,
            "published_zip": expected_zip, "raw_blob_metadata": record(raw_metadata),
            "original_provider_acquisitions": 0, "git_blob_acquisitions": 0,
            "original_proof_executions": 0}}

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
    receipt_path = tmp / (RUNTIME + "-original247-download.json")
    metadata_path = tmp / (RUNTIME + "-original247-artifact-metadata.json")
    zip_path = tmp / (RUNTIME + "-original247.zip")
    directory = tmp / (RUNTIME + "-original247-donor")
    require(all(not p.exists() and not p.is_symlink()
                for p in (receipt_path, metadata_path, zip_path, directory)),
            "Original247 download destination already exists")
    deadline = time.monotonic() + MAX_SECONDS
    state = {"schema": "p196-original247-authenticated-download-v1", "status": "STARTED",
             "source_commit": os.environ["GITHUB_SHA"], "original": ORIGINAL,
             "archive_acquisitions": 0, "current247_acquisitions": 0,
             "original239_acquisitions": 0, "original423_provider_acquisitions": 0,
             "original423_git_blob_acquisitions": 0, "member_bytes_rewritten": 0,
             "case_aliases_synthesized": 0, "ledger_entries_synthesized": 0}
    def save():
        receipt_path.write_text(json.dumps(state, indent=2) + "\n")
    def remaining():
        left = deadline - time.monotonic()
        require(left > 0, "Original247 download/extraction deadline expired")
        return min(30, left)
    save()
    try:
        headers = {"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
                   "X-GitHub-Api-Version": "2022-11-28"}
        api = "https://api.github.com/repos/" + REPOSITORY + "/actions/artifacts/" + str(ORIGINAL["artifact"]["id"])
        authenticated_opener = urllib.request.build_opener(urllib.request.ProxyHandler({}), NoRedirect())
        with authenticated_opener.open(urllib.request.Request(api, headers=headers),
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
                "The exact original247 artifact metadata differs")
        metadata_path.write_bytes(metadata_raw)
        state["artifact_metadata"] = record(metadata_raw)
        opener = urllib.request.build_opener(urllib.request.ProxyHandler({}), NoRedirect())
        state["archive_acquisitions"] = 1
        state["current247_acquisitions"] = 1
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
                "Original247 ZIP bytes/SHA256 differ")
        archive_stat = zip_path.lstat()
        require(stat.S_ISREG(archive_stat.st_mode) and not zip_path.is_symlink(),
                "The verified original247 ZIP changed file kind")
        state["archive"] = {"path": zip_path.name, "bytes": byte_count, "sha256": digest.hexdigest()}
        state["verified_zip_stat"] = {
            "dev": archive_stat.st_dev, "ino": archive_stat.st_ino, "mode": archive_stat.st_mode,
            "size": archive_stat.st_size, "mtime_ns": archive_stat.st_mtime_ns,
            "ctime_ns": archive_stat.st_ctime_ns}
        state["archive_hash_verified"] = True
        state["status"] = "EXACT_ORIGINAL247_ZIP_VERIFIED"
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
                    "Original247 complete file count or isolated storage bound differs")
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
                    and binding.get("schema") == SPEC["expected_binding_schema"]
                    and binding.get("copied_files") == EXPECTED_PAYLOADS
                    and binding.get("custody_errors") == SPEC["expected_custody_errors"]
                    and binding.get("missing") == SPEC["expected_missing"],
                    "Original247 exact bound inventory differs; no missing case alias is manufactured")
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
                        "Original247 bound member bytes differ: " + name)
            actual = set()
            for path in directory.rglob("*"):
                require(not path.is_symlink(), "Symlink after original extraction")
                if path.is_file():
                    actual.add(path.relative_to(directory).as_posix())
                else:
                    require(path.is_dir(), "Special file after original extraction")
            require(actual == set(entries), "Extracted original247 inventory differs")
        retained = validate_retained_inputs(directory, binding, remaining)
        state.update(retained)
        state.update({"status": "EXACT_ORIGINAL247_ZIP_AND_COMPLETE_MEMBERS_VERIFIED",
                      "directory": directory.name, "original_binding": BINDING_PIN,
                      "bound_payloads": EXPECTED_PAYLOADS, "total_files": EXPECTED_PAYLOADS + 1,
                      "expanded_bytes": total, "exact_case_sensitive_inventory": True,
                      "instruction_files_synthesized": 0})
        save()
        print(json.dumps({"status": state["status"], "artifact_id": artifact["id"],
                          "zip_bytes": byte_count, "zip_sha256": artifact["sha256"],
                          "bound_payloads": EXPECTED_PAYLOADS, "case_aliases_synthesized": 0,
                          "current247_acquisitions": 1, "original239_acquisitions": 0,
                          "original423_provider_acquisitions": 0, "original423_git_blob_acquisitions": 0},
                         sort_keys=True))
    except BaseException as error:
        state["failed_at"] = state["status"]
        state["status"] = "FAILED_CLOSED"
        state["failure"] = {"type": type(error).__name__, "message": str(error)}
        save()
        raise

if __name__ == "__main__":
    main()

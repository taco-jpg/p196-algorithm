#!/usr/bin/env python3
"""Publish authenticated original PROFILE bytes in a new transport container."""
import sys
sys.dont_write_bytecode = True

import base64
import gzip
import hashlib
import importlib.util
import io
import json
import os
import re
import stat
import tarfile
import time
import urllib.error
import urllib.request
import zlib
from pathlib import Path, PurePosixPath

REPOSITORY = "taco-jpg/p196-algorithm"
PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-sixth-continuation"
EXPORTER = PACKET + "/publish_existing_carrier.py"
DONOR_NAME = "serotine90-two-seven-seven-seven-sixth-continuation-donor"
ANCHOR_ROOT = "research/checkpoints/serotine90-zero-gap-predecessor/original-profile-carrier"
API = "https://api.github.com/repos/" + REPOSITORY + "/git/blobs"
CAP_BYTES = 95_000_000
CHUNK_BYTES = 4_194_304
MEMBER_LIMIT = 67_108_864
TIME_BUDGET_SECONDS = 270
SCHEMA = "p196-original-profile-carrier-v1"
RESULT_LABEL = "P196_ORIGINAL_PROFILE_CARRIER_PUBLICATION"
MANIFEST_LABEL = "P196_ORIGINAL_PROFILE_CARRIER_MANIFEST_GIT_BLOB"
EXPECTED = {
    "continuation": ("322f1e9450bb1cb1744d59d3c9005bbe96b0c550",
                     51796185368, 17852063119, 839,
                     227423, "60bcbeae07f8abec4c038eb1e2c1264261c66733281bd4feb7c44c203ced99bf"),
    "profiles": ("025faf2dfaa4ee9560bcbc4c6577b56ae3ec592d",
                 51793894447, 17852460183, 758,
                 196408, "b7b3d5f42b36ba40bb2d5a9cbbd3f1ae3842a582b060123d9355ab645f2045b2"),
    "ng_history": ("fb47878abb19d971c2d75ea063bda790594bad90",
                   51775428889, 17844940323, 653,
                   160836, "a3ec24e64438ce08afd79bced1b0b5fdd92757f67b0f9e4c7058bee2817aa772"),
}
DEADLINE = time.monotonic() + TIME_BUDGET_SECONDS


class CarrierError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise CarrierError(message)


def time_left():
    left = DEADLINE - time.monotonic()
    require(left > 0, "Transport time budget exhausted")
    return left


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()


def identity(data):
    return {"bytes": len(data), "sha256": sha256(data)}


def check_pin(data, pin, label):
    require(type(pin.get("bytes")) is int and pin["bytes"] >= 0, label + ": invalid byte count")
    require(re.fullmatch(r"[0-9a-f]{64}", pin.get("sha256", "")) is not None,
            label + ": invalid SHA256")
    require(identity(data) == {"bytes": pin["bytes"], "sha256": pin["sha256"]},
            label + ": original identity mismatch")


def member_name(name):
    require(isinstance(name, str) and name not in ("", ".", "..")
            and "\0" not in name and "\\" not in name,
            "Invalid original member name")
    path = PurePosixPath(name)
    require(not path.is_absolute() and path.as_posix() == name
            and all(part not in ("", ".", "..") for part in path.parts),
            "Noncanonical original member path")
    return name


def regular_file(path):
    mode = path.lstat().st_mode
    require(stat.S_ISREG(mode) and not path.is_symlink(), "Expected a regular source file")
    return path.read_bytes()


def directory(path):
    mode = path.lstat().st_mode
    require(stat.S_ISDIR(mode) and not path.is_symlink(), "Expected an ordinary directory")


def exact_tree(root, names):
    """Reject symlinks, special files and any unbound file or directory."""
    allowed = set()
    for name in names:
        parts = PurePosixPath(member_name(name)).parts
        allowed.update("/".join(parts[:i]) for i in range(1, len(parts)))
    found = set()
    stack = [(root, "")]
    while stack:
        time_left()
        current, prefix = stack.pop()
        directory(current)
        with os.scandir(current) as entries:
            for entry in entries:
                relative = prefix + entry.name
                member_name(relative)
                require(not entry.is_symlink(), "Symlink in original PROFILE subtree")
                mode = entry.stat(follow_symlinks=False).st_mode
                if stat.S_ISDIR(mode):
                    require(relative in allowed, "Unbound directory in original PROFILE subtree")
                    stack.append((Path(entry.path), relative + "/"))
                else:
                    require(stat.S_ISREG(mode), "Special file in original PROFILE subtree")
                    require(relative in names, "Unbound file in original PROFILE subtree")
                    found.add(relative)
    require(found == set(names), "Incomplete original PROFILE subtree")


def original_spec(spec, tag):
    metadata = spec["metadata"]
    source, run, artifact, count, size, digest = EXPECTED[tag]
    require((metadata["source_commit"], metadata["run_id"], metadata["id"],
             metadata["binding_count"]) == (source, run, artifact, count),
            "Wrong original " + tag + " producer")
    require(metadata["run_attempt"] == 1
            and metadata["binding_pin"] == {"bytes": size, "sha256": digest},
            "Wrong original " + tag + " binding")
    require(set(spec["keys"]) == set(spec["modules"])
            and all(re.fullmatch(r"[0-9a-f]{64}", key) for key in spec["keys"].values()),
            "Incomplete original " + tag + " accepted-key map")
    return metadata


def load_payload(donor_argument):
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "Unexpected repository")
    workspace = Path(os.environ["GITHUB_WORKSPACE"]).resolve(strict=True)
    require(Path(__file__).resolve(strict=True) == workspace / EXPORTER,
            "Unexpected exporter source path")
    expected_donor = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True) / DONOR_NAME
    donor = Path(os.path.abspath(donor_argument))
    require(donor == expected_donor, "Unexpected original donor path")
    directory(donor)
    directory(donor / "original")
    profile_directory = donor / "original" / "profiles"
    directory(profile_directory)
    manifest_raw = regular_file(workspace / PACKET / "candidate-inputs.json")
    manifest = json.loads(manifest_raw)
    intake_path = workspace / PACKET / "restore_inputs.py"
    intake_raw = regular_file(intake_path)
    require(git_blob(intake_raw) == manifest["restorer_source_git_blob"],
            "Intake source differs from its frozen manifest pin")
    module_spec = importlib.util.spec_from_file_location("profile_carrier_original_intake", intake_path)
    require(module_spec is not None and module_spec.loader is not None, "Cannot load authority constants")
    module = importlib.util.module_from_spec(module_spec)
    sys.modules[module_spec.name] = module
    module_spec.loader.exec_module(module)
    specs = {
        "continuation": module.CONTINUATION_PRODUCER,
        "profiles": module.PROFILE_PRODUCER,
        "ng_history": module.NG_PRODUCER,
    }
    metadata = {tag: original_spec(spec, tag) for tag, spec in specs.items()}
    require([len(specs[tag]["modules"]) for tag in specs] == [1, 5, 3],
            "Wrong original producer scopes")
    require(module.LEDGER == "lean/.lake/kernel-replay-ok.json", "Unexpected ledger path")

    def read_pinned(path, pin, label):
        time_left()
        require(type(pin.get("bytes")) is int and 0 <= pin["bytes"] < MEMBER_LIMIT,
                label + ": original member exceeds strict size bound")
        require(path.lstat().st_size == pin["bytes"], label + ": wrong existing size")
        data = regular_file(path)
        check_pin(data, pin, label)
        return data

    # original_restore already authenticated the complete authority.
    # Only direct byte custody is checked here; no reader/validator/main is called.
    parent_raw = read_pinned(donor / "artifact-bindings.json",
                             metadata["continuation"]["binding_pin"], "Original parent binding")
    parent_binding = json.loads(parent_raw)
    profile_raw = read_pinned(profile_directory / "artifact-bindings.json",
                              metadata["profiles"]["binding_pin"], "Original PROFILE binding")
    binding = json.loads(profile_raw)
    for tag, item in (("continuation", parent_binding), ("profiles", binding)):
        original = metadata[tag]
        require(item["source_commit"] == original["source_commit"]
                and str(item["run_id"]) == str(original["run_id"])
                and str(item["run_attempt"]) == str(original["run_attempt"])
                and item["missing"] == [] and type(item["files"]) is dict
                and len(item["files"]) == original["binding_count"]
                and "artifact-bindings.json" not in item["files"],
                "Wrong pinned original " + tag + " member inventory")
    expected_names = set(binding["files"]) | {"artifact-bindings.json"}
    require(len(expected_names) == 759, "Wrong original PROFILE member count")
    exact_tree(profile_directory, expected_names)
    payload = {"artifact-bindings.json": profile_raw}
    for name, pin in binding["files"].items():
        member_name(name)
        payload[name] = read_pinned(profile_directory / name, pin, "Original PROFILE member " + name)
    for name, data in payload.items():
        time_left()
        require(len(data) < MEMBER_LIMIT, "Selected member reaches 64 MiB")
        outer_name = "original/profiles/" + name
        require(outer_name in parent_binding["files"], "Parent binding lost selected original member")
        check_pin(data, parent_binding["files"][outer_name], "Original parent member " + outer_name)
    raw_members = []
    for tag, prefix in (("profiles", ""), ("ng_history", "original/ng_history/")):
        producer = specs[tag]
        for kind, relative, pin_field in (
            ("binding", "artifact-bindings.json", "binding_pin"),
            ("report", producer["report"], "report_pin"),
            ("acceptance", producer["acceptance"], "acceptance_pin"),
            ("ledger", module.LEDGER, "ledger_pin"),
        ):
            name = member_name(prefix + relative)
            require(name in payload, "Missing requested original raw receipt")
            check_pin(payload[name], metadata[tag][pin_field], tag + " raw " + kind)
            raw_members.append({"authority": tag, "kind": kind, "original_path": name,
                                **identity(payload[name]), "computed_git_blob": git_blob(payload[name])})
    require(len(raw_members) == 8 and len({r["original_path"] for r in raw_members}) == 8,
            "Wrong raw receipt selection")
    context = {
        "exporter_git_blob": git_blob(regular_file(Path(__file__))),
        "intake_git_blob": git_blob(intake_raw),
        "candidate_manifest_git_blob": git_blob(manifest_raw),
        "carrier_commit": os.environ["GITHUB_SHA"],
        "carrier_run_id": int(os.environ["GITHUB_RUN_ID"]),
        "carrier_run_attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
    }
    require(re.fullmatch(r"[0-9a-f]{40}", context["carrier_commit"]) is not None
            and context["carrier_run_id"] > 0 and context["carrier_run_attempt"] > 0,
            "Invalid publication execution context")
    return payload, raw_members, specs, context


class CappedBuffer(io.BytesIO):
    def write(self, data):
        time_left()
        require(self.tell() + len(data) < CAP_BYTES, "New container reaches strict 95,000,000-byte cap")
        return super().write(data)


def make_container(payload):
    output = CappedBuffer()
    with gzip.GzipFile(fileobj=output, mode="wb", filename="", mtime=0, compresslevel=6) as compressed:
        with tarfile.open(fileobj=compressed, mode="w|", format=tarfile.PAX_FORMAT) as archive:
            for name in sorted(payload):
                time_left()
                data = payload[name]
                member = tarfile.TarInfo(name)
                member.size = len(data)
                member.type = tarfile.REGTYPE
                member.mode = 0o644
                member.uid = member.gid = 0
                member.uname = member.gname = ""
                member.mtime = 0
                member.pax_headers = {}
                archive.addfile(member, io.BytesIO(data))
    data = output.getvalue()
    require(0 < len(data) < CAP_BYTES, "Invalid new container length")
    seen = []
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as archive:
        for member in archive:
            time_left()
            name = member_name(member.name)
            require(member.isfile() and not member.linkname and name in payload
                    and member.size == len(payload[name]), "Unexpected carrier member")
            stream = archive.extractfile(member)
            require(stream is not None, "Carrier member is unreadable")
            with stream:
                require(stream.read(member.size + 1) == payload[name], "Carrier member byte mismatch")
            seen.append(name)
    require(seen == sorted(payload) and len(seen) == 759, "Carrier inventory differs")
    return data


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        raise CarrierError("Git blob API redirect rejected")


def api_request(token, method, suffix, data, limit):
    require((method == "POST" and suffix == "")
            or (method == "GET" and re.fullmatch(r"/[0-9a-f]{40}", suffix)),
            "Disallowed publication endpoint")
    headers = {
        "Authorization": "Bearer " + token,
        "Accept": "application/vnd.github.raw+json" if method == "GET" else "application/vnd.github+json",
        "Accept-Encoding": "identity",
        "Content-Type": "application/json",
        "X-GitHub-Api-Version": "2026-03-10",
        "User-Agent": "p196-original-profile-carrier",
    }
    request = urllib.request.Request(API + suffix, data=data, headers=headers, method=method)
    opener = urllib.request.build_opener(NoRedirect())
    try:
        with opener.open(request, timeout=min(20, time_left())) as response:
            require(response.status == (201 if method == "POST" else 200),
                    "Unexpected Git blob API status")
            result = response.read(limit + 1)
            require(len(result) <= limit, "Oversized Git blob API response")
            return result
    except urllib.error.HTTPError as error:
        raise CarrierError("Git blob API HTTP status " + str(error.code)) from None
    except urllib.error.URLError:
        raise CarrierError("Git blob API connection failed") from None


def publish_blob(data, label, token, progress):
    time_left()
    expected = git_blob(data)
    pin = identity(data)
    body = json.dumps({"content": base64.b64encode(data).decode("ascii"),
                       "encoding": "base64"}, separators=(",", ":")).encode("utf-8")
    result = json.loads(api_request(token, "POST", "", body, 65536))
    require(type(result) is dict and result.get("sha") == expected,
            "Remote Git blob differs from computed identity")
    record = {"label": label, "git_blob": expected, **pin, "readback_verified": False}
    progress.append(record)
    returned = api_request(token, "GET", "/" + expected, None, len(data))
    require(returned == data and git_blob(returned) == expected,
            "Remote Git blob readback mismatch")
    record["readback_verified"] = True
    return dict(record)


def producer_summary(spec):
    metadata = spec["metadata"]
    return {
        "source_commit": metadata["source_commit"],
        "base_commit": metadata["base_commit"],
        "run_id": metadata["run_id"],
        "run_attempt": metadata["run_attempt"],
        "artifact_id": metadata["id"],
        "artifact_name": metadata["name"],
        "binding_count": metadata["binding_count"],
        "binding_pin": metadata["binding_pin"],
        "report_pin": metadata["report_pin"],
        "acceptance_pin": metadata["acceptance_pin"],
        "ledger_pin": metadata["ledger_pin"],
        "source_git_blobs": metadata["source_git_blobs"],
        "accepted_replay_keys": spec["keys"],
        "original_zip_reference": {
            "bytes": metadata["zip_bytes"], "sha256": metadata["sha256"],
            "original_compressed_bytes_retained": False,
        },
    }


def main():
    progress = []
    phase = "validate_local_authority"
    try:
        require(len(sys.argv) == 2, "Expected the sole authenticated donor-directory argument")
        token = os.environ.get("GITHUB_TOKEN", "")
        require(bool(token) and "\n" not in token and "\r" not in token,
                "Missing or invalid publication token")
        payload, raw_members, specs, context = load_payload(sys.argv[1])
        phase = "construct_and_verify_new_container"
        container = make_container(payload)
        container_pin = identity(container)
        anchor = ANCHOR_ROOT + "/" + container_pin["sha256"]
        chunks = []
        phase = "publish_exact_raw_receipts"
        for member in raw_members:
            name = member["original_path"]
            label = member["authority"] + "-" + member["kind"]
            remote = publish_blob(payload[name], "raw/" + label, token, progress)
            require(remote["git_blob"] == member["computed_git_blob"],
                    "Raw original Git identity changed")
            member["git_blob"] = remote["git_blob"]
            member["readback_verified"] = True
            member["anchor_path"] = anchor + "/raw/" + label + ".json"
        phase = "publish_new_container_chunks"
        for index, offset in enumerate(range(0, len(container), CHUNK_BYTES)):
            time_left()
            part = container[offset:offset + CHUNK_BYTES]
            label = "part-" + str(index).zfill(4) + ".bin"
            remote = publish_blob(part, "chunks/" + label, token, progress)
            chunks.append({"index": index, "offset": offset, **identity(part),
                           "git_blob": remote["git_blob"], "readback_verified": True,
                           "anchor_path": anchor + "/chunks/" + label})
        require(1 <= len(chunks) <= 23 and sum(x["bytes"] for x in chunks) == len(container),
                "Incomplete chunk coverage")
        manifest = {
            "schema": SCHEMA,
            "status": "COMPLETE_TRANSPORT_ONLY",
            "repository": REPOSITORY,
            "execution": context,
            "original_parent": producer_summary(specs["continuation"]),
            "original_profiles": producer_summary(specs["profiles"]),
            "original_ng_history": producer_summary(specs["ng_history"]),
            "container": {
                "filename": "original-profile-members.tar.gz",
                "format": "tar.gz", "tar_format": "PAX", "gzip_level": 6,
                "gzip_mtime": 0, "tar_mtime": 0, "regular_file_mode": "0644",
                "owner_uid": 0, "owner_gid": 0, "path_mapping": "identity",
                "python_version": sys.version.split()[0],
                "zlib_runtime_version": zlib.ZLIB_RUNTIME_VERSION,
                "deterministic_with_declared_runtime": True,
                "is_original_artifact_zip": False,
                "file_count": 759, "bound_member_count": 758,
                "source_binding_path": "artifact-bindings.json",
                "source_binding_pin": specs["profiles"]["metadata"]["binding_pin"],
                "bytes_cap": CAP_BYTES, "bytes_cap_exclusive": True,
                "selected_member_bytes_limit_exclusive": MEMBER_LIMIT, **container_pin,
            },
            "chunk_bytes_limit": CHUNK_BYTES,
            "chunk_count": len(chunks),
            "chunks": chunks,
            "raw_member_count": 8,
            "raw_members": raw_members,
            "manifest_anchor_path": anchor + "/manifest.json",
            "custody": {
                "input": "Already-restored authenticated original donor directory",
                "selected_subtree": "original/profiles",
                "full_original_paths_and_bytes_preserved": True,
                "extras_symlinks_and_special_files_rejected": True,
                "ledger_policy": "Exact original bytes; no entries inserted or removed",
                "repository_paths_are_proposed_anchors_only": True,
            },
            "actions": {"artifact_downloads": 0, "old_proof_runs": 0,
                        "native_runs": 0, "local_file_writes": 0, "ref_updates": 0},
        }
        manifest_bytes = (json.dumps(manifest, sort_keys=True, separators=(",", ":")) + "\n").encode("utf-8")
        require(len(manifest_bytes) <= 65536, "Publication manifest exceeds small-record bound")
        phase = "publish_manifest_last"
        published = publish_blob(manifest_bytes, "manifest", token, progress)
        result = {"schema": SCHEMA, "status": "PUBLISHED_AND_READBACK_VERIFIED",
                  "manifest_git_blob": published["git_blob"],
                  "manifest_bytes": len(manifest_bytes),
                  "manifest_sha256": sha256(manifest_bytes), "manifest": manifest}
        print(RESULT_LABEL + " " + json.dumps(result, sort_keys=True, separators=(",", ":")), flush=True)
        print(MANIFEST_LABEL + " " + published["git_blob"], flush=True)
        return 0
    except Exception as error:
        result = {"schema": SCHEMA, "status": "FAILED_CLOSED", "phase": phase,
                  "error_type": type(error).__name__,
                  "error": str(error) if isinstance(error, CarrierError) else "Transport validation failed",
                  "manifest_git_blob": None, "remote_operations": progress}
        print(RESULT_LABEL + " " + json.dumps(result, sort_keys=True, separators=(",", ":")), flush=True)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())

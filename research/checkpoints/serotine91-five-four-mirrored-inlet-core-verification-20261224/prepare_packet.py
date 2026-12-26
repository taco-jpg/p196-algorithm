#!/usr/bin/env python3
"""Prepare one new core with three exact Foundation Git blobs and zero native work."""
from pathlib import Path, PurePosixPath
import argparse
import base64
import hashlib
import json
import os
import sys
import urllib.request
sys.dont_write_bytecode = True
REPOSITORY = "taco-jpg/p196-algorithm"
DIRECTORY = "research/checkpoints/serotine91-five-four-mirrored-inlet-core-verification-20261224"
BRANCH = "research/serotine91-five-four-mirrored-inlet-core-verify-20261224"
MODULE = "P196.Direct196Nongrowth.ElevenFiveFourMirroredInletCore"
FOUNDATION = "P196.Foundations.LychrelDigitSums"
SOURCE_PACKET = "377e30c65a956d64fcc6db3d93454d0e8b3a7d91"
SOURCE_REVIEW = "7f52d3624c9c85e3f84ca5c0182809b433afc97d"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def safe_path(name):
    path = PurePosixPath(name)
    require(path.parts and not path.is_absolute() and "\\" not in name
            and all(x not in {".", ".."} for x in path.parts) and path.as_posix() == name,
            "Unsafe relative path")
    return Path(name)


def ordinary_parents(path):
    path = Path(path).absolute()
    require(not any(p.is_symlink() for p in [path, *path.parents]), "Symlink rejected")
    return path


def install(path, raw):
    ordinary_parents(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as handle:
        handle.write(raw)


def save(path, value):
    install(path, (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode())


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, msg, headers, newurl):
        raise ValueError("Unexpected redirect in pinned repository Git-blob read")


def fetch_blob(descriptor):
    require(descriptor["commit"] == "17b2cf7b36f12dc5536cda75ca7510ac842755c3",
            "Foundation original carrier differs")
    require(descriptor["path"].startswith("reports/research/Serotine91Q16ReviewedClosure/51885582318_1/actual-files/P196/Foundations/LychrelDigitSums."),
            "Foundation original path differs")
    git_blob = descriptor["git_blob"]
    require(len(git_blob) == 40 and all(c in "0123456789abcdef" for c in git_blob), "Invalid Git blob")
    token = os.environ.get("GH_TOKEN")
    require(bool(token), "Scoped workflow token absent")
    request = urllib.request.Request(
        "https://api.github.com/repos/" + REPOSITORY + "/git/blobs/" + git_blob,
        headers={"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28"})
    opener = urllib.request.build_opener(NoRedirect())
    limit = descriptor["bytes"] * 2 + 2 * 1024 * 1024
    with opener.open(request, timeout=120) as response:
        require(response.status == 200, "Pinned Git blob unavailable")
        raw_response = response.read(limit + 1)
    require(len(raw_response) <= limit, "Git blob response exceeds pinned bound")
    blob = json.loads(raw_response)
    require(blob["sha"] == git_blob and blob["encoding"] == "base64"
            and blob["size"] == descriptor["bytes"], "Git blob identity/encoding differs")
    raw = base64.b64decode("".join(blob["content"].split()), validate=True)
    require(pin(raw) == {k: descriptor[k] for k in ["bytes", "sha256", "git_blob"]},
            "Copied Foundation bytes differ")
    return raw


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--expected-manifest", required=True)
    parser.add_argument("--expected-control", required=True)
    args = parser.parse_args()
    out = ordinary_parents(args.output.absolute())
    require(not out.exists(), "Preparation needs a fresh output directory")
    out.mkdir(parents=True, mode=0o700)
    completed = []
    try:
        require(os.environ.get("GITHUB_ACTIONS") == "true"
                and os.environ.get("GITHUB_REF_NAME") == BRANCH
                and os.environ.get("GITHUB_REPOSITORY") == REPOSITORY,
                "Only the assigned isolated hosted branch may prepare this route")
        directory = ordinary_parents(args.repo.absolute() / DIRECTORY)
        manifest_path = ordinary_parents(directory / "payload_manifest.json")
        manifest_raw = manifest_path.read_bytes()
        require(pin(manifest_raw)["sha256"] == args.expected_manifest, "Frozen payload manifest differs")
        manifest = json.loads(manifest_raw)
        require(manifest["schema"] == "p196-five-four-mirrored-inlet-payload-v1", "Manifest schema differs")
        actual = {p.relative_to(directory).as_posix() for p in directory.rglob("*") if p.is_file()}
        require(actual == set(manifest["files"]) | {"payload_manifest.json"}, "Payload membership differs")
        payload = {}
        for name, expected in manifest["files"].items():
            file = ordinary_parents(directory / safe_path(name))
            require(file.is_file(), "Payload file absent")
            raw = file.read_bytes()
            require(len(raw) == expected["bytes"] and pin(raw)["sha256"] == expected["sha256"],
                    "Frozen payload file differs: " + name)
            payload[name] = raw
            install(out / "frozen-payload" / name, raw)
        install(out / "frozen-payload/payload_manifest.json", manifest_raw)
        spec = json.loads(payload["input.json"])
        metadata = json.loads(payload["source/ENDPOINTS.json"])
        source_packet = json.loads(payload["source/SOURCE_PACKET.json"])
        source_review = json.loads(payload["reviews/support_source_review.json"])
        require(spec["schema"] == "p196-five-four-mirrored-inlet-input-v1"
                and spec["expected_branch"] == BRANCH and spec["module"]["module"] == MODULE,
                "Exact source scope differs")
        require(pin(payload["source/SOURCE_PACKET.json"])["git_blob"] == SOURCE_PACKET
                and pin(payload["reviews/support_source_review.json"])["git_blob"] == SOURCE_REVIEW,
                "Exact independent source authority differs")
        original_review_raw = payload["reviews/original_support_source_review.json"]
        original_review = json.loads(original_review_raw)
        require(pin(original_review_raw)["git_blob"] == "79f6547a1afedbc90712d5259e5ef2b164220027"
                and original_review["status"] == "PASS_COMPLETE_SOURCE_API_FULL2_SAME_PHYSICAL_ROWS_NO_NATIVE"
                and original_review["module"] == MODULE and original_review["full_type_audits"] == 2,
                "Original complete independent full2 review differs")
        require(source_review["status"] == "PASS_SOURCE_DELTA_API_MATH_NATIVE_PENDING"
                and source_review["module"] == MODULE and source_review["check_count"] == 86
                and source_review["original_full2_review"]["blob"] == "79f6547a1afedbc90712d5259e5ef2b164220027"
                and source_review["delta"]["public_statements_unchanged"] is True
                and source_review["delta"]["public_proofs_unchanged"] is True
                and source_review["delta"]["audit_unchanged"] is True,
                "Genuine R1 source delta and unchanged complete intended types are required")
        row = spec["module"]
        require(row["imports"] == [FOUNDATION] and len(row["endpoints"]) == len(row["type_examples"]) == 2
                and row["audit_layout"] == "batched" and row["original_source_commit"] is None,
                "One Foundation import and two complete literal types are required")
        for key in ["module", "imports", "endpoints", "type_examples", "audit_header", "audit_layout"]:
            require(row[key] == metadata[key], "Source metadata differs: " + key)
        source = payload["sources/ElevenFiveFourMirroredInletCore.lean.txt"]
        audit = payload[row["audit_path"]]
        require(source_packet["files"]["ElevenFiveFourMirroredInletCore.lean.txt"]["content"].encode() == source
                and source_packet["files"]["ImportedAudit.lean.txt"]["content"].encode() == audit,
                "Exact source packet bodies differ")
        require(pin(source) == {k: source_review["source"][k] for k in ["bytes", "sha256", "git_blob"]}
                and all(metadata["source"][key] == pin(source)[key] for key in ["bytes", "sha256", "git_blob"]),
                "Reviewed source bytes differ")
        require(pin(audit) == {k: source_review["audit"][k] for k in ["bytes", "sha256", "git_blob"]}
                and all(metadata["audit"][key] == pin(audit)[key] for key in ["bytes", "sha256", "git_blob"])
                and source_review["endpoints"] == row["endpoints"], "Reviewed audit bytes differ")
        require(pin(source)["sha256"] == row["source_sha256"] and len(source) == row["source_bytes"]
                and pin(audit)["sha256"] == row["audit_sha256"] and len(audit) == row["audit_bytes"],
                "Current source/audit identities differ")
        require(audit.decode() == row["audit_header"] + "\n".join(row["type_examples"]) + "\n"
                + "".join("#print axioms " + n + "\n" for n in row["endpoints"]),
                "Expanded imported full2 audit differs")
        origin = json.loads(payload["FOUNDATION_ORIGIN.json"])
        require(set(origin["material"]) == {".lean", ".olean", ".trace"}
                and origin["accepted_identity"] == spec["dependencies"][FOUNDATION]
                and set(spec["dependencies"]) == {FOUNDATION}, "Exact Foundation-only context differs")
        packet = out / "packet"
        assets = ["mirrored_inlet_core_gate.py", "successor_gate.py", "consumer_runtime_hydrate.py", "lean_source.py"]
        for name in assets:
            install(packet / name, payload[name])
        install(packet / "work/P196/Direct196Nongrowth/ElevenFiveFourMirroredInletCore.lean", source)
        install(packet / row["audit_path"], audit)
        for name in ["source/SOURCE_PACKET.json", "source/ENDPOINTS.json",
                     "reviews/support_source_review.json", "reviews/original_support_source_review.json",
                     "input.json", "FOUNDATION_ORIGIN.json"]:
            install(packet / "provenance" / name, payload[name])
        for suffix in [".lean", ".olean", ".trace"]:
            descriptor = origin["material"][suffix]
            require(descriptor["path"].endswith("P196/Foundations/LychrelDigitSums" + suffix),
                    "Foundation suffix path differs")
            identity_key = {".lean": "source_sha256", ".olean": "object_sha256", ".trace": "trace_sha256"}[suffix]
            require(descriptor["sha256"] == origin["accepted_identity"][identity_key],
                    "Foundation Git descriptor does not bind the accepted identity")
            raw = fetch_blob(descriptor)
            install(packet / ("work/P196/Foundations/LychrelDigitSums" + suffix), raw)
            completed.append({"suffix": suffix, **pin(raw)})
        copy_receipt = {"status": "EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE",
                        "carrier": origin["carrier"], "files": completed,
                        "native_processes": 0, "dependency_compilations": 0, "dependency_replays": 0,
                        "provider_proof_archives_downloaded": 0}
        save(packet / "provenance/FOUNDATION_COPY_RECEIPT.json", copy_receipt)
        files = {}
        for file in sorted(packet.rglob("*")):
            if file.is_file():
                raw = ordinary_parents(file).read_bytes()
                files[file.relative_to(packet).as_posix()] = {"bytes": len(raw), "sha256": pin(raw)["sha256"]}
        control = {"schema": "p196-r91-five-four-mirrored-inlet-core-control-v1",
                   "modules": [row], "dependencies": spec["dependencies"],
                   "toolchain": spec["toolchain"], "checker_commit": spec["checker_commit"],
                   "runtime": spec["runtime"], "source_origin": spec["source_origin"],
                   "dependency_compilations": 0, "dependency_replays": 0, "files": files}
        control_raw = (json.dumps(control, ensure_ascii=False, indent=2) + "\n").encode()
        require(pin(control_raw)["sha256"] == args.expected_control, "Exact prepared control differs")
        install(packet / "control.json", control_raw)
        result = {"status": "EXACT_FOUNDATION_ONLY_MIRRORED_INLET_PREPARED_NO_NATIVE",
                  "modules": [MODULE], "source_commit": os.environ.get("GITHUB_SHA"),
                  "workflow_run": os.environ.get("GITHUB_RUN_ID"),
                  "payload_manifest_sha256": args.expected_manifest,
                  "control_sha256": pin(control_raw)["sha256"],
                  "dependencies": spec["dependencies"], "native_processes": 0,
                  "provider_proof_archives_downloaded": 0, "copied_git_blobs": completed}
        save(out / "preparation.json", result)
        output = os.environ.get("GITHUB_OUTPUT")
        require(bool(output), "Workflow output channel absent")
        with open(output, "a") as handle:
            handle.write("control_sha256=" + pin(control_raw)["sha256"] + "\n")
        print(json.dumps(result, sort_keys=True))
        return 0
    except Exception as error:
        failure = {"status": "FAILED", "error": repr(error), "copied_git_blobs": completed,
                   "native_processes": 0, "dependency_compilations": 0, "dependency_replays": 0,
                   "source_commit": os.environ.get("GITHUB_SHA"), "workflow_run": os.environ.get("GITHUB_RUN_ID")}
        if not (out / "preparation.json").exists():
            save(out / "preparation.json", failure)
        raise


if __name__ == "__main__":
    sys.exit(main())

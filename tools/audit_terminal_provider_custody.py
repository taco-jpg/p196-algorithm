"""Content-bound, four-module historical terminal-provider recovery custody."""
import gzip
import hashlib
import json
from pathlib import PurePosixPath, Path
import re

MANIFEST = "research/checkpoints/agent639-terminal-provider-custody/TERMINAL_PROVIDER_MANIFEST639.json"
MANIFEST_BLOB = "49a4b8f5e2a479adb04ae839363903d692ca58ff"
MODULES = {
    "TerminalNineThirdGeneral", "EarlierOuterPhysical", "TerminalLaterNongrowth",
    "TerminalElevenNineThirdScalar",
}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read(root, name, path, rows, *, sha256=None, git_blob=None, size=None,
         role="frozen-terminal-provider-carrier"):
    require(isinstance(path, str) and path.startswith("research/checkpoints/")
            and ".." not in PurePosixPath(path).parts
            and PurePosixPath(path).as_posix() == path and "\\" not in path,
            "Unsafe terminal provider path")
    file = root / path
    row = {"manifest": name, "declared_path": path, "resolved_path": path,
           "role": role}
    rows.append(row)
    if sha256 is not None:
        row["expected_sha256"] = sha256
    if git_blob is not None:
        row["expected_git_blob_sha1"] = git_blob
    if size is not None:
        row["expected_bytes"] = size
    if (not file.is_file() or file.is_symlink()
            or not file.resolve().is_relative_to(root.resolve())):
        row["status"] = "missing"
        raise ValueError("Missing provider evidence: " + path)
    raw = file.read_bytes()
    row.update(bytes=len(raw), actual_sha256=sha(raw), actual_git_blob_sha1=blob(raw))
    if ((sha256 is not None and row["actual_sha256"] != sha256)
            or (git_blob is not None and row["actual_git_blob_sha1"] != git_blob)):
        row["status"] = "digest-mismatch"
        raise ValueError("Terminal provider identity differs: " + path)
    if size is not None and len(raw) != size:
        row["status"] = "size-mismatch"
        raise ValueError("Terminal provider size differs: " + path)
    row["status"] = "verified"
    return raw


def inspect(name, value, rows, *, root):
    if name != MANIFEST:
        return None
    schema = "four exact historical terminal provider carrier pairs and original evidence"
    try:
        require(json.loads(read(root, name, name, rows, git_blob=MANIFEST_BLOB)) == value,
                "Terminal provider manifest differs from pinned bytes")
        require(value["schema"] == "p196-agent639-terminal-provider-carrier-recovery-v1"
                and value["status"] == "FOUR_REQUESTED_ACCEPTED_SOURCE_OBJECT_PAIRS_MATCH_AND_ORIGINAL_REMOTE_CARRIERS_READ_BACK"
                and value["native_calls"] == 0, "Terminal provider historical scope differs")
        modules = value["modules"]
        require(len(modules) == len(MODULES)
                and {r["module"].split(".")[-1] for r in modules} == MODULES,
                "Four terminal provider scope differs")
        for module in modules:
            source, obj, requested = module["source"], module["object"], module["request_pins"]
            require(module["provider_native_calls_in_this_recovery"] == 0
                    and module["local_request_sha_matches"] is True
                    and module["fresh_remote_git_identity_matches"] is True,
                    "Historical provider readback status differs")
            src = read(root, name, source["path"], rows, sha256=source["sha256"],
                       git_blob=source["git_blob"], size=source["bytes"])
            transported = read(root, name, obj["path"], rows, sha256=obj["transport_sha256"],
                               git_blob=obj["git_blob"], size=obj["transport_bytes"])
            require(obj["transport"] in {"gzip", "raw"}, "Unknown archived object transport")
            raw = gzip.decompress(transported) if obj["transport"] == "gzip" else transported
            require(sha(src) == requested["source_sha256"] and len(src) == requested["source_bytes"]
                    and sha(raw) == obj["raw_sha256"] == requested["object_sha256"]
                    and len(raw) == obj["raw_bytes"] == requested["object_bytes"]
                    and sha(transported) == requested["transport_sha256"],
                    "Decoded provider/request identities differ")
            existing = module["existing_result"]
            result_raw = read(root, name, existing["path"], rows, git_blob=existing["git_blob"],
                              role="historical-provider-result")
            json.loads(result_raw)
            evidence = module["existing_evidence_documents"]
            require(len(evidence) == 5 and len({r["path"] for r in evidence}) == 5,
                    "Original provider evidence document scope differs")
            for doc in evidence:
                read(root, name, doc["path"], rows, git_blob=doc["git_blob"],
                     role="historical-provider-document")
            base = Path(source["path"]).parents[2].as_posix()
            pins = module["existing_stage_file_pins"]
            require(len(pins) in {0, 9} and len({r["path"] for r in pins}) == len(pins),
                    "Historical stage evidence scope differs")
            for pin in pins:
                read(root, name, base + "/" + pin["path"], rows, sha256=pin["sha256"],
                     git_blob=pin["git_blob"], size=pin["bytes"], role="historical-provider-stage-log")
            stages = module["existing_accepted_stages"]
            require(len(stages) == 3 and all(r["returncode"] == 0
                    and (r["object_sha256"] is None or r["object_sha256"] == sha(raw))
                    for r in stages), "Historical recorded stage status differs")
            for stage in stages:
                if stage["receipt"] is not None:
                    record = read(root, name, base + "/" + stage["receipt"], rows,
                                  sha256=stage["receipt_sha256"], role="historical-provider-stage-receipt")
                    require(json.loads(record)["returncode"] == 0,
                            "Historical recorded stage failure")
        require(value["recursive_foundation"]["status"] == "UNCHANGED_EXISTING_ACCEPTED_PROVIDER"
                and value["recursive_foundation"]["fresh_rehash"] is False
                and value["toolchain"]["complete_runtime_rehash_claimed"] is False,
                "Historical recursive foundation/runtime qualification differs")
    except (OSError, ValueError, KeyError, TypeError, AttributeError, EOFError) as error:
        return {"path": name, "schema": schema, "status": "needs-schema-review",
                "note": str(error)}
    return {"path": name, "schema": schema, "status": "inspected",
            "note": "Exact four source/object pairs, archived evidence and recorded original stage identities verified. Recursive Foundation/runtime historical pins are not freshly rehashed; no new Lean execution or proof promotion."}

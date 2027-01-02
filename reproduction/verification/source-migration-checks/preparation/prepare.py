#!/usr/bin/env python3
"""Preserve four already closed ZIPs without network access or native execution."""
from pathlib import Path
import base64
import gzip
import hashlib
import json
import shutil

HERE = Path(__file__).resolve().parent
WORK = HERE.parent
PART_BYTES = 675000
PREFIX = "reproduction/verification/source-migration-checks/"


def encoded(value):
    return (json.dumps(value, sort_keys=True, indent=2, ensure_ascii=True, allow_nan=False) + "\n").encode()


def pin(raw):
    return {"bytes": len(raw), "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
            "sha256": hashlib.sha256(raw).hexdigest()}


def file_pin(path):
    st = path.lstat()
    assert path.is_file() and not path.is_symlink()
    h = hashlib.sha1(b"blob " + str(st.st_size).encode() + b"\0")
    s = hashlib.sha256()
    n = 0
    with path.open("rb") as stream:
        while chunk := stream.read(1048576):
            n += len(chunk)
            h.update(chunk)
            s.update(chunk)
    assert n == st.st_size and path.stat().st_mtime_ns == st.st_mtime_ns
    return {"bytes": n, "git_blob": h.hexdigest(), "sha256": s.hexdigest()}


def put(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert path.read_bytes() == raw, "Immutable existing output: " + str(path)
    else:
        with path.open("xb") as stream:
            stream.write(raw)
    return pin(raw)


def copy_exact(source, target):
    return put(target, source.read_bytes())


def main():
    groups = {
        "later-additions": {
            "directory": "fresh21_run2_products", "integrity": "9bf5c667f0dfa4afebfa42727c6df27b2f82443b",
            "run": {"id": 53335954157, "number": 2, "attempt": 1, "commit": "e234f517ea3b8b9393c84a6d54158b63e184a6b9"},
            "source_commit": "f26e0eaea05fd05248d1d419d7f5080089a63d7f",
            "artifacts": {"evidence": 18481256899, "objects": 18481765945},
            "peer": "fresh21-passive-review/actual/RESULT.json",
        },
        "proof-repairs": {
            "directory": "fresh54_products", "integrity": "f68d95c8ecd1d41f2e76ea5039f511d2d8ec5451",
            "run": {"id": 53339131101, "number": 1, "attempt": 1, "commit": "df93ea90179d89b8543608a52afb8fb9afff1790"},
            "source_commit": "c590eceef73e45c1d9cade0d4d3c5c90bc6d8be8",
            "artifacts": {"evidence": 18482796450, "objects": 18483190240},
            "peer": "fresh54-passive-review/actual-corrected/RESULT.json",
        },
    }
    before = {}
    roles = {}
    runs = {}
    queue = []
    for group, selected in groups.items():
        directory = WORK / selected["directory"]
        integrity_raw = (directory / "INTEGRITY.json").read_bytes()
        assert pin(integrity_raw)["git_blob"] == selected["integrity"]
        integrity = json.loads(integrity_raw)
        passive = (directory / "PASSIVE_REVIEW.json").read_bytes()
        peer = (WORK / selected["peer"]).read_bytes()
        runs[group] = {"run": selected["run"], "source_commit": selected["source_commit"],
                       "integrity": pin(integrity_raw), "Root_passive_decision": pin(passive),
                       "independent_passive_result": pin(peer)}
        for kind, artifact_id in selected["artifacts"].items():
            row = next(v for v in integrity["archives"] if v.get("artifact", v.get("artifact_id")) == artifact_id)
            expected = row.get("identity", row.get("original_archive"))
            names = list(directory.glob("*-%d.zip" % artifact_id))
            assert len(names) == 1
            original = names[0]
            original_pin = file_pin(original)
            assert original_pin == expected
            before[str(original.relative_to(WORK))] = original_pin
            role = group + "/" + kind
            compressed = HERE / "compressed" / (group + "-" + kind + ".zip.gz")
            compressed.parent.mkdir(exist_ok=True)
            if not compressed.exists():
                with original.open("rb") as source, compressed.open("xb") as target:
                    with gzip.GzipFile(filename="", mode="wb", compresslevel=9, fileobj=target, mtime=0) as stream:
                        shutil.copyfileobj(source, stream, 1048576)
            cp = file_pin(compressed)
            parts = []
            offset = 0
            with compressed.open("rb") as stream:
                while chunk := stream.read(PART_BYTES):
                    index = len(parts)
                    relative = "archive-parts/part-%03d.b64" % index
                    raw = base64.b64encode(chunk) + b"\n"
                    identity = put(HERE / "package" / role / relative, raw)
                    parts.append({"index": index, "path": relative, "compressed_start": offset,
                                  "compressed_end": offset + len(chunk), "compressed_bytes": len(chunk),
                                  "compressed_sha256": hashlib.sha256(chunk).hexdigest(), "carrier": identity})
                    queue.append({"path": "package/" + role + "/" + relative, "role": role, "index": index,
                                  "canonical_path": PREFIX + role + "/" + relative, "pin": identity})
                    offset += len(chunk)
            assert offset == cp["bytes"] and file_pin(original) == original_pin
            roles[role] = {"artifact_id": artifact_id, "original_source_path": str(original.relative_to(WORK)),
                           "original_zip": original_pin, "compressed": cp, "parts": parts,
                           "totals": {"parts": len(parts), "carrier_bytes": sum(p["carrier"]["bytes"] for p in parts),
                                      "compressed_bytes": cp["bytes"], "original_bytes": original_pin["bytes"]},
                           "original_endpoint_state": "CLOSED_BY_ROOT", "new_original_requests": 0,
                           "whole_raw_or_compressed_Git_blob_hosted": False}
    literal = WORK / "common06-prefix-carriers/literal_recovery.py"
    lp = file_pin(literal)
    assert lp["git_blob"] == "95847eda91791d8c3568ad4b03863b3d24c8eecf"
    manifest = {"schema": "p196.source-migration-checks.closed-archives.v1", "status": "LOSSLESS_CARRIER_RECIPE",
                "repository": "taco-jpg/p196-algorithm", "runs": runs, "roles": roles,
                "literal_reader": lp, "literal_tests": file_pin(WORK / "common06-prefix-carriers/literal_test_recovery.py"),
                "publication_claim": "Parts require separate acknowledged CREATE and complete readback receipts.",
                "native_acceptance": False, "original_endpoint_requests": 0, "ref_writes": 0,
                "scope": "Exact original ZIP recovery only; the two separately qualified native scopes and workflow outcomes remain distinct."}
    mp = put(HERE / "package/MANIFEST.json", encoded(manifest))
    put(HERE / "PART_QUEUE.json", encoded(queue))
    put(HERE / "INPUT_ZIPS.json", encoded({"schema": "p196.source-migration-checks.original-local-inputs.v1",
                                         "before": before, "after": {n: file_pin(WORK / n) for n in before},
                                         "new_original_requests": 0}))
    copy_exact(literal, HERE / "package/literal_recovery.py")
    for source, target in [("literal_recovery.py", "antecedent-tests/recover_archive.py"),
                           ("literal_test_recovery.py", "antecedent-tests/test_recovery.py"),
                           ("antecedent-tests/MANIFEST.json", "antecedent-tests/MANIFEST.json")]:
        copy_exact(WORK / "common06-prefix-carriers" / source, HERE / "package" / target)
    print(json.dumps({"manifest": mp, "parts": len(queue), "carrier_bytes": sum(q["pin"]["bytes"] for q in queue),
                      "original_bytes": sum(r["original_zip"]["bytes"] for r in roles.values()),
                      "roles": {r: v["totals"] for r, v in roles.items()}}, sort_keys=True))


if __name__ == "__main__":
    main()

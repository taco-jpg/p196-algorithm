"""Content-bound archival manifest audit for manager529's historical zero-orbit packet.

The retained REUSE manifest describes a local operational snapshot, not a promise
that every historical compiled object is tracked in the current checkout.
Validate actual retained bytes and distinguish declared, unreplayed local-only
identities from files present in this repository.
"""
import hashlib
import json
from pathlib import Path, PurePosixPath
import re

PREFIX = "research/checkpoints/manager529-zero-orbit"
PINS = {
    "MANIFEST.json": ("4911530d5dca41367166ad88b73b0935b321f556", "5069a6ffa7af5f7e72bda7c0ac111eaa3853e9676e7b472397df7668e1d2ded8", 20527),
    "DEPENDENCIES.json": ("380ef25d55a41a0e0fd380cf13f15c466278e3a5", "8e09fa56f5f06dc5d8dac84536131a05ec694f70ce8425d3791f8ce9468601c8", 14766),
    "REUSE_MANIFEST.json": ("780cce0577118d4b044f2f85d7898bc8d813d9cb", "c7433e98cfcd771f3f859a9c701c1b689ac504e1df943bfcda2a24b1b1a0b871", 23625),
    "SHA256SUMS": ("80f971f371e908b4691686c029404827c8a14227", "13b557ea8ffbdf5f8e7775d9aba1731912ce5ffc9db0dbdc0c669b9003187f4b", 3813),
}
LOCAL_ONLY = {'/tmp/src/research/checkpoints/actual196-padded-aliases/ResetTraces.olean': (348408, '07c175cca5b1ae4cc1750e7e82c008848529369ec7c90f87cafbf3dea5d1734a'), '/tmp/check528/evidence/CHECKER_RESTORATION_RECEIPT.json': (2856, '0ccafc0791e5cbe8baeaf154ceaae835f7b71b8bb2a8acbb27155e0fee035453')}


def _identity(raw):
    return (hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
            hashlib.sha256(raw).hexdigest(), len(raw))


def _need(ok, msg):
    if not ok:
        raise ValueError(msg)


def _relative(path):
    return isinstance(path, str) and bool(path) and PurePosixPath(path).as_posix() == path and not PurePosixPath(path).is_absolute() and ".." not in PurePosixPath(path).parts


def _pins(root):
    folder = root / PREFIX
    payload = {}
    for name, expected in PINS.items():
        p = folder / name
        _need(p.is_file() and not p.is_symlink(), "missing frozen zero-orbit receipt: " + name)
        raw = p.read_bytes()
        _need(_identity(raw) == expected, "frozen zero-orbit receipt differs: " + name)
        if name.endswith(".json"):
            payload[name] = json.loads(raw)
    return payload


def inspect(name, value, rows, *, check, root):
    """Return a manifest result only for the two exact historical input paths."""
    if name not in (PREFIX + "/MANIFEST.json", PREFIX + "/REUSE_MANIFEST.json"):
        return None
    scope = "content-bound historical zero-orbit source and local reuse custody"
    try:
        data = _pins(root)
        _need(value == data[PurePosixPath(name).name], "parsed manifest differs")
        manifest = data["MANIFEST.json"]
        _need(manifest["status"] == "CHECKED_LOCAL_LEAN_RESULTS_CANONICAL_INTEGRATION_PENDING"
              and manifest["main_ref_mutated"] is False, "historical acceptance scope changed")
        if name.endswith("/MANIFEST.json") and not name.endswith("/REUSE_MANIFEST.json"):
            for key, field, count in (("original_files", "checkpoint_path", 37),
                                      ("publication_files", "path", 42)):
                records = manifest[key]
                _need(len(records) == count and len({r[field] for r in records}) == count,
                      "zero-orbit manifest coverage changed")
                for entry in records:
                    target = entry[field]
                    _need(_relative(target) and re.fullmatch(r"[0-9a-f]{64}", entry["sha256"])
                          and re.fullmatch(r"[0-9a-f]{40}", entry["git_blob"])
                          and type(entry["bytes"]) is int and entry["bytes"] >= 0,
                          "invalid zero-orbit retained entry")
                    check(name, target, entry["sha256"], entry["bytes"],
                          historical=entry.get("original_path") if key == "original_files" else None,
                          role="historical-zero-orbit-retained", expected_git_blob=entry["git_blob"])
            return {"path": name, "schema": scope, "status": "inspected",
                    "original_paths": 37, "publication_paths": 42,
                    "note": "Exact retained bytes only; no new compile/replay or active-registry admission."}

        reuse = data["REUSE_MANIFEST.json"]
        deps = data["DEPENDENCIES.json"]
        _need(reuse["status"] == "SOURCE_HASH_MATCHED_LOCAL_OBJECT_REUSE"
              and reuse["new_compilations"] == reuse["new_replays"] == 0
              and deps["reused_without_compilation_or_replay"] is True,
              "local reuse scope changed")
        expected = {
            ("/tmp/src/lean/" + d["object_path"] if d["module"] != "PaddedAliases"
             else "/tmp/src/research/checkpoints/actual196-padded-aliases/" + d["object_path"]):
             (d["object_bytes"], d["object_sha256"])
            for d in deps["dependencies"]
        }
        _need(len(expected) == 26 and not (expected.keys() & LOCAL_ONLY.keys()),
              "dependency object set differs")
        dep_source = {d["source_path"]:d for d in deps["dependencies"]}
        seen = set()
        retained = paired = local = 0
        for row in reuse["files"]:
            src, snap, dig, size = row["source"], row["snapshot"], row["sha256"], row["bytes"]
            _need(src not in seen and isinstance(snap, str) and snap.startswith(
                "/workspace/scratch/431c7bc01f16/runtime529/accepted/")
                and re.fullmatch(r"[0-9a-f]{64}", dig) and type(size) is int and size >= 0,
                "invalid historical local snapshot identity")
            seen.add(src)
            if src in expected or src in LOCAL_ONLY:
                pair = src in expected
                _need((size,dig) == (expected[src] if pair else LOCAL_ONLY[src]),
                      "historical local identity differs: " + src)
                rows.append({"manifest":name, "declared_path":src,
                    "role":"historical-local-dependency-object" if pair else "historical-local-only",
                    "resolved_path":"", "expected_sha256":dig, "bytes":size,
                    "status":"recorded-historical-local-pin",
                    "detail":("Cross-bound to exact dependency receipt; original compiled-object bytes were not replayed or "
                              "rehashable in this tracked checkout." if pair else
                              "Exact frozen local-only identity; no independently retained bytes or current replay claimed.")})
                if pair:paired += 1
                else:local += 1
                continue
            _need(src.startswith("/tmp/src/"), "unexpected historical source path")
            target = src.removeprefix("/tmp/src/")
            _need(_relative(target), "unsafe historical path")
            if target.endswith(".lean") and target.startswith("research/checkpoints/actual196-padded-aliases/"):
                target += ".in"
            dep = dep_source.get(target)
            if dep:
                _need(dep["source_sha256"] == dig, "dependency source identity differs")
            check(name,target,dig,size,historical=src,role="source" if target.startswith("lean/") else "transported-file",
                  expected_git_blob=dep["source_git_blob"] if dep else None)
            rows[-1]["role"]="historical-reuse-retained-source"
            retained += 1
        _need(len(seen)==64 and (retained,paired,local)==(36,26,2),
              "historical local receipt coverage differs")
        return {"path":name,"schema":scope,"status":"inspected", "retained_file_records":retained,
                "dependency_object_pins":paired,"local_only_pins":local,
                "note":"36 retained files checked; 26 exact dependency object pins and 2 historical local-only pins remain expressly not present-object rehashes or replay results."}
    except (ValueError, KeyError, TypeError, OSError) as error:
        return {"path":name,"schema":scope,"status":"needs-schema-review","errors":[str(error)]}

#!/usr/bin/env python3
"""Fixed Core/Width input binding and transport; this file launches no processes."""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import tarfile
import urllib.request

REPO = "taco-jpg/p196-algorithm"
TOOLCHAIN = "leanprover/lean4:v4.19.0"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BOOTSTRAP = "c502b1c447ba1f9f5dee335a52b0ba1243b7a9d8ca197c89080f3231918b1b26"
COMMON_EVIDENCE = "_temp/serotine57-t5-gauge-verification"
COMMON_LEAN = "p196-algorithm/p196-algorithm/lean"

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def member(root, name):
    p = PurePosixPath(name)
    need(isinstance(name, str) and name and str(p) == name and not p.is_absolute()
         and ".." not in p.parts and "\\" not in name and "\x00" not in name,
         "Invalid relative path")
    return root / name

def read(path, maximum=256 * 1024**2):
    path = Path(os.path.abspath(path))
    need(all(not p.is_symlink() for p in (path, *path.parents)), "Symlink rejected")
    info = path.stat()
    need(stat.S_ISREG(info.st_mode) and info.st_size <= maximum, "Invalid input file")
    data = path.read_bytes()
    need(len(data) == info.st_size, "Input changed during read")
    return data

def unique(pairs):
    result = {}
    for k, v in pairs:
        need(k not in result, "Repeated JSON key")
        result[k] = v
    return result

def decode(data):
    value = json.loads(data, object_pairs_hook=unique)
    need(isinstance(value, dict), "JSON object required")
    return value

def load(path, expected=None):
    raw = read(path, 16 * 1024**2)
    need(expected is None or sha(raw) == expected, "JSON digest mismatch: " + str(path))
    return decode(raw)

def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(path.name + ".pending")
    tmp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    os.replace(tmp, path)

def copy(raw, dest):
    dest.parent.mkdir(parents=True, exist_ok=True)
    with dest.open("xb") as stream:
        stream.write(raw)
    need(read(dest) == raw, "Copy changed")

def inventory(root):
    result = set()
    for p in root.rglob("*"):
        need(not p.is_symlink(), "Artifact symlink")
        if p.is_file():
            result.add(p.relative_to(root).as_posix())
    return result

def packet(args):
    c = load(args.packet / "input-manifest.json", args.expected_manifest)
    need(c["schema"] == "p196-core-width-standalone-v1" and c["canonical_gate"] is False
         and c["old_dependency_builds"] == c["old_dependency_replays"] == 0,
         "Wrong standalone contract")
    need(len(c["accepted_imports"]) == 53 and len(c["targets"]) == 2
         and [len(t["endpoints"]) for t in c["targets"]] == [2, 6], "Wrong proof scope")
    names = [r["module"] for r in c["accepted_imports"]] + [r["module"] for r in c["targets"]]
    need(len(names) == len(set(names)) == 55, "Duplicate module")
    need(all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", n)
             and n.split(".")[0] not in {"Init", "Lean", "Std", "Lake"} for n in names),
         "Invalid or shadowing module name")
    records = {r["path"]: r for r in c["files"]}
    need(len(records) == len(c["files"]), "Repeated packet path")
    need(inventory(args.packet) == set(records) | {"input-manifest.json"}, "Uninventoried packet file")
    for name, row in records.items():
        raw = read(member(args.packet, name))
        need(len(raw) == row["bytes"] and sha(raw) == row["sha256"], "Frozen packet mismatch: " + name)
    plan = load(args.packet / "incoming-core-plan.json")
    need(c["accepted_imports"] == plan["accepted_imports"]
         and c["overlap_variant_provenance"] == plan["overlap_variant_provenance"],
         "Changed accepted context or variant provenance")
    need(c["targets"][0]["module"] == plan["target"]["module"]
         and c["targets"][0]["source_sha256"] == plan["target"]["source_sha256"], "Changed Core")
    return c

def bind(args, c):
    need(os.environ.get("GITHUB_REPOSITORY") == REPO
         and os.environ.get("GITHUB_REF_NAME") == "ci/serotine57-t5-gauge", "Unexpected hosted scope")
    raw = read(args.workflow).decode()
    need(raw.count(args.expected_manifest) == 1, "Unexpected manifest literal count")
    template = raw.replace(args.expected_manifest, "__P196_MANIFEST_SHA256__").encode()
    need(sha(template) == c["workflow_template_sha256"]
         and template == read(args.packet / "workflow.template.yml"), "Workflow differs from seal")
    save(args.output / "source-scope.json", {
        "status": "SOURCE_SCOPE_BOUND", "source_commit": os.environ["GITHUB_SHA"],
        "manifest_sha256": args.expected_manifest, "workflow_sha256": sha(raw.encode()),
        "canonical_gate": False, "accepted_inputs": 53, "new_modules": [t["module"] for t in c["targets"]],
        "new_endpoint_count": 8, "old_dependency_builds": 0, "old_dependency_replays": 0})

def github(path, maximum):
    need(os.environ.get("GITHUB_ACTIONS") == "true", "Hosted transport only")
    request = urllib.request.Request("https://api.github.com/repos/" + REPO + path,
        headers={"Authorization": "Bearer " + os.environ["GH_TOKEN"],
                 "Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28"})
    with urllib.request.urlopen(request, timeout=60) as response:
        raw = response.read(maximum + 1)
    need(len(raw) <= maximum, "GitHub response exceeds bound")
    return decode(raw)

def transport(args, c):
    for filename in ("import-donor.json", "accepted-eight-donor.json"):
        d = load(args.packet / filename)
        metadata = github("/actions/artifacts/" + str(d["artifact_id"]), 2 * 1024**2)
        need(metadata["id"] == d["artifact_id"] and not metadata["expired"]
             and metadata["name"] == d["artifact_name"] and metadata["size_in_bytes"] == d["artifact_bytes"]
             and metadata["digest"] == "sha256:" + d["artifact_zip_sha256"]
             and metadata["workflow_run"]["id"] == d["run_id"]
             and metadata["workflow_run"]["head_sha"] == d["source_commit"], "Artifact provenance mismatch")
        save(args.output / (filename.removesuffix(".json") + "-metadata.json"), metadata)
    spec = c["original19_transport"]
    chunks = []
    offset = 0
    for part in spec["parts"]:
        need(part["offset"] == offset, "Archive part offset mismatch")
        result = github("/git/blobs/" + part["git_blob_sha1"], 20 * 1024**2)
        need(result["sha"] == part["git_blob_sha1"] and result["size"] == part["bytes"]
             and result["encoding"] == "base64", "Git blob metadata mismatch")
        raw = base64.b64decode("".join(result["content"].split()), validate=True)
        need(len(raw) == part["bytes"] and sha(raw) == part["sha256"], "Archive part mismatch")
        git_hash = hashlib.sha1(("blob " + str(len(raw)) + "\x00").encode() + raw).hexdigest()
        need(git_hash == part["git_blob_sha1"], "Git blob byte identity mismatch")
        chunks.append(raw)
        offset += len(raw)
    archive = b"".join(chunks)
    need(len(archive) == spec["archive_bytes"] and sha(archive) == spec["archive_sha256"], "Original19 archive mismatch")
    copy(archive, args.output / "original19-inputs.tar.gz")
    save(args.output / "original19-transport.json", {"status": "IMMUTABLE_ARCHIVE_BYTES_BOUND", **spec})

def fresh38(root, d, output):
    b = load(root / "bootstrapped-inputs.json", BOOTSTRAP)
    need(b["status"] == "FRESH_IMPORT_BOOTSTRAP_ACCEPTED"
         and b["source_count"] == b["official_replay_count"] == 38
         and set(b["modules"]) == set(b["fresh_accepted_keys"]) == set(d["modules"]), "Incomplete fresh38")
    for name, digest in d["evidence_sha256"].items():
        raw = read(member(root, name))
        need(sha(raw) == digest, "Fresh38 evidence mismatch")
        copy(raw, member(output / "fresh38", name))
    files = {r["path"]: r for r in b["files"]}
    need(len(files) == len(b["files"]) == 306 and sum(r["bytes"] for r in files.values()) < 128 * 1024**2,
         "Fresh38 inventory count mismatch")
    expected = {"objects/lean/lean-toolchain", "objects/lean/.lake/kernel-replay-ok.json"}
    for module in d["modules"]:
        stem = module.replace(".", "/")
        expected.add("objects/lean/" + stem + ".lean")
        expected.update("objects/lean/.lake/build/lib/lean/" + stem + s
                        for s in (".olean", ".trace", ".ilean", ".olean.hash", ".ilean.hash"))
        expected.update("objects/lean/.lake/build/ir/" + stem + s for s in (".c", ".c.hash"))
    need(set(files) == expected == {"objects/" + n for n in inventory(root / "objects")},
         "Fresh38 inventory scope mismatch")
    for name, row in files.items():
        raw = read(member(root, name))
        need(len(raw) == row["bytes"] and sha(raw) == row["sha256"], "Fresh38 file mismatch")
    need(read(root / "objects/lean/lean-toolchain").decode().strip() == TOOLCHAIN, "Toolchain mismatch")
    ledger = load(root / "accepted-ledger.json")
    need(ledger == b["fresh_accepted_keys"] == load(root / "objects/lean/.lake/kernel-replay-ok.json"),
         "Fresh38 ledger mismatch")
    pairs = {}
    for module, pin in d["modules"].items():
        stem = module.replace(".", "/")
        src = read(root / ("objects/lean/" + stem + ".lean"))
        obj = read(root / ("objects/lean/.lake/build/lib/lean/" + stem + ".olean"))
        trace = read(root / ("objects/lean/.lake/build/lib/lean/" + stem + ".trace"))
        r = b["modules"][module]
        need(sha(TOOLCHAIN.encode() + obj + trace) == ledger[module] == pin["fresh_kernel_key"] == r["fresh_kernel_key"]
             and sha(obj) == pin["object_sha256"] == r["object_sha256"]
             and sha(trace) == pin["trace_sha256"] == r["trace_sha256"]
             and sha(src) == pin["source_sha256"] == r["source_sha256"], "Fresh38 object binding mismatch")
        need(load(root / "receipts" / (module + ".json")) == r
             and r["status"] == "FRESH_OBJECT_OFFICIALLY_REPLAYED", "Fresh38 receipt mismatch")
        replay = r["replay"]
        log = read(member(root, replay["log"]))
        need(replay["status"] == "PASSED" and replay["returncode"] == 0
             and not replay["timed_out"] and not replay["interrupted"] and replay["process_group_cleanup"] == "REAPED"
             and len(log) == replay["log_bytes"] and sha(log) == replay["log_sha256"]
             and re.findall(r"(?m)^replaying\s+(\S+)\s*$", log.decode()) == [module], "Fresh38 replay mismatch")
        copy(read(root / "receipts" / (module + ".json")), output / "fresh38/receipts" / (module + ".json"))
        copy(log, member(output / "fresh38", replay["log"]))
        pairs[module] = (src, obj)
    copy(read(root / "bootstrapped-inputs.json"), output / "fresh38/bootstrapped-inputs.json")
    copy(read(root / "accepted-ledger.json"), output / "fresh38/accepted-ledger.json")
    return pairs

def common(root, d, output):
    rows = {r["path"]: r for r in d["files"]}
    need(len(rows) == len(d["files"]) == 107 and inventory(root) == set(rows), "Common2 inventory mismatch")
    for name, row in rows.items():
        raw = read(member(root, name))
        need(len(raw) == row["bytes"] and sha(raw) == row["sha256"], "Common2 file mismatch")
        if name.startswith(COMMON_EVIDENCE + "/"):
            copy(raw, member(output / "common2", name[len(COMMON_EVIDENCE) + 1:]))
    e, lean = root / COMMON_EVIDENCE, root / COMMON_LEAN
    r = load(e / "verification.json", d["canonical_report_sha256"])
    need(r["status"] == "passed" and not r["errors"] and r["source_commit"] == d["source_commit"]
         and r["toolchain"] == TOOLCHAIN and set(r["allowed_axioms"]) == ALLOWED, "Common2 report mismatch")
    k = r["phases"]["kernel_replay"]
    need(all(p["status"] == "passed" for p in r["phases"].values())
         and (k["module_count"], k["accepted_unchanged_count"], k["requested_replay_count"], k["incomplete_count"])
         == (8, 7, 1, 0) and not k["errors"] and r["phases"]["axioms"]["endpoint_entries_checked"] == 47,
         "Incomplete Common2 gate")
    keys = d["accepted_eight_keys"]
    need(k["accepted_module_keys"] == keys and len(keys) == 8, "Common2 key mismatch")
    for audit in r["endpoint_audits"].values():
        need(set(audit["requested"]) == set(audit["observed_axioms"])
             and all(set(v) <= ALLOWED for v in audit["observed_axioms"].values()), "Common2 axiom mismatch")
    need(load(lean / ".lake/kernel-replay-ok.json") == d["old38_keys"] | keys, "Common2 ledger mismatch")
    copy(read(lean / ".lake/kernel-replay-ok.json"), output / "common2/accepted-ledger.json")
    pairs = {}
    for module in d["module_order"]:
        stem = module.replace(".", "/")
        src = read(lean / (stem + ".lean"))
        obj = read(lean / (".lake/build/lib/lean/" + stem + ".olean"))
        trace = read(lean / (".lake/build/lib/lean/" + stem + ".trace"))
        need(sha(src) == d["source_sha256"][module] == r["source_modules_sha256"][module]
             and sha(TOOLCHAIN.encode() + obj + trace) == keys[module], "Common2 module mismatch")
        pairs[module] = (src, obj)
    return pairs

def original19(archive, c, packet_root, output):
    spec = c["original19_transport"]
    raw = read(archive, 16 * 1024**2)
    need(len(raw) == spec["archive_bytes"] and sha(raw) == spec["archive_sha256"], "Original19 archive mismatch")
    mraw = read(packet_root / "original19-input-manifest.json")
    m = decode(mraw)
    records = {m["target_source_path"]: {"sha256": m["source_sha256"], "bytes": m["source_bytes"]}}
    for row in m["accepted_imports"]:
        for kind in ("source", "object"):
            name = row[kind + "_path"]
            need(name not in records, "Repeated original19 member")
            records[name] = {"sha256": row[kind + "_sha256"], "bytes": row[kind + "_bytes"]}
    for row in m["evidence"] + m["traces"]:
        need(row["path"] not in records, "Repeated evidence member")
        records[row["path"]] = row
    need(len(records) == 243 and sum(r["bytes"] for r in records.values()) < 128 * 1024**2,
         "Original19 inventory bound")
    selected = {r["module"]: r for r in c["accepted_imports"] if r["donor_kind"] == "RESEARCHER19_ACCEPTED_STANDALONE"}
    wanted = {r[k + "_path"] for r in selected.values() for k in ("source", "object")}
    kept, seen = {}, set()
    with tarfile.open(archive, "r:gz") as bundle:
        members = bundle.getmembers()
        need(len(members) == 244, "Original19 tar member count")
        for item in members:
            member(output, item.name)
            need(item.isfile() and item.name not in seen, "Tar links/special/duplicate member rejected")
            seen.add(item.name)
            row = {"bytes": len(mraw), "sha256": sha(mraw)} if item.name == "input-manifest.json" else records.get(item.name)
            need(row is not None and item.size == row["bytes"], "Undeclared or oversized tar member")
            with bundle.extractfile(item) as f:
                data = f.read(item.size + 1)
            need(len(data) == row["bytes"] and sha(data) == row["sha256"], "Original19 member mismatch")
            if item.name in wanted:
                kept[item.name] = data
            if item.name.startswith("evidence/") or item.name == "input-manifest.json":
                copy(data, member(output / "original19", item.name))
    need(seen == set(records) | {"input-manifest.json"} and set(kept) == wanted, "Missing original19 payload")
    pairs = {}
    originals = {r["module"]: r for r in m["accepted_imports"]}
    for module, row in selected.items():
        need(row["canonical_key_provenance"] is None and row["trace_sha256_provenance"] is None,
             "Standalone key/trace must stay null")
        for kind in ("source", "object"):
            need(row[kind + "_sha256"] == originals[module][kind + "_sha256"], "Original19 selected identity mismatch")
        pairs[module] = (kept[row["source_path"]], kept[row["object_path"]])
    save(output / "original19/input-validation.json", {"status": "EXACT_ARCHIVE_AND_ALL_244_MEMBERS_BOUND",
         "archive_sha256": spec["archive_sha256"], "manifest_sha256": sha(mraw), "selected_modules": sorted(selected),
         "prior_standalone_receipts_preserved": True, "old_dependency_builds": 0, "old_dependency_replays": 0})
    return pairs

def prepare(args, c):
    need(not args.output.exists(), "Use a fresh intake output directory")
    args.output.mkdir(parents=True)
    state = {"status": "BINDING_ACCEPTED_INPUTS", "canonical_gate": False,
             "old_dependency_builds": 0, "old_dependency_replays": 0, "native_invocations": []}
    save(args.output / "progress.json", state)
    try:
        pairs = {}
        for kind, values in (("CANONICAL_FRESH38", fresh38(args.fresh38, load(args.packet / "import-donor.json"), args.output / "evidence")),
                             ("CANONICAL_COMMON2_SELECTED_OBJECT", common(args.common2, load(args.packet / "accepted-eight-donor.json"), args.output / "evidence")),
                             ("RESEARCHER19_ACCEPTED_STANDALONE", original19(args.original19, c, args.packet, args.output / "evidence"))):
            for row in c["accepted_imports"]:
                if row["donor_kind"] == kind:
                    pairs[row["module"]] = values[row["module"]]
        need(len(pairs) == 53, "Accepted input count mismatch")
        rows = []
        for row in c["accepted_imports"]:
            src, obj = pairs[row["module"]]
            need(sha(src) == row["source_sha256"] and len(src) == row["source_bytes"]
                 and sha(obj) == row["object_sha256"], "Selected input mismatch")
            for kind, data in (("source", src), ("object", obj)):
                copy(data, member(args.output, row[kind + "_path"]))
            rows.append(dict(row, object_bytes=len(obj)))
        for target in c["targets"]:
            raw = read(member(args.packet, target["packet_source_path"]))
            need(sha(raw) == target["source_sha256"] and len(raw) == target["source_bytes"], "New source mismatch")
            copy(raw, member(args.output, target["source_path"]))
        context = {"status": "EXACT_53_ACCEPTED_INPUTS_READY", "canonical_gate": False,
                   "manifest_sha256": args.expected_manifest, "accepted_imports": rows,
                   "overlap_variant_provenance": c["overlap_variant_provenance"],
                   "variant_policy": c["variant_policy"], "native_invocations": [],
                   "canonical_ledger_mutations": False, "old_dependency_builds": 0, "old_dependency_replays": 0}
        save(args.output / "input-context.json", context)
        state.update(status="EXACT_53_ACCEPTED_INPUTS_READY", input_context_sha256=sha(read(args.output / "input-context.json")))
    except BaseException as error:
        state.update(status="INPUT_INTAKE_FAILED", error={"type": type(error).__name__, "message": str(error)})
        raise
    finally:
        save(args.output / "progress.json", state)

def postcheck(args, c):
    result = {"status": "POSTCHECK_RUNNING", "old_dependency_builds": 0, "old_dependency_replays": 0,
              "native_invocations": [], "canonical_ledger_mutations": False, "checked_modules": []}
    try:
        for row in c["accepted_imports"]:
            for kind in ("source", "object"):
                raw = read(member(args.inputs, row[kind + "_path"]))
                need(sha(raw) == row[kind + "_sha256"], "Accepted input changed after gate")
            result["checked_modules"].append(row["module"])
        for row in c["targets"]:
            need(sha(read(member(args.inputs, row["source_path"]))) == row["source_sha256"], "Target source changed")
        allowed = {r["object_path"] for r in c["accepted_imports"]}
        allowed.update(r["source_path"].removesuffix(".lean") + ".olean" for r in c["targets"])
        actual = {p.relative_to(args.inputs).as_posix() for p in (args.inputs / "lean").rglob("*.olean")}
        need(actual <= allowed and len(actual) >= 53, "Unexpected post-gate project object")
        need(not list((args.inputs / "lean").rglob("*.trace"))
             and not list((args.inputs / "lean").rglob("kernel-replay-ok.json")), "Canonical state was created")
        result.update(status="ALL_53_ACCEPTED_INPUTS_AND_NEW_SOURCES_UNCHANGED", accepted_module_count=53)
    except BaseException as error:
        result.update(status="POSTCHECK_FAILED", error={"type": type(error).__name__, "message": str(error)})
        raise
    finally:
        save(args.output / "input-postcheck.json", result)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("bind", "transport", "prepare", "postcheck"))
    parser.add_argument("--packet", type=Path, required=True)
    parser.add_argument("--expected-manifest", required=True)
    parser.add_argument("--output", type=Path, required=True)
    for name in ("workflow", "fresh38", "common2", "original19", "inputs"):
        parser.add_argument("--" + name, type=Path)
    args = parser.parse_args()
    for k, v in vars(args).items():
        if isinstance(v, Path):
            setattr(args, k, Path(os.path.abspath(v)))
    c = packet(args)
    {"bind": bind, "transport": transport, "prepare": prepare, "postcheck": postcheck}[args.mode](args, c)

if __name__ == "__main__":
    main()

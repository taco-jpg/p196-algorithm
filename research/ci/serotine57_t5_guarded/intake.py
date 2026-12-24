#!/usr/bin/env python3
"""Fixed Guarded/T11 input binding and transport; this file launches no processes."""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import zipfile
import urllib.request

REPO = "taco-jpg/p196-algorithm"
TOOLCHAIN = "leanprover/lean4:v4.19.0"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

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

CORE = "P196.X07FiveReturnFullGauge.IncomingFourCore"
WIDTH = "P196.X07FiveReturnFullGauge.IncomingFourWidth"
SCALAR = "P196.X07FiveReturnMinimality.Scalar"

def scalar_row(s):
    stem = SCALAR.replace(".", "/")
    return {"module": SCALAR, "source_path": "lean/" + stem + ".lean",
        "source_sha256": s["source"]["sha256"], "source_bytes": s["source"]["bytes"],
        "object_path": "lean/" + stem + ".olean", "object_sha256": s["object"]["sha256"],
        "object_bytes": s["object"]["bytes"], "canonical_key_provenance": None,
        "trace_sha256_provenance": None, "donor_kind": "RESEARCHER71_ACCEPTED_STANDALONE",
        "prior_hosted_run_id": s["prior_hosted_run_id"], "storage_commit": s["storage_commit"]}

def packet(args):
    c = load(args.packet / "input-manifest.json", args.expected_manifest)
    need(c["schema"] == "p196-guarded-t11-standalone-v1" and c["canonical_gate"] is False
         and c["old_dependency_builds"] == c["old_dependency_replays"] == 0, "Wrong standalone contract")
    need(len(c["accepted_imports"]) == 55 and len(c["targets"]) == 2
         and [len(t["endpoints"]) for t in c["targets"]] == [3, 2], "Wrong proof scope")
    names = [r["module"] for r in c["accepted_imports"]] + [r["module"] for r in c["targets"]]
    need(len(names) == len(set(names)) == 57 and WIDTH not in names, "Duplicate or out-of-scope module")
    need(all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", n)
             and n.split(".")[0] not in {"Init", "Lean", "Std", "Lake"} for n in names), "Invalid module name")
    records = {r["path"]: r for r in c["files"]}
    need(len(records) == len(c["files"])
         and inventory(args.packet) == set(records) | {"input-manifest.json"}, "Packet inventory mismatch")
    for name, row in records.items():
        raw = read(member(args.packet, name))
        need(len(raw) == row["bytes"] and sha(raw) == row["sha256"], "Frozen packet mismatch: " + name)
    donor = load(args.packet / "accepted-corewidth-donor.json")
    context = load(args.packet / "core-accepted-context.json")
    s = load(args.packet / "scalar-intake.json")
    expected = [r for r in donor["accepted_modules"] if r["module"] != WIDTH] + [scalar_row(s)]
    need(c["accepted_imports"] == expected
         and context["accepted_modules"] == donor["accepted_modules"]
         and c["overlap_variant_provenance"] == context["overlap_variant_provenance"],
         "Changed accepted source/object selection")
    return c

def bind(args, c):
    need(os.environ.get("GITHUB_REPOSITORY") == REPO
         and os.environ.get("GITHUB_REF_NAME") == "ci/serotine57-t5-gauge", "Unexpected hosted scope")
    raw = read(args.workflow).decode()
    need(raw.count(args.expected_manifest) == 1, "Unexpected manifest binding count")
    template = raw.replace(args.expected_manifest, "__P196_MANIFEST_SHA256__").encode()
    need(sha(template) == c["workflow_template_sha256"]
         and template == read(args.packet / "workflow.template.yml"), "Workflow provenance mismatch")
    save(args.output / "source-scope.json", {"status": "SOURCE_SCOPE_BOUND",
        "source_commit": os.environ["GITHUB_SHA"], "manifest_sha256": args.expected_manifest,
        "workflow_sha256": sha(raw.encode()), "canonical_gate": False, "accepted_inputs": 55,
        "new_modules": [t["module"] for t in c["targets"]], "new_endpoint_count": 5,
        "old_dependency_builds": 0, "old_dependency_replays": 0})

def github(path, maximum):
    need(os.environ.get("GITHUB_ACTIONS") == "true", "Hosted transport only")
    request = urllib.request.Request("https://api.github.com/repos/" + REPO + path,
        headers={"Authorization": "Bearer " + os.environ["GH_TOKEN"],
                 "Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28"})
    with urllib.request.urlopen(request, timeout=60) as response:
        raw = response.read(maximum + 1)
    need(len(raw) <= maximum, "GitHub response too large")
    return decode(raw)

def transport(args, c):
    d = load(args.packet / "accepted-corewidth-donor.json")
    metadata = github("/actions/artifacts/" + str(d["artifact_id"]), 2 * 1024**2)
    need(metadata["id"] == d["artifact_id"] and not metadata["expired"]
         and metadata["name"] == d["artifact_name"] and metadata["size_in_bytes"] == d["artifact_bytes"]
         and metadata["digest"] == "sha256:" + d["artifact_zip_sha256"]
         and metadata["workflow_run"]["id"] == d["run_id"]
         and metadata["workflow_run"]["head_sha"] == d["source_commit"], "Core artifact identity mismatch")
    save(args.output / "core-donor-metadata.json", metadata)
    s = load(args.packet / "scalar-intake.json")
    a = s["archive"]
    result = github("/git/blobs/" + a["git_blob"], 2 * 1024**2)
    need(result["sha"] == a["git_blob"] and result["size"] == a["bytes"]
         and result["encoding"] == "base64", "Scalar blob metadata mismatch")
    raw = base64.b64decode("".join(result["content"].split()), validate=True)
    need(len(raw) == a["bytes"] and sha(raw) == a["sha256"]
         and hashlib.sha1(("blob " + str(len(raw)) + "\x00").encode() + raw).hexdigest() == a["git_blob"],
         "Scalar archive byte mismatch")
    copy(raw, args.output / "scalar-original-evidence.zip")
    save(args.output / "scalar-transport.json", {"status": "EXACT_ACCEPTED_SCALAR_ARCHIVE_BOUND", **a})

def core_pairs(root, d, output):
    rows = {r["path"]: r for r in d["files"]}
    need(len(rows) == len(d["files"]) == 475 and inventory(root) == set(rows), "Core archive inventory mismatch")
    for name, row in rows.items():
        raw = read(member(root, name))
        need(len(raw) == row["bytes"] and sha(raw) == row["sha256"], "Core artifact file mismatch")
        if not name.startswith("inputs/lean/"):
            copy(raw, member(output / "corewidth", name))
    r = load(root / "gate/receipt.json", d["raw_gate_receipt_sha256"])
    need(r["status"] == "PASS_SCOPED" and r["source_commit"] == d["source_commit"]
         and r["run_id"] == str(d["run_id"]) and r["canonical_gate"] is False
         and (r["accepted_input_count"], r["accepted_new_module_count"], r["audited_endpoint_count"]) == (53, 2, 8)
         and r["old_dependency_builds"] == r["old_dependency_replays"] == 0, "Incomplete Core/Width acceptance")
    old = load(root / "inputs/input-context.json", d["old53_source_context_sha256"])
    need(len(old["accepted_imports"]) == 53, "Original accepted context mismatch")
    post = load(root / "input-postcheck.json", d["raw_input_postcheck_sha256"])
    need(post["status"] == "ALL_53_ACCEPTED_INPUTS_AND_NEW_SOURCES_UNCHANGED"
         and post["accepted_module_count"] == 53 and not post["native_invocations"], "Original postcheck mismatch")
    modules = {x["module"]: x for x in r["modules"]}
    need(set(modules) == {CORE, WIDTH}, "Original fresh-module scope mismatch")
    for name, item in modules.items():
        need(item == load(root / "gate" / name / "receipt.json") and item["status"] == "PASS_SCOPED"
             and item["same_object_official_replay"] and item["imported_complete_type_ascriptions_passed"]
             and item["canonical_kernel_key"] is item["trace_sha256"] is None, "Prior module receipt mismatch")
        need(all(s["status"] == "PASSED" and s["returncode"] == 0 for s in item["stages"]), "Prior stage failed")
        need(all(set(a) <= ALLOWED for a in item["observed_axioms"].values()), "Prior unapproved axiom")
    pairs = {}
    for row in d["accepted_modules"]:
        if row["module"] == WIDTH:
            continue
        src = read(member(root / "inputs", row["source_path"]))
        obj = read(member(root / "inputs", row["object_path"]))
        need(sha(src) == row["source_sha256"] and len(src) == row["source_bytes"]
             and sha(obj) == row["object_sha256"] and len(obj) == row["object_bytes"], "Accepted Core context changed")
        pairs[row["module"]] = (src, obj)
    need(len(pairs) == 54 and CORE in pairs and WIDTH not in pairs, "Incorrect retained Core input closure")
    return pairs

def scalar_pair(archive, s, output):
    need(s["status"] == "PASS_EXACT_BYTES_PRIOR_STANDALONE_ACCEPTANCE_REUSED"
         and s["prior_acceptance_status"] == "ACCEPTED_STANDALONE_EXACT_SOURCE_AND_OBJECT"
         and s["module"] == SCALAR and s["source"]["imports"] == ["Std"]
         and s["object"]["trace"] is s["object"]["canonical_lake_key"] is None, "Unaccepted Scalar descriptor")
    need([x["stage"] for x in s["prior_stage_receipts"]] == ["compile", "official_replay", "imported_audit"]
         and all(x["status"] == "passed" and x["returncode"] == 0 for x in s["prior_stage_receipts"]),
         "Scalar prior acceptance incomplete")
    raw = read(archive, 2 * 1024**2)
    need(len(raw) == s["archive"]["bytes"] and sha(raw) == s["archive"]["sha256"], "Scalar archive mismatch")
    pins = {r["path"]: r for r in s["members"]}
    need(len(pins) == len(s["members"]) == 14, "Scalar inventory mismatch")
    seen, values = set(), {}
    with zipfile.ZipFile(archive) as bundle:
        for info in bundle.infolist():
            member(output, info.filename)
            need(not info.is_dir() and not stat.S_ISLNK(info.external_attr >> 16)
                 and info.filename not in seen and info.filename in pins, "Invalid Scalar archive member")
            row = pins[info.filename]
            need(info.file_size == row["bytes"], "Scalar member size mismatch")
            data = bundle.read(info)
            need(len(data) == row["bytes"] and sha(data) == row["sha256"], "Scalar member hash mismatch")
            copy(data, member(output / "scalar71/original", info.filename))
            values["original/" + info.filename] = data
            seen.add(info.filename)
    need(seen == set(pins), "Missing Scalar evidence")
    src, obj = values[s["source"]["path"]], values[s["object"]["path"]]
    need(sha(src) == s["source"]["sha256"] and sha(obj) == s["object"]["sha256"], "Scalar selected pair mismatch")
    return src, obj

def prepare(args, c):
    need(not args.output.exists(), "Use a fresh intake output directory")
    args.output.mkdir(parents=True)
    state = {"status": "BINDING_ACCEPTED_INPUTS", "canonical_gate": False,
             "old_dependency_builds": 0, "old_dependency_replays": 0, "native_invocations": []}
    save(args.output / "progress.json", state)
    try:
        pairs = core_pairs(args.core, load(args.packet / "accepted-corewidth-donor.json"), args.output / "evidence")
        s = load(args.packet / "scalar-intake.json")
        pairs[SCALAR] = scalar_pair(args.scalar, s, args.output / "evidence")
        need(len(pairs) == 55, "Accepted pair count mismatch")
        for row in c["accepted_imports"]:
            src, obj = pairs[row["module"]]
            for kind, raw in (("source", src), ("object", obj)):
                need(sha(raw) == row[kind + "_sha256"] and len(raw) == row[kind + "_bytes"], "Selected pair mismatch")
                copy(raw, member(args.output, row[kind + "_path"]))
        for target in c["targets"]:
            raw = read(member(args.packet, target["packet_source_path"]))
            need(sha(raw) == target["source_sha256"] and len(raw) == target["source_bytes"], "New source mismatch")
            copy(raw, member(args.output, target["source_path"]))
        context = {"status": "EXACT_55_ACCEPTED_INPUTS_READY", "canonical_gate": False,
            "manifest_sha256": args.expected_manifest, "accepted_imports": c["accepted_imports"],
            "overlap_variant_provenance": c["overlap_variant_provenance"], "variant_policy": c["variant_policy"],
            "native_invocations": [], "canonical_ledger_mutations": False,
            "old_dependency_builds": 0, "old_dependency_replays": 0}
        save(args.output / "input-context.json", context)
        state.update(status="EXACT_55_ACCEPTED_INPUTS_READY", input_context_sha256=sha(read(args.output / "input-context.json")))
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
                need(sha(read(member(args.inputs, row[kind + "_path"]))) == row[kind + "_sha256"], "Accepted input changed")
            result["checked_modules"].append(row["module"])
        for row in c["targets"]:
            need(sha(read(member(args.inputs, row["source_path"]))) == row["source_sha256"], "Target source changed")
        allowed = {r["object_path"] for r in c["accepted_imports"]}
        allowed.update(r["source_path"].removesuffix(".lean") + ".olean" for r in c["targets"])
        actual = {p.relative_to(args.inputs).as_posix() for p in (args.inputs / "lean").rglob("*.olean")}
        need(actual <= allowed and len(actual) >= 55, "Unexpected post-gate object")
        need(not list((args.inputs / "lean").rglob("*.trace"))
             and not list((args.inputs / "lean").rglob("kernel-replay-ok.json")), "Canonical state created")
        result.update(status="ALL_55_ACCEPTED_INPUTS_AND_NEW_SOURCES_UNCHANGED", accepted_module_count=55)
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
    for name in ("workflow", "core", "scalar", "inputs"):
        parser.add_argument("--" + name, type=Path)
    args = parser.parse_args()
    for k, v in vars(args).items():
        if isinstance(v, Path):
            setattr(args, k, Path(os.path.abspath(v)))
    c = packet(args)
    {"bind": bind, "transport": transport, "prepare": prepare, "postcheck": postcheck}[args.mode](args, c)

if __name__ == "__main__":
    main()


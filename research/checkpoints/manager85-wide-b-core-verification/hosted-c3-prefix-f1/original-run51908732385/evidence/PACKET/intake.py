#!/usr/bin/env python3
"""Fixed ScalarWidth, SharpEvenAncestry and local WideB gate; accepted inputs are copied without native execution."""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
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

RESIDUE = "P196.X07FiveReturnFullGauge.ResidueTimeAncestry"
TARGET = "P196.X07FiveReturnFullGauge.FourReturnIntake"
NEW_TARGETS = ["P196.X07FiveReturnFullGauge.ScalarWidthTransport",
               "P196.X07FiveReturnFullGauge.SharpEvenAncestry", "P196.X07WideBMiddleFour"]
PREFIX_ENDPOINTS = ["X07FiveReturnFullGauge.even_family_source_time_residue_cases",
                    "X07FiveReturnFullGauge.residue_nine_ten_no_even_family_source"]

def packet(args):
    c = load(args.packet / "input-manifest.json", args.expected_manifest)
    need(c["schema"] == "p196-sharp-wide-standalone-v1" and c["canonical_gate"] is False
         and c["old_dependency_builds"] == c["old_dependency_replays"] == 0, "Wrong standalone contract")
    need(len(c["accepted_imports"]) == 61 and len(c["targets"]) == 3
         and [t["module"] for t in c["targets"]] == NEW_TARGETS
         and [len(t["endpoints"]) for t in c["targets"]] == [1, 2, 1], "Wrong fixed three-target proof scope")
    names = [r["module"] for r in c["accepted_imports"]] + NEW_TARGETS
    need(len(names) == len(set(names)) == 64 and RESIDUE in names, "Duplicate or missing accepted module")
    need(all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", n)
             and n.split(".")[0] not in {"Init", "Lean", "Std", "Lake"} for n in names), "Invalid module name")
    records = {r["path"]: r for r in c["files"]}
    need(len(records) == len(c["files"])
         and inventory(args.packet) == set(records) | {"input-manifest.json"}, "Packet inventory mismatch")
    for name, row in records.items():
        raw = read(member(args.packet, name))
        need(len(raw) == row["bytes"] and sha(raw) == row["sha256"], "Frozen packet mismatch: " + name)
    d = load(args.packet / "accepted-residue-donor.json")
    context = load(args.packet / "residue-accepted-context.json")
    need(d["schema"] == "p196-accepted-residue-prefix-donor-v1" and d["accepted_prefix_only"] is True
         and d["whole_run_conclusion"] == "failure" and d["whole_gate_status"] == "FAILED_NOT_ACCEPTED"
         and d["new_module_order"] == [RESIDUE] and d["failed_module_order"] == [TARGET]
         and d["canonical_gate"] is False, "Wrong partial acceptance donor")
    need(c["accepted_imports"] == d["accepted_modules"] == context["accepted_modules"]
         and len(d["accepted_modules"]) == 61 and d["accepted_modules"][-1]["module"] == RESIDUE
         and sha(read(args.packet / "residue-accepted-context.json")) == d["accepted_context_sha256"]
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
        "workflow_sha256": sha(raw.encode()), "canonical_gate": False, "accepted_inputs": 61,
        "new_modules": [t["module"] for t in c["targets"]], "new_endpoint_count": 4,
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
    d = load(args.packet / "accepted-residue-donor.json")
    metadata = github("/actions/artifacts/" + str(d["artifact_id"]), 2 * 1024**2)
    need(metadata["id"] == d["artifact_id"] and not metadata["expired"]
         and metadata["name"] == d["artifact_name"] and metadata["size_in_bytes"] == d["artifact_bytes"]
         and metadata["digest"] == "sha256:" + d["artifact_zip_sha256"]
         and metadata["workflow_run"]["id"] == d["run_id"]
         and metadata["workflow_run"]["head_sha"] == d["source_commit"], "Partial artifact identity mismatch")
    save(args.output / "residue-donor-metadata.json", metadata)

def donor_pairs(root, d, c, output):
    rows = {r["path"]: r for r in d["files"]}
    need(len(rows) == len(d["files"]) == 696 and inventory(root) == set(rows), "Partial artifact inventory mismatch")
    for name, row in rows.items():
        raw = read(member(root, name))
        need(len(raw) == row["bytes"] and sha(raw) == row["sha256"], "Partial artifact file mismatch")
        # Preserve every prior file, including the failed source/ilean, outside LEAN_PATH.
        copy(raw, member(output / "fourreturn1", name))
    r = load(root / "gate/receipt.json", d["raw_gate_receipt_sha256"])
    need(r["status"] == "FAILED_NOT_ACCEPTED" and r["source_commit"] == d["source_commit"]
         and r["run_id"] == str(d["run_id"]) and r["canonical_gate"] is False
         and r["manifest_sha256"] == d["manifest_sha256"]
         and (r["accepted_input_count"], r["new_module_count"], r["endpoint_count"]) == (60, 2, 6)
         and "accepted_new_module_count" not in r and "audited_endpoint_count" not in r
         and r["old_dependency_builds"] == r["old_dependency_replays"] == 0, "Wrong whole-run failure boundary")
    runtime = load(root / "runtime-receipt.json", d["runtime_receipt_sha256"])
    need(runtime["lean_binary"]["sha256"] == c["official_runtime"]["lean_binary_sha256"]
         and runtime["checker_binary"]["sha256"] == c["official_runtime"]["checker_binary_sha256_existing_hosted_recipe"]
         and runtime["checker_source_commit"] == c["official_runtime"]["checker_source_commit"]
         and runtime["workflow_commit"] == d["source_commit"] and runtime["workflow_run_id"] == str(d["run_id"]),
         "Prior official runtime identity mismatch")
    old = load(root / "inputs/input-context.json", d["old60_source_context_sha256"])
    need(old["status"] == "EXACT_60_ACCEPTED_INPUTS_READY" and old["accepted_imports"] == c["accepted_imports"][:60]
         and old["overlap_variant_provenance"] == c["overlap_variant_provenance"], "Original old60 context mismatch")
    post = load(root / "input-postcheck.json", d["raw_input_postcheck_sha256"])
    need(post["status"] == "ALL_60_ACCEPTED_INPUTS_AND_NEW_SOURCES_UNCHANGED"
         and post["accepted_module_count"] == 60 and not post["native_invocations"], "Original postcheck mismatch")
    need([x["module"] for x in r["modules"]] == [RESIDUE, TARGET], "Wrong original target order")
    accepted, failed = r["modules"]
    need(accepted == load(root / "gate" / RESIDUE / "receipt.json") and accepted["status"] == "PASS_SCOPED"
         and accepted["same_object_official_replay"] and accepted["imported_complete_type_ascriptions_passed"]
         and accepted["canonical_kernel_key"] is accepted["trace_sha256"] is None
         and accepted["endpoints"] == PREFIX_ENDPOINTS, "Unaccepted Residue prefix")
    need(accepted["input_context_sha256"] == d["old60_source_context_sha256"]
         and [s["name"] for s in accepted["stages"]] == ["compile", "official-replay", "imported-audit"],
         "Wrong Residue proof context or stages")
    for stage in accepted["stages"]:
        need(stage == load(root / "gate" / RESIDUE / (stage["name"] + ".json"))
             and stage["status"] == "PASSED" and stage["returncode"] == 0
             and stage["process_group_cleanup"] == "KILLED_AND_REAPED", "Incomplete accepted prefix stage")
        log = read(member(root / "gate", stage["log"]))
        need(sha(log) == stage["log_sha256"] and len(log) == stage["log_bytes"], "Prefix log identity mismatch")
    replay = read(root / "gate" / RESIDUE / "official-replay.log").decode()
    need(re.findall(r"(?m)^replaying\s+(\S+)\s*$", replay) == [RESIDUE], "Wrong prefix replay module")
    audit_text = read(root / "gate" / RESIDUE / "imported-audit.log").decode()
    matches = list(re.finditer(r"'([^'\n]+)'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", audit_text))
    observed = {m.group(1): [x.strip() for x in (m.group(2) or "").split(",") if x.strip()] for m in matches}
    need([m.group(1) for m in matches] == PREFIX_ENDPOINTS and observed == accepted["observed_axioms"]
         and all(set(x) <= ALLOWED for x in observed.values()), "Unapproved or incomplete prefix axiom audit")
    need(failed == load(root / "gate" / TARGET / "receipt.json") and failed["status"] == "FAILED_NOT_ACCEPTED"
         and "object_sha256" not in failed and [s["name"] for s in failed["stages"]] == ["compile"]
         and failed["stages"][0]["status"] == "FAILED" and failed["stages"][0]["returncode"] == 1,
         "Changed failed-target boundary")
    need(not (root / "inputs/lean" / (TARGET.replace(".", "/") + ".olean")).exists(),
         "Failed target unexpectedly has an object")
    pairs = {}
    for row in d["accepted_modules"]:
        src = read(member(root / "inputs", row["source_path"]))
        obj = read(member(root / "inputs", row["object_path"]))
        need(sha(src) == row["source_sha256"] and len(src) == row["source_bytes"]
             and sha(obj) == row["object_sha256"] and len(obj) == row["object_bytes"], "Accepted pair changed")
        pairs[row["module"]] = (src, obj)
    need(len(pairs) == 61 and TARGET not in pairs and RESIDUE in pairs
         and sha(pairs[RESIDUE][0]) == accepted["source_sha256"]
         and sha(pairs[RESIDUE][1]) == accepted["object_sha256"], "Wrong accepted prefix selection")
    for name in ("after-compile", "after-replay", "after-audit"):
        check = load(root / "gate" / RESIDUE / (name + ".json"))
        need(check["status"] == "EXACT_INPUT_AND_GENERATED_OBJECTS_UNCHANGED"
             and check["accepted_input_count"] == 60 and check["generated"] == {
                 RESIDUE: {"object_sha256": accepted["object_sha256"], "object_bytes": accepted["object_bytes"]}},
             "Prefix same-object snapshot changed")
    return pairs

def prepare(args, c):
    need(not args.output.exists(), "Use a fresh intake output directory")
    args.output.mkdir(parents=True)
    state = {"status": "BINDING_ACCEPTED_INPUTS", "canonical_gate": False,
             "old_dependency_builds": 0, "old_dependency_replays": 0, "native_invocations": []}
    save(args.output / "progress.json", state)
    try:
        pairs = donor_pairs(args.donor, load(args.packet / "accepted-residue-donor.json"), c, args.output / "evidence")
        for row in c["accepted_imports"]:
            src, obj = pairs[row["module"]]
            for kind, raw in (("source", src), ("object", obj)):
                need(sha(raw) == row[kind + "_sha256"] and len(raw) == row[kind + "_bytes"], "Selected pair mismatch")
                copy(raw, member(args.output, row[kind + "_path"]))
        for target in c["targets"]:
            raw = read(member(args.packet, target["packet_source_path"]))
            need(sha(raw) == target["source_sha256"] and len(raw) == target["source_bytes"], "New source mismatch")
            copy(raw, member(args.output, target["source_path"]))
        context = {"status": "EXACT_61_ACCEPTED_INPUTS_READY", "canonical_gate": False,
            "manifest_sha256": args.expected_manifest, "accepted_imports": c["accepted_imports"],
            "overlap_variant_provenance": c["overlap_variant_provenance"], "variant_policy": c["variant_policy"],
            "native_invocations": [], "canonical_ledger_mutations": False,
            "old_dependency_builds": 0, "old_dependency_replays": 0}
        save(args.output / "input-context.json", context)
        state.update(status="EXACT_61_ACCEPTED_INPUTS_READY", input_context_sha256=sha(read(args.output / "input-context.json")))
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
        need(actual <= allowed and len(actual) >= 61, "Unexpected post-gate object")
        need(not list((args.inputs / "lean").rglob("*.trace"))
             and not list((args.inputs / "lean").rglob("kernel-replay-ok.json")), "Canonical state created")
        result.update(status="ALL_61_ACCEPTED_INPUTS_AND_NEW_SOURCES_UNCHANGED", accepted_module_count=61)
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
    for name in ("workflow", "donor", "inputs"):
        parser.add_argument("--" + name, type=Path)
    args = parser.parse_args()
    for k, v in vars(args).items():
        if isinstance(v, Path):
            setattr(args, k, Path(os.path.abspath(v)))
    c = packet(args)
    {"bind": bind, "transport": transport, "prepare": prepare, "postcheck": postcheck}[args.mode](args, c)

if __name__ == "__main__":
    main()


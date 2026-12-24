#!/usr/bin/env python3
"""Fixed ResidueTimeAncestry/FourReturnIntake input binding; no subprocess execution."""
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

CORE = "P196.X07FiveReturnFullGauge.IncomingFourCore"
WIDTH = "P196.X07FiveReturnFullGauge.IncomingFourWidth"
SCALAR = "P196.X07FiveReturnMinimality.Scalar"
FOUR = "P196.X07FiveReturnFullGauge.FourGaugeTransport"
BOUNDARY = "P196.X07FiveReturnFullGauge.GuardBoundaryIntake"
FACTOR = "P196.X07FiveReturnFullGauge.GuardedFactorization"
T11 = "P196.X07FiveReturnFullGauge.GuardedT11Intake"
COMMON_SELECTED = ["P196.X07FiveReturnFullGauge." + n for n in ("Ancestry", "Exit", "FastAbsorption")]
COMMON_EVIDENCE = "_temp/serotine57-t5-gauge-verification"
COMMON_LEAN = "p196-algorithm/p196-algorithm/lean"
TARGETS = ["P196.X07FiveReturnFullGauge.ResidueTimeAncestry",
           "P196.X07FiveReturnFullGauge.FourReturnIntake"]

def common_selected_rows(d):
    files = {r["path"]: r for r in d["files"]}
    result = []
    for name in COMMON_SELECTED:
        stem = name.replace(".", "/")
        src = files[COMMON_LEAN + "/" + stem + ".lean"]
        obj = files[COMMON_LEAN + "/.lake/build/lib/lean/" + stem + ".olean"]
        trace = files[COMMON_LEAN + "/.lake/build/lib/lean/" + stem + ".trace"]
        need(src["sha256"] == d["source_sha256"][name], "Common source provenance mismatch")
        result.append({"module": name, "source_path": "lean/" + stem + ".lean",
            "source_sha256": src["sha256"], "source_bytes": src["bytes"],
            "object_path": "lean/" + stem + ".olean", "object_sha256": obj["sha256"], "object_bytes": obj["bytes"],
            "donor_artifact_id": 17800103506, "donor_kind": "CANONICAL_COMMON2_SELECTED_OBJECT",
            "canonical_key_provenance": d["accepted_eight_keys"][name], "trace_sha256_provenance": trace["sha256"]})
    return result

def packet(args):
    c = load(args.packet / "input-manifest.json", args.expected_manifest)
    need(c["schema"] == "p196-four-return-standalone-v1" and c["canonical_gate"] is False
         and c["old_dependency_builds"] == c["old_dependency_replays"] == 0, "Wrong standalone contract")
    need(len(c["accepted_imports"]) == 60 and len(c["targets"]) == 2
         and [len(t["endpoints"]) for t in c["targets"]] == [2, 4]
         and [t["module"] for t in c["targets"]] == TARGETS, "Wrong proof scope")
    names = [r["module"] for r in c["accepted_imports"]] + TARGETS
    need(len(names) == len(set(names)) == 62 and not {WIDTH, BOUNDARY, T11} & set(names),
         "Duplicate or out-of-scope module")
    need(all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", n)
             and n.split(".")[0] not in {"Init", "Lean", "Std", "Lake"} for n in names), "Invalid module name")
    records = {r["path"]: r for r in c["files"]}
    need(len(records) == len(c["files"])
         and inventory(args.packet) == set(records) | {"input-manifest.json"}, "Packet inventory mismatch")
    for name, row in records.items():
        raw = read(member(args.packet, name))
        need(len(raw) == row["bytes"] and sha(raw) == row["sha256"], "Frozen packet mismatch: " + name)
    d = load(args.packet / "accepted-fourboundary-donor.json")
    g = load(args.packet / "accepted-guarded-donor.json")
    common_d = load(args.packet / "accepted-eight-donor.json")
    context = load(args.packet / "fourboundary-accepted-context.json")
    need(d["schema"] == "p196-accepted-fourboundary-donor-v1" and d["new_module_order"] == [FOUR, BOUNDARY]
         and g["schema"] == "p196-accepted-guarded-donor-v1" and g["new_module_order"] == [FACTOR, T11]
         and len(d["accepted_modules"]) == len(g["accepted_modules"]) == 57
         and d["canonical_gate"] is g["canonical_gate"] is False, "Wrong accepted standalone donors")
    base = [r for r in d["accepted_modules"] if r["module"] != BOUNDARY]
    factor = [r for r in g["accepted_modules"] if r["module"] == FACTOR]
    need(len(base) == 56 and len(factor) == 1 and common_d["artifact_id"] == 17800103506,
         "Changed donor selection")
    need(c["accepted_imports"] == base + factor + common_selected_rows(common_d)
         and context["accepted_modules"] == d["accepted_modules"]
         and sha(read(args.packet / "fourboundary-accepted-context.json")) == d["accepted_context_sha256"]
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
        "workflow_sha256": sha(raw.encode()), "canonical_gate": False, "accepted_inputs": 60,
        "new_modules": [t["module"] for t in c["targets"]], "new_endpoint_count": 6,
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
    for label, filename in (("fourboundary", "accepted-fourboundary-donor.json"),
                            ("guarded", "accepted-guarded-donor.json"),
                            ("common8", "accepted-eight-donor.json")):
        d = load(args.packet / filename)
        metadata = github("/actions/artifacts/" + str(d["artifact_id"]), 2 * 1024**2)
        need(metadata["id"] == d["artifact_id"] and not metadata["expired"]
             and metadata["name"] == d["artifact_name"] and metadata["size_in_bytes"] == d["artifact_bytes"]
             and metadata["digest"] == "sha256:" + d["artifact_zip_sha256"]
             and metadata["workflow_run"]["id"] == d["run_id"]
             and metadata["workflow_run"]["head_sha"] == d["source_commit"], "Donor artifact identity mismatch")
        save(args.output / (label + "-donor-metadata.json"), metadata)

def check_standalone_receipts(root, d, c, endpoint_count, expected_modules):
    r = load(root / "gate/receipt.json", d["raw_gate_receipt_sha256"])
    need(r["status"] == "PASS_SCOPED" and r["source_commit"] == d["source_commit"]
         and r["run_id"] == str(d["run_id"]) and r["canonical_gate"] is False
         and r["manifest_sha256"] == d["manifest_sha256"]
         and (r["accepted_input_count"], r["accepted_new_module_count"], r["audited_endpoint_count"]) == (55, 2, endpoint_count)
         and r["old_dependency_builds"] == r["old_dependency_replays"] == 0, "Incomplete standalone donor acceptance")
    runtime = load(root / "runtime-receipt.json", d["runtime_receipt_sha256"])
    need(runtime["lean_binary"]["sha256"] == c["official_runtime"]["lean_binary_sha256"]
         and runtime["checker_binary"]["sha256"] == c["official_runtime"]["checker_binary_sha256_existing_hosted_recipe"]
         and runtime["checker_source_commit"] == c["official_runtime"]["checker_source_commit"],
         "Prior official runtime identity mismatch")
    old = load(root / "inputs/input-context.json", d["old55_source_context_sha256"])
    need(old["status"] == "EXACT_55_ACCEPTED_INPUTS_READY" and old["accepted_imports"] == c["accepted_imports"][:55]
         and old["overlap_variant_provenance"] == c["overlap_variant_provenance"], "Original accepted context mismatch")
    post = load(root / "input-postcheck.json", d["raw_input_postcheck_sha256"])
    need(post["status"] == "ALL_55_ACCEPTED_INPUTS_AND_NEW_SOURCES_UNCHANGED"
         and post["accepted_module_count"] == 55 and not post["native_invocations"], "Original postcheck mismatch")
    modules = {x["module"]: x for x in r["modules"]}
    need(list(modules) == expected_modules, "Original fresh-module scope mismatch")
    pairs = {x["module"]: x for x in d["accepted_modules"]}
    for name, item in modules.items():
        need(item == load(root / "gate" / name / "receipt.json") and item["status"] == "PASS_SCOPED"
             and item["same_object_official_replay"] and item["imported_complete_type_ascriptions_passed"]
             and item["canonical_kernel_key"] is item["trace_sha256"] is None, "Prior module receipt mismatch")
        need([s["name"] for s in item["stages"]] == ["compile", "official-replay", "imported-audit"]
             and all(s["status"] == "PASSED" and s["returncode"] == 0 for s in item["stages"]), "Prior stage failed")
        need(all(set(a) <= ALLOWED for a in item["observed_axioms"].values()), "Prior unapproved axiom")
        need(item["source_sha256"] == pairs[name]["source_sha256"]
             and item["object_sha256"] == pairs[name]["object_sha256"], "Prior selected pair/receipt mismatch")


def base_pairs(root, d, c, output):
    rows = {r["path"]: r for r in d["files"]}
    need(len(rows) == len(d["files"]) == 596 and inventory(root) == set(rows), "Four/Boundary archive inventory mismatch")
    for name, row in rows.items():
        raw = read(member(root, name))
        need(len(raw) == row["bytes"] and sha(raw) == row["sha256"], "Four/Boundary artifact file mismatch")
        if not name.startswith("inputs/lean/"):
            copy(raw, member(output / "fourboundary", name))
    check_standalone_receipts(root, d, c, 7, [FOUR, BOUNDARY])
    pairs = {}
    for row in d["accepted_modules"]:
        if row["module"] == BOUNDARY:
            continue
        src = read(member(root / "inputs", row["source_path"]))
        obj = read(member(root / "inputs", row["object_path"]))
        need(sha(src) == row["source_sha256"] and len(src) == row["source_bytes"]
             and sha(obj) == row["object_sha256"] and len(obj) == row["object_bytes"], "Base selected pair changed")
        pairs[row["module"]] = (src, obj)
    need(len(pairs) == 56 and FOUR in pairs and BOUNDARY not in pairs, "Incorrect base input selection")
    return pairs

def guarded_one(root, base, d, c, pairs):
    rows = {r["path"]: r for r in d["files"]}
    need(len(rows) == len(d["files"]) == 546 and inventory(root) == set(rows), "Guarded archive inventory mismatch")
    for name, row in rows.items():
        raw = read(member(root, name))
        need(len(raw) == row["bytes"] and sha(raw) == row["sha256"], "Guarded artifact file mismatch")
        if not name.startswith("inputs/lean/"):
            need(raw == read(member(base / "inputs/evidence/guarded", name)), "Previously retained Guarded evidence changed")
    check_standalone_receipts(root, d, c, 5, [FACTOR, T11])
    selected = None
    for row in d["accepted_modules"]:
        if row["module"] == T11:
            continue
        src = read(member(root / "inputs", row["source_path"]))
        obj = read(member(root / "inputs", row["object_path"]))
        need(sha(src) == row["source_sha256"] and len(src) == row["source_bytes"]
             and sha(obj) == row["object_sha256"] and len(obj) == row["object_bytes"], "Guarded selected pair changed")
        if row["module"] == FACTOR:
            selected = (src, obj)
        else:
            need(pairs[row["module"]] == (src, obj), "A shared old55 variant changed")
    need(selected is not None and FACTOR not in pairs, "Missing or duplicate GuardedFactorization")
    return selected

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

def prepare(args, c):
    need(not args.output.exists(), "Use a fresh intake output directory")
    args.output.mkdir(parents=True)
    state = {"status": "BINDING_ACCEPTED_INPUTS", "canonical_gate": False,
             "old_dependency_builds": 0, "old_dependency_replays": 0, "native_invocations": []}
    save(args.output / "progress.json", state)
    try:
        pairs = base_pairs(args.base, load(args.packet / "accepted-fourboundary-donor.json"), c, args.output / "evidence")
        pairs[FACTOR] = guarded_one(args.guarded, args.base, load(args.packet / "accepted-guarded-donor.json"), c, pairs)
        common_d = load(args.packet / "accepted-eight-donor.json")
        common_pairs = common(args.common, common_d, args.output / "evidence")
        imported = {r["module"]: r for r in c["accepted_imports"]}
        for name, pair in common_pairs.items():
            if name in COMMON_SELECTED:
                need(name not in pairs, "Duplicate Common addition")
                pairs[name] = pair
                stem = name.replace(".", "/")
                trace = read(args.common / COMMON_LEAN / (".lake/build/lib/lean/" + stem + ".trace"))
                need(sha(trace) == imported[name]["trace_sha256_provenance"], "Common trace provenance mismatch")
                copy(trace, args.output / "evidence/common2/selected-traces" / (name + ".trace"))
            else:
                need(pairs[name] == pair and imported[name]["canonical_key_provenance"] == common_d["accepted_eight_keys"][name],
                     "Common shared source/object/key variant changed")
        need(all(imported[name]["canonical_key_provenance"] == key for name, key in common_d["old38_keys"].items()),
             "Common dependency ledger differs from selected fresh38")
        need(len(pairs) == 60, "Accepted pair count mismatch")
        for row in c["accepted_imports"]:
            src, obj = pairs[row["module"]]
            for kind, raw in (("source", src), ("object", obj)):
                need(sha(raw) == row[kind + "_sha256"] and len(raw) == row[kind + "_bytes"], "Selected pair mismatch")
                copy(raw, member(args.output, row[kind + "_path"]))
        for target in c["targets"]:
            raw = read(member(args.packet, target["packet_source_path"]))
            need(sha(raw) == target["source_sha256"] and len(raw) == target["source_bytes"], "New source mismatch")
            copy(raw, member(args.output, target["source_path"]))
        context = {"status": "EXACT_60_ACCEPTED_INPUTS_READY", "canonical_gate": False,
            "manifest_sha256": args.expected_manifest, "accepted_imports": c["accepted_imports"],
            "overlap_variant_provenance": c["overlap_variant_provenance"], "variant_policy": c["variant_policy"],
            "native_invocations": [], "canonical_ledger_mutations": False,
            "old_dependency_builds": 0, "old_dependency_replays": 0}
        save(args.output / "input-context.json", context)
        state.update(status="EXACT_60_ACCEPTED_INPUTS_READY", input_context_sha256=sha(read(args.output / "input-context.json")))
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
        need(actual <= allowed and len(actual) >= 60, "Unexpected post-gate object")
        need(not list((args.inputs / "lean").rglob("*.trace"))
             and not list((args.inputs / "lean").rglob("kernel-replay-ok.json")), "Canonical state created")
        result.update(status="ALL_60_ACCEPTED_INPUTS_AND_NEW_SOURCES_UNCHANGED", accepted_module_count=60)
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
    for name in ("workflow", "base", "guarded", "common", "inputs"):
        parser.add_argument("--" + name, type=Path)
    args = parser.parse_args()
    for k, v in vars(args).items():
        if isinstance(v, Path):
            setattr(args, k, Path(os.path.abspath(v)))
    c = packet(args)
    {"bind": bind, "transport": transport, "prepare": prepare, "postcheck": postcheck}[args.mode](args, c)

if __name__ == "__main__":
    main()


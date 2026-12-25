#!/usr/bin/env python3
"""Select original export53 proof bytes for two new callers; no proof execution."""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import sys

REPOSITORY = "taco-jpg/p196-algorithm"
PLAN_SCHEMA = "r93-direct196-new-callers-original-selection-v1"
HELPER_PIN = {"bytes": 35017, "sha256": "0797f1f7669fd3077e497491f8192266331b9dfef52d8c5f8e352d35a0d83802"}
HELPER_RELATIVE = "transport/global39-reuse-only/original-packet/restore_imports.py"
PROJECT_PREFIXES = ("P196.", "P196Research13.")
RESEARCH13 = {
    "P196Research13.BNonfullMinimumWidth",
    "P196Research13.BNonfullSuffix",
    "P196Research13.BNonfullSuffixNumeric",
}
ADDED = {
    "P196.Actual196NongrowthAdjacency.IncomingFifteenSixFifteenNine",
    "P196.Actual196NongrowthAdjacency.GrowingThirteenClockZeroOneProfile",
    "P196.Actual196NongrowthAdjacency.GrowingThirteenLateWidthEleven",
}
ROOTS = {
    "P196.Direct196Nongrowth.OneNineClockFrontier",
    "P196.Actual196NongrowthAdjacency.TenEightTenFourthAncestry",
    "P196.Actual196NongrowthAdjacency.NineNineZeroSeventeenRefinedAncestry",
    "P196.Actual196NongrowthAdjacency.GrowingThirteenLateWidthEleven",
}
EXPECTED_OUTER = {"kind": "artifact", "artifact_id": 17819163189, "format": "zip",
                  "bytes": 51301274,
                  "sha256": "e7b00c060e2656dd95d293cdc7c546ac6d1724b11b155ac201e1c31c99b26f16"}
EXPECTED_INNER = {"kind": "archive_member", "archive": "Export53Outer", "format": "tar.gz",
                  "member": "r93-original-union-export.tar.gz", "bytes": 51728391,
                  "sha256": "1fbc80f4ff76de3e2b26941e7bc8aca24c3371ec2f399c21053e71dcc073e1d9"}
EXPECTED_RECEIPT = {"member": "reuse-only-union/EXPORT.json", "bytes": 1917014,
                    "sha256": "dc475f4a29a10b6332d97c318cf85a371c67954182ee6417b9cfeaa89ba4d0f2"}
EXPECTED_CONTEXT_PINS = {
    "global39": (744900, "1d3449ef41ab4d28a7af7148d7fa16e246c822fd8cc3b42f8c68a7a55697a8fb"),
    "fourth12": (30364, "4404f11a42d43c8b9122dd3ec507ea26dd828f48bf6f0f50b0ba93d75bb87d81"),
    "refined50": (24643, "64f0a81bf22a2afb1c2dadb1bc493ed22335924f617687442a8564c622487f16"),
}
SHA256 = re.compile(r"[0-9a-f]{64}\Z")
GIT_SHA = re.compile(r"[0-9a-f]{40}\Z")
MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*\Z")
MAX_MEMBER = 256 * 1024**2
MAX_EXPANDED = 512 * 1024**2
MAX_RECEIPT = 8 * 1024**2

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def safe(name):
    need(isinstance(name, str) and name and "\0" not in name and "\\" not in name, "Invalid relative path")
    p = PurePosixPath(name)
    need(not p.is_absolute() and ".." not in p.parts and p.as_posix() == name and name != ".", "Noncanonical relative path")
    return name

def clean(path):
    p = Path(os.path.abspath(os.fspath(path)))
    for q in [*reversed(p.parents), p]:
        need(not q.is_symlink(), "Linked filesystem component")
    return p

def pin_check(raw, pin, maximum=MAX_MEMBER):
    need(isinstance(pin, dict) and type(pin.get("bytes")) is int and 0 <= pin["bytes"] <= maximum, "Invalid exact byte bound")
    need(isinstance(pin.get("sha256"), str) and SHA256.fullmatch(pin["sha256"]), "Invalid exact SHA256")
    need(len(raw) == pin["bytes"] and sha(raw) == pin["sha256"], "Pinned bytes differ")
    return raw

def read_local(path, pin, maximum=MAX_RECEIPT):
    p = clean(path)
    need(p.is_file() and stat.S_ISREG(p.lstat().st_mode), "Missing regular pinned file")
    return pin_check(p.read_bytes(), pin, maximum)

def write_exact(path, raw):
    p = clean(path)
    p.parent.mkdir(parents=True, exist_ok=True)
    if p.exists():
        need(p.is_file() and stat.S_ISREG(p.lstat().st_mode) and p.read_bytes() == raw, "Existing output differs")
    else:
        with p.open("xb") as f:
            f.write(raw)
    p.chmod(0o444)

def load_helper(packet):
    path = packet.parent / HELPER_RELATIVE
    read_local(path, HELPER_PIN)
    sys.dont_write_bytecode = True
    spec = importlib.util.spec_from_file_location("r93_original_metadata_helpers", path)
    need(spec is not None and spec.loader is not None, "Original helper is not loadable")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def module_stem(name):
    need(isinstance(name, str) and MODULE.fullmatch(name) and name.startswith(PROJECT_PREFIXES), "Unexpected project module")
    return name.replace(".", "/")

def projected(row):
    return {k: row[k] for k in ("source", "object", "trace", "accepted_key")}

def pointer(value, path):
    need(isinstance(path, str) and path.startswith("/"), "Invalid assertion pointer")
    for token in path[1:].split("/"):
        token = token.replace("~1", "/").replace("~0", "~")
        value = value[int(token)] if isinstance(value, list) else value[token]
    return value

def assertion_check(value, assertions):
    need(isinstance(assertions, list) and assertions, "Missing original result assertions")
    for a in assertions:
        need(set(a) == {"pointer", "equals"} and pointer(value, a["pointer"]) == a["equals"], "Original result assertion differs")

def report_scope(report, source_commit, endpoint_count):
    need(report["status"] == "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPED_AUDIT_PASS"
         and report["source_commit"] == source_commit
         and report["expected_endpoint_count"] == endpoint_count
         and report["old_dependency_builds"] == 0 and report["old_dependency_replays"] == 0
         and report["native_proof_invocations"] == 3 and report["errors"] == [],
         "Original R93 receipt scope differs")
    records = report["records"]
    need(len(records) == 3 and [r["stage"] for r in records] == ["compile", "replay", "audit"], "Original three-stage order differs")
    need(all(r["status"] == "PASS" and r["exit_code"] == 0 and r["timed_out"] is False
             and r["parent_reaped"] is True and r["process_group_gone"] is True for r in records),
         "Original R93 execution did not pass")
    root = records[0]
    need(all(r["module"] == root["module"] and r["source_sha256"] == root["source_sha256"]
             and r["object_sha256"] == root["object_sha256"] and r["object_bytes"] == root["object_bytes"]
             for r in records), "Original R93 product identities differ")
    need(records[0]["input_object_sha256"] is None
         and all(r["input_object_sha256"] == root["object_sha256"] for r in records[1:]),
         "Original R93 same-object replay/audit differs")
    return root

def check_report_rows(report, rows):
    root = report["records"][0]
    need(isinstance(rows, list) and len({r["module"] for r in rows}) == len(rows), "Duplicate original module row")
    need({r["module"] for r in rows} == set(report["imports"]) | {root["module"]}, "Original receipt closure differs")
    for row in rows:
        name = row["module"]
        module_stem(name)
        old = report["imports"].get(name)
        if old is None:
            need(name == root["module"] and row["source"]["sha256"] == root["source_sha256"]
                 and row["object"]["sha256"] == root["object_sha256"]
                 and row["object"]["bytes"] == root["object_bytes"]
                 and row.get("trace") is None and row.get("accepted_key") is None,
                 "Original raw root identity was changed or promoted")
        else:
            need(row["source"]["sha256"] == old["source_sha256"]
                 and row["object"]["sha256"] == old["object_sha256"]
                 and (row["trace"]["sha256"] if row.get("trace") else None) == old["trace_sha256"]
                 and row.get("accepted_key") == old["accepted_key"], "Original imported identity differs")

def graph_check(graph):
    need(len(graph) == 241, "The complete original dependency set must contain 241 modules")
    need({n for n in graph if n.startswith("P196Research13.")} == RESEARCH13, "Research13 project closure differs")
    done, active = set(), set()
    def visit(name):
        if name in {"Std", "Init"}:
            return
        module_stem(name)
        need(name in graph, "Unbound project import: " + name)
        if name in done:
            return
        need(name not in active, "Cyclic source import graph")
        active.add(name)
        for child in graph[name]:
            visit(child)
        active.remove(name)
        done.add(name)
    for root in sorted(ROOTS):
        visit(root)
    need(done == set(graph), "Original source closure contains missing or unrelated modules")

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--packet", required=True)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    packet, output = clean(args.packet), clean(args.output)
    need(packet != output and packet not in output.parents and output not in packet.parents,
         "Packet and carrier roots must be physically separate")
    output.mkdir(parents=True, exist_ok=True)
    original = load_helper(packet)
    raw_inputs = (packet / "inputs.json").read_bytes()
    inputs = original.parse_json(raw_inputs)
    plan_pin = inputs["selection_plan"]
    raw_plan = read_local(packet / safe(plan_pin["path"]), plan_pin)
    plan = original.parse_json(raw_plan)
    need(plan.get("schema") == PLAN_SCHEMA and plan.get("status") == "BOUND_ORIGINAL_ACCEPTED_IMPORTS",
         "Selection plan is not bound to original acceptance")
    need(plan.get("repository") == REPOSITORY and plan.get("expected_accepted_import_count") == 241
         and plan.get("expected_new_modules") == 2 and plan.get("expected_new_endpoints") == 2
         and plan.get("expected_new_native_processes") == 6
         and plan.get("old_dependency_builds") == 0 and plan.get("old_dependency_replays") == 0,
         "Finite two-caller scope changed")
    need(plan.get("project_namespaces") == ["P196", "P196Research13"]
         and set(plan.get("exact_research13_modules", [])) == RESEARCH13
         and plan.get("standard_imports") == ["Std", "Init"], "Project namespace scope changed")
    need(plan.get("limits") == {"member_bytes": MAX_MEMBER, "carrier_expanded_bytes": MAX_EXPANDED,
                                "receipt_bytes": MAX_RECEIPT}, "Finite byte bounds changed")
    export = plan["export53"]
    need(export["source_commit"] == "8201ca0e3349e2ccac07d15526dfc6edf87fdd6b"
         and export["run_id"] == 51712042739 and export["job_id"] == 159858250404
         and export["artifact_id"] == 17819163189 and export["outer"] == EXPECTED_OUTER
         and export["inner"] == EXPECTED_INNER and export["receipt"] == EXPECTED_RECEIPT,
         "Original export53 identity changed")
    need(set(export["contexts"]) == set(EXPECTED_CONTEXT_PINS), "Original context set changed")
    for context, (size, digest) in EXPECTED_CONTEXT_PINS.items():
        p = export["contexts"][context]
        need(p["bytes"] == size and p["sha256"] == digest
             and p["member"] == "reuse-only-union/contexts/" + context + ".json",
             "Original context pin changed")
    late = plan["late_width"]
    need(late["status"] == "ACCEPTED_ORIGINAL_THREE_STAGE_RECEIPT"
         and late["module"] == "P196.Actual196NongrowthAdjacency.GrowingThirteenLateWidthEleven"
         and set(late["added_modules"]) == ADDED, "LateWidth original acceptance is still unavailable")
    need(isinstance(late["source_commit"], str) and GIT_SHA.fullmatch(late["source_commit"])
         and isinstance(late["evidence_commit"], str) and GIT_SHA.fullmatch(late["evidence_commit"])
         and str(late["run_id"]).isdigit() and str(late["job_id"]).isdigit(),
         "Missing immutable LateWidth origin")
    late_archive = late["archive"]
    need(isinstance(late_archive, dict) and late_archive.get("kind") == "repository_file"
         and late_archive.get("format") == "tar.gz" and late_archive.get("commit") == late["evidence_commit"]
         and late_archive.get("path") ==
         "research/checkpoints/serotine93-ten-eight-ten-ancestry/evidence/run-" + str(late["run_id"]) + "-1/actual-evidence.tar.gz",
         "LateWidth carrier must be the immutable original Git archive")
    need(set(inputs["carriers"]) == {"Export53", "Late"}, "Exactly the Export53 and Late carriers are required")
    for name, provider in (("Export53", EXPECTED_INNER), ("Late", late_archive)):
        pin = inputs["carriers"][name]
        safe(pin["path"])
        need(pin["bytes"] == provider["bytes"] and pin["sha256"] == provider["sha256"], "Carrier input identity differs")
    helper_spec = plan["original207_packet"]["files"]["restore_imports.py"]
    need(helper_spec["bytes"] == HELPER_PIN["bytes"] and helper_spec["sha256"] == HELPER_PIN["sha256"],
         "Original metadata helper identity differs")
    cache = clean(output / ".direct196-selector-cache")
    need(not cache.exists(), "Selector cache must be fresh")
    providers = {"Export53Outer": EXPECTED_OUTER, "Export53": EXPECTED_INNER, "Late": late_archive}
    resolver = original.Resolver({"repository": REPOSITORY, "providers": providers}, cache)
    receipt = {"schema": "r93-direct196-export53-selection-intake-v1",
               "status": "VALIDATING_ORIGINAL_BYTES", "inputs_sha256": sha(raw_inputs),
               "selection_plan_sha256": sha(raw_plan), "old_dependency_builds": 0,
               "old_dependency_replays": 0, "new_source_compilations": 0,
               "new_checker_replays": 0, "lean_commands": 0, "checker_commands": 0,
               "imported_declaration_acceptance_added": 0,
               "common_context_equivalence_asserted": False,
               "selected_context_scope": "One explicitly selected environment for the two new callers only",
               "original_variants_preserved_in_pinned_carrier": True,
               "restored": [], "original_records_checked": [], "source_graph": {}, "selected_modules": {}}
    try:
        def archive_inventory(identifier):
            (fmt, handle), _ = resolver.archive(identifier)
            entries = handle.infolist() if fmt == "zip" else handle.getmembers()
            total, seen, files = 0, set(), {}
            for entry in entries:
                name = entry.filename if fmt == "zip" else entry.name
                is_dir = entry.is_dir() if fmt == "zip" else entry.isdir()
                canonical = safe(name.rstrip("/") if is_dir else name)
                need(canonical not in seen, "Duplicate or aliased archive member")
                seen.add(canonical)
                if is_dir:
                    continue
                regular = (stat.S_IFMT(entry.external_attr >> 16) in (0, stat.S_IFREG)) if fmt == "zip" else entry.isreg() and not entry.issym() and not entry.islnk()
                need(regular, "Linked or special archive member")
                size = entry.file_size if fmt == "zip" else entry.size
                need(0 <= size <= MAX_MEMBER, "Archive member exceeds the fixed bound")
                total += size
                need(total <= MAX_EXPANDED, "Expanded archive exceeds the fixed bound")
                files[canonical] = size
            return files

        def member(identifier, pin):
            need(type(pin.get("bytes")) is int and 0 <= pin["bytes"] <= MAX_MEMBER, "Missing exact original member size")
            spec = {"kind": "archive_member", "archive": identifier, "member": safe(pin["member"]),
                    "bytes": pin["bytes"], "sha256": pin["sha256"]}
            return resolver.materialize(spec)

        def json_member(identifier, pin):
            need(pin["bytes"] <= MAX_RECEIPT, "Original JSON receipt bound")
            return original.parse_json(member(identifier, pin).read_bytes())

        original_export = resolver.materialize(EXPECTED_INNER)
        archive_inventory("Export53Outer")
        export_files = archive_inventory("Export53")
        exported = json_member("Export53", EXPECTED_RECEIPT)
        need(exported["schema"] == "r93-reuse-only-original-union-export-result-v1"
             and exported["status"] == "ORIGINAL_PRODUCTS_EXPORTED_CONTEXTS_NOT_COMPOSED"
             and exported["plan_sha256"] == "375f09fa8a6139e8aa7ab6ed061f09c7aa2971ba2bf11bf2c8fb7cce181d7cc6"
             and exported["distinct_module_names"] == 238 and exported["distinct_object_payloads"] == 240
             and exported["common_context_acceptance"] == "NOT_ASSERTED"
             and exported["source_review_or_proof_credit_added"] is False
             and exported["original207_restoration_status"] == "passed"
             and exported["missing_project_dependencies"] == [], "Original export receipt differs")
        for field in ("old_dependency_builds", "old_dependency_replays", "new_source_compilations",
                      "new_checker_replays", "lean_commands", "checker_commands"):
            need(exported[field] == 0, "Export receipt contains proof execution")
        need(exported["source_graph"] == export["source_graph"]
             and exported["object_variants"] == export["expected_object_variants"]
             and exported["contexts"] == {"global39": 210, "fourth12": 26, "refined50": 23},
             "Original export graph or context identity differs")
        payloads = exported["payloads"]
        need(isinstance(payloads, dict) and payloads, "Missing sealed payload inventory")
        expected_files = {EXPECTED_RECEIPT["member"]: EXPECTED_RECEIPT["bytes"]}
        for context, pin in export["contexts"].items():
            expected_files[pin["member"]] = pin["bytes"]
        for digest, p in payloads.items():
            need(SHA256.fullmatch(digest) and p["sha256"] == digest
                 and p["path"] == "payloads/" + digest and isinstance(p["origins"], list) and p["origins"],
                 "Malformed sealed content-addressed payload")
            expected_files["reuse-only-union/" + p["path"]] = p["bytes"]
        need(expected_files == export_files, "Original export inventory contains missing or unexpected files")
        need(sum(p["bytes"] for p in payloads.values()) == exported["payload_regular_bytes"],
             "Original payload byte total differs")

        def payload(pin_or_sha):
            digest = pin_or_sha if isinstance(pin_or_sha, str) else pin_or_sha["sha256"]
            need(digest in payloads, "Original payload is absent from the sealed export")
            pin = payloads[digest]
            if isinstance(pin_or_sha, dict):
                need(pin["sha256"] == pin_or_sha["sha256"]
                     and (pin_or_sha.get("bytes") is None or pin["bytes"] == pin_or_sha["bytes"]),
                     "Original payload pin differs")
            return member("Export53", {"member": "reuse-only-union/" + pin["path"],
                                      "bytes": pin["bytes"], "sha256": pin["sha256"]})

        def payload_json(pin_or_sha):
            digest = pin_or_sha if isinstance(pin_or_sha, str) else pin_or_sha["sha256"]
            need(payloads[digest]["bytes"] <= MAX_RECEIPT, "Original JSON payload bound")
            return original.parse_json(payload(pin_or_sha).read_bytes())

        for digest in sorted(payloads):
            payload(digest)
        contexts = {}
        for context, pin in export["contexts"].items():
            raw = member("Export53", pin).read_bytes()
            value = original.parse_json(raw)
            need(value["schema"] == "r93-original-context-object-map-v1" and value["context"] == context
                 and value["import_environment_created"] is False, "Original context receipt differs")
            mapping = value["modules"]
            need({n: projected(r) for n, r in mapping.items()} == pin["modules"], "Original context rows differ")
            contexts[context] = mapping
            write_exact(output / "original-provenance" / "contexts" / (context + ".json"), raw)
        write_exact(output / "original-provenance" / "EXPORT.json", member("Export53", EXPECTED_RECEIPT).read_bytes())

        selected, objects = {}, {}
        for context in ("global39", "fourth12", "refined50"):
            for name, row in contexts[context].items():
                module_stem(name)
                for role in ("source", "object"):
                    payload(row[role])
                if row["trace"] is not None:
                    payload(row["trace"])
                objects.setdefault(name, set()).add(row["object"]["sha256"])
                if name not in selected:
                    selected[name] = {"context": context, **row}
        need(len(selected) == 238 and len(set().union(*objects.values())) == 240, "Original union cardinality differs")
        need({n: {"context": r["context"], **projected(r)} for n, r in selected.items()} == plan["selected_export_modules"],
             "Explicit Global-first original variant selection differs")
        variants = [{"module": n, "objects": sorted(v)} for n, v in sorted(objects.items()) if len(v) > 1]
        need(variants == export["expected_object_variants"], "Unexpected original object variant")
        receipt["object_variants"] = variants
        receipt["export53_receipt"] = EXPECTED_RECEIPT

        packet_files = plan["original207_packet"]["files"]
        for name, pin in packet_files.items():
            payload(pin)
        manifest = payload_json(packet_files["accepted_imports.json"])
        pins = payload_json(packet_files["gate_pins.json"])
        need(manifest["schema"] == original.GLOBAL_SCHEMA and manifest["enabled"] is True
             and manifest["pending_roots"] == [] and manifest["context_conflicts"] == []
             and manifest.get("pending_producers", []) == []
             and pins["files"]["accepted_imports.json"] == packet_files["accepted_imports.json"]["sha256"],
             "Original Global207 packet is not the accepted sealed packet")
        original_rows = original.validate_graph(manifest)
        need(len(original_rows) == plan["original207_packet"]["accepted_import_count"] == 207,
             "Original accepted import count differs")
        records = {}
        for spec in manifest["records"]:
            need(spec["id"] == spec["sha256"] and spec["id"] not in records, "Original record identifier differs")
            records[spec["id"]] = payload_json(spec)
            receipt["original_records_checked"].append(spec["id"])
        for location, spec in original.walk_providers(manifest):
            if location.startswith("/providers/"):
                continue
            payload(spec)
        for name, row in original_rows.items():
            actual = contexts["global39"][name]
            acceptance = row["original_acceptance"]
            need(actual["source"]["sha256"] == row["source"]["sha256"]
                 and actual["source"]["bytes"] == row["source"]["bytes"]
                 and actual["object"]["sha256"] == row["object"]["sha256"]
                 and actual["object"]["bytes"] == row["object"]["bytes"]
                 and actual["accepted_key"] == acceptance.get("replay_key")
                 and actual["original_provenance"] == {"original_acceptance": acceptance,
                                                      "source_provider": row["source"],
                                                      "object_provider": row["object"]},
                 "Original Global207 source/object/provenance identity differs")
            if "record_sha256" in acceptance:
                record_id, entry = acceptance["record_sha256"], acceptance.get("record_module_entry")
                need(record_id in records and isinstance(entry, dict)
                     and original.contains_subtree(records[record_id], entry)
                     and entry.get("module", name) == name, "Original acceptance entry is absent")
                leaves = set(original.leaves(entry))
                need(row["source"]["sha256"] in leaves and row["object"]["sha256"] in leaves,
                     "Original record does not bind its source/object pair")
            need(original.lean_imports(payload(actual["source"]).read_bytes()) == row["imports"],
                 "Original Global207 source import header differs")

        global_spec = plan["original_global_three"]
        exported_manifest_hashes = {
            digest for digest, pin in payloads.items()
            if any(origin.get("kind") == "original-global-export-manifest" for origin in pin["origins"])
        }
        need(len(exported_manifest_hashes) == 1, "Original Global export manifest is ambiguous")
        global_manifest = payload_json(next(iter(exported_manifest_hashes)))
        need(global_manifest["schema"] == "p196-r71-global-original-evidence-export-v1"
             and global_manifest["old_import_roots_exported"] is False
             and global_manifest["provider_cache_exported"] is False, "Original Global export scope differs")
        global_members = global_manifest["members"]
        result_pin = global_members[global_spec["result"]["member"]]
        need(result_pin["sha256"] == global_spec["result"]["sha256"], "Original Global result pin differs")
        global_result = payload_json(result_pin)
        need(global_result["status"] == "passed" and global_result["source_commit"] == global_spec["source_commit"]
             and global_result["accepted_import_count"] == global_spec["expected_import_count"] == 207
             and global_result["native_processes_started"] == global_spec["expected_native_processes_in_original"] == 9
             and len(global_result["targets"]) == 3 and len(global_result["stages"]) == 9,
             "Original Global three-target receipt differs")
        need(all(s["status"] == "passed" and s["returncode"] == 0 for s in global_result["stages"]),
             "Original Global stage did not pass")
        need(set(global_manifest["allowed_new_objects"]) == {t["object_member"] for t in global_spec["targets"]},
             "Original Global three-object scope differs")
        for target in global_spec["targets"]:
            actual = next((r for r in global_result["targets"] if r["module"] == target["module"]), None)
            need(actual is not None and actual["status"] == "passed"
                 and actual["source_sha256"] == target["source_sha256"]
                 and actual["object_sha256"] == target["object_sha256"]
                 and actual["audit_sha256"] == target["audit_sha256"]
                 and actual["endpoint_axioms"] == target["original_endpoint_axioms"],
                 "Original Global target declaration identity differs")
            row = contexts["global39"][target["module"]]
            for role in ("source", "object", "audit"):
                pin = global_members[target[role + "_member"]]
                need(pin["sha256"] == target[role + "_sha256"], "Original Global target member differs")
                payload(pin)
                if role != "audit":
                    need(row[role]["sha256"] == pin["sha256"] and row[role]["bytes"] == pin["bytes"],
                         "Original Global context product differs")
            need(row["trace"] is None and row["accepted_key"] is None
                 and row["original_provenance"] == {"run_id": global_spec["original_run_id"],
                     "original_target": actual, "result_sha256": global_spec["result"]["sha256"]},
                 "Original Global raw acceptance provenance was altered")
        for stage in global_result["stages"]:
            pin = global_members["r71-global39/evidence/" + stage["log"]]
            need(pin["sha256"] == stage["log_sha256"], "Original Global stage log pin differs")
            payload(pin)
        receipt["original_global_result_sha256"] = result_pin["sha256"]

        need({r["id"] for r in plan["original_r93_contexts"]} == {"fourth12", "refined50"},
             "Original R93 context scope differs")
        for context in plan["original_r93_contexts"]:
            report = payload_json(context["result"])
            report_scope(report, context["source_commit"], context["expected_endpoint_count"])
            check_report_rows(report, context["module_rows"])
            need({r["module"] for r in context["module_rows"]} == set(contexts[context["id"]]),
                 "Original R93 context member set differs")
            for row in context["module_rows"]:
                actual = contexts[context["id"]][row["module"]]
                for role in ("source", "object", "trace"):
                    pin = row.get(role)
                    if pin is None:
                        need(actual[role] is None, "Original null trace was changed")
                    else:
                        payload(pin)
                        need(actual[role]["bytes"] == pin["bytes"] and actual[role]["sha256"] == pin["sha256"],
                             "Original R93 product pin differs")
                need(actual["accepted_key"] == row.get("accepted_key")
                     and actual["original_provenance"] == {
                         "run_id": context["run_id"], "original_result_sha256": context["result"]["sha256"],
                         "source_member": row["source"]["member"], "object_member": row["object"]["member"]},
                     "Original R93 provenance differs")
            for pin in context["evidence_files"]:
                payload(pin)
            receipt["original_records_checked"].append(context["result"]["sha256"])

        late_path = resolver.materialize(late_archive)
        archive_inventory("Late")
        late_report_raw = member("Late", late["result"]).read_bytes()
        need(len(late_report_raw) <= MAX_RECEIPT, "LateWidth result byte bound")
        late_report = original.parse_json(late_report_raw)
        late_root = report_scope(late_report, late["source_commit"], 1)
        assertion_check(late_report, late["original_result_assertions"])
        need(late_root["module"] == late["module"]
             and late_root["source_sha256"] == late["source"]["sha256"]
             and late_root["audit_source_sha256"] == late["audit"]["sha256"]
             and late_root["object_sha256"] == late["object"]["sha256"]
             and late_root["object_bytes"] == late["object"]["bytes"]
             and late.get("trace") is None and late.get("accepted_key") is None,
             "LateWidth original raw object identity differs")
        late_bound_rows = late["module_rows"]
        need(isinstance(late_bound_rows, list) and len(late_bound_rows) == 3
             and {r["module"] for r in late_bound_rows} == ADDED,
             "LateWidth must bind exactly the three additional original modules")
        need(len(late_report["imports"]) == 15
             and set(late_report["imports"]) <= set(selected) | ADDED
             and ADDED - set(late_report["imports"]) == {late_root["module"]},
             "Original LateWidth receipt closure differs")
        for name, old in late_report["imports"].items():
            if name in ADDED:
                continue
            matches = [mapping[name] for mapping in contexts.values() if name in mapping]
            need(any(row["source"]["sha256"] == old["source_sha256"]
                     and row["object"]["sha256"] == old["object_sha256"]
                     and (row["trace"]["sha256"] if row.get("trace") else None) == old["trace_sha256"]
                     and row.get("accepted_key") == old["accepted_key"] for row in matches),
                 "LateWidth shared source/object/trace/key has no preserved original context")
        for bound_row in late_bound_rows:
            name = bound_row["module"]
            row = {"module": name, "trace": None, "accepted_key": None}
            need(bound_row.get("trace") is None and bound_row.get("accepted_key") is None,
                 "A raw additional import was assigned an invented trace/key")
            for role, suffix in (("source", ".lean"), ("object", ".olean")):
                pin = bound_row[role]
                need(pin.get("path") == "imports/direct196-original/" + module_stem(name) + suffix
                     and "carrier" not in pin and "member" not in pin,
                     "LateWidth additional row needs its exact canonical raw destination")
                row[role] = {"member": "r93-evidence/gate/work/" + module_stem(name) + suffix,
                             "bytes": pin["bytes"], "sha256": pin["sha256"]}
                member("Late", row[role])
            if name == late_root["module"]:
                need(row["source"]["sha256"] == late_root["source_sha256"]
                     and row["source"]["bytes"] == late["source"]["bytes"]
                     and row["object"]["sha256"] == late_root["object_sha256"]
                     and row["object"]["bytes"] == late_root["object_bytes"],
                     "LateWidth root raw product differs")
            else:
                old = late_report["imports"][name]
                need(row["source"]["sha256"] == old["source_sha256"]
                     and row["object"]["sha256"] == old["object_sha256"]
                     and old["trace_sha256"] is None and old["accepted_key"] is None,
                     "Additional original raw import differs from the LateWidth receipt")
            need(isinstance(bound_row.get("evidence"), list) and bound_row["evidence"],
                 "Additional original import lacks its receipt assertions")
            for evidence in bound_row["evidence"]:
                file_pin = evidence["file"]
                need(file_pin.get("carrier") == "Late" and "path" not in file_pin,
                     "Additional original receipts must come from the sealed LateWidth archive")
                assertion_check(json_member("Late", file_pin), evidence["assertions"])
            selected[name] = {"context": "late_width", **row, "original_provenance": {
                "run_id": str(late["run_id"]), "source_commit": late["source_commit"],
                "original_result_sha256": late["result"]["sha256"],
                "record_kind": "root" if name == late_root["module"] else "original-import",
                "original_import": late_report["imports"].get(name),
                "original_evidence": bound_row["evidence"],
            }}
        for stage in late_report["records"]:
            log_pin = {"member": "r93-evidence/gate/" + stage["log"],
                       "bytes": stage["log_bytes"], "sha256": stage["log_sha256"]}
            member("Late", log_pin)
        write_exact(output / "original-provenance" / "late-width-result.json", late_report_raw)
        receipt["original_records_checked"].append(late["result"]["sha256"])

        def selected_path(row, role):
            return member("Late", row[role]) if row["context"] == "late_width" else payload(row[role])

        graph = {}
        for name, row in sorted(selected.items()):
            imports = original.lean_imports(selected_path(row, "source").read_bytes())
            if name in export["source_graph"]:
                need(imports == export["source_graph"][name], "Sealed export source header differs")
            graph[name] = imports
        graph_check(graph)
        need(len(selected) == plan["expected_accepted_import_count"] == 241, "Accepted import union differs")

        bound_rows = {}
        for manifest_pin in inputs["import_manifests"]:
            manifest_raw = read_local(packet / safe(manifest_pin["path"]), manifest_pin)
            bound = original.parse_json(manifest_raw)
            need(bound["schema"] == "r93-accepted-imports-v1", "Unexpected final import manifest schema")
            for row in bound["modules"]:
                need(row["module"] not in bound_rows, "Duplicate final import row")
                bound_rows[row["module"]] = row
        need(set(bound_rows) == set(selected), "Final import manifests differ from the complete selected closure")
        for name, selected_row in selected.items():
            row = bound_rows[name]
            for role, suffix in (("source", ".lean"), ("object", ".olean"), ("trace", ".trace")):
                selected_pin = selected_row.get(role)
                pin = row.get(role)
                if selected_pin is None:
                    need(pin is None, "Final manifest invents an unavailable trace")
                else:
                    need(isinstance(pin, dict) and pin.get("path") ==
                         "imports/direct196-original/" + module_stem(name) + suffix
                         and "carrier" not in pin and "member" not in pin
                         and pin["bytes"] == selected_pin["bytes"] and pin["sha256"] == selected_pin["sha256"],
                         "Final manifest raw path or product identity differs")
            need(row.get("accepted_key") == selected_row.get("accepted_key"), "Final manifest changes an original key")

        destination = clean(packet / "imports" / "direct196-original")
        need(not destination.exists(), "Raw original import directory must be fresh")
        destination.mkdir(parents=True)
        expected_raw_files = {}
        for name, row in sorted(selected.items()):
            for role, suffix in (("source", ".lean"), ("object", ".olean"), ("trace", ".trace")):
                if row.get(role) is None:
                    continue
                relative = module_stem(name) + suffix
                pin = row[role]
                original.copy_exact(selected_path(row, role), destination / relative, pin["sha256"], pin["bytes"])
                expected_raw_files[relative] = {"bytes": pin["bytes"], "sha256": pin["sha256"]}
            receipt["selected_modules"][name] = {
                "context": row["context"], **projected(row),
                "original_provenance": row["original_provenance"],
            }
        observed = {}
        for directory, dirs, files in os.walk(destination, followlinks=False):
            for d in dirs:
                need(not (Path(directory) / d).is_symlink(), "Linked selected import directory")
            for filename in files:
                path = clean(Path(directory) / filename)
                need(stat.S_ISREG(path.lstat().st_mode) and path.stat().st_mode & 0o222 == 0,
                     "Nonregular or writable selected import")
                relative = path.relative_to(destination).as_posix()
                observed[relative] = {"bytes": path.stat().st_size, "sha256": original.digest(path)}
        need(observed == expected_raw_files, "Selected raw import inventory differs")
        for name, path in (("Export53", original_export), ("Late", late_path)):
            pin = inputs["carriers"][name]
            original.copy_exact(path, output / safe(pin["path"]), pin["sha256"], pin["bytes"])
            receipt["restored"].append({"carrier": name, **pin,
                                        "original_provider": EXPECTED_INNER if name == "Export53" else late_archive})
        write_exact(output / "selection-plan.json", raw_plan)
        receipt.update({"status": "ORIGINAL_BYTE_SELECTION_COMPLETE_NO_PROOF_EXECUTION",
                        "source_graph": graph, "selected_import_count": 241,
                        "original_export_module_names": 238, "original_export_object_variants": 240,
                        "sealed_payloads_hash_verified": len(payloads),
                        "original_global_trace_identities_preserved_in_provenance":
                            sum(r["original_acceptance"].get("trace_sha256") is not None for r in original_rows.values()),
                        "new_downloads": resolver.downloads, "selected_raw_inventory": observed})
        selected_payload_references = {}
        for name, row in sorted(selected.items()):
            if name not in export["source_graph"]:
                continue
            for role, suffix in (("source", ".lean"), ("object", ".olean"), ("trace", ".trace")):
                if row.get(role) is not None:
                    pin = row[role]
                    selected_payload_references.setdefault(pin["sha256"], []).append({
                        "module": name, "kind": role, "bytes": pin["bytes"],
                        "original_context": row["context"],
                        "raw_packet_path": "imports/direct196-original/" + module_stem(name) + suffix,
                    })
        separately_preserved = {}
        for digest, pin in sorted(payloads.items()):
            if digest in selected_payload_references:
                continue
            target = output / "original-provenance" / "payloads" / digest
            original.copy_exact(payload(digest), target, digest, pin["bytes"])
            separately_preserved[digest] = {"path": "payloads/" + digest,
                                           "bytes": pin["bytes"], "sha256": digest}
        preservation = {
            "schema": "r93-original-export-payload-preservation-v1",
            "original_export_receipt": EXPECTED_RECEIPT,
            "original_module_names": 238, "original_object_payloads": 240,
            "selected_payload_references": selected_payload_references,
            "separately_preserved_payloads": separately_preserved,
            "selected_copy_rule": "Retain the exact selected source/object/trace bytes in the gate or the post-stage deduplication receipt; no alternative import is overlaid.",
            "old_proof_execution": 0, "common_context_equivalence_asserted": False,
        }
        need(set(selected_payload_references) | set(separately_preserved) == set(payloads)
             and not set(selected_payload_references) & set(separately_preserved),
             "Permanent original payload preservation is incomplete")
        preservation_raw = (json.dumps(preservation, indent=2, sort_keys=True) + "\n").encode()
        write_exact(output / "original-provenance" / "payload-preservation.json", preservation_raw)
        receipt["original_provenance_preservation"] = {
            "directory": "original-provenance",
            "map_bytes": len(preservation_raw), "map_sha256": sha(preservation_raw),
            "selected_payload_count": len(selected_payload_references),
            "separate_payload_count": len(separately_preserved),
            "separate_payload_bytes": sum(p["bytes"] for p in separately_preserved.values()),
            "all_original_240_objects_retained": True,
        }
        resolver.close()
        resolver = None
        shutil.rmtree(cache)
        raw_receipt = (json.dumps(receipt, indent=2, sort_keys=True) + "\n").encode()
        write_exact(output / "restoration.json", raw_receipt)
        print(json.dumps({"status": receipt["status"], "selected_import_count": 241,
                          "old_dependency_builds": 0, "old_dependency_replays": 0,
                          "lean_commands": 0, "checker_commands": 0,
                          "restoration_sha256": sha(raw_receipt)}, sort_keys=True))
        return 0
    except Exception as error:
        receipt.update({"status": "FAILED_ORIGINAL_BYTE_SELECTION_NO_PROOF_EXECUTION",
                        "error_type": type(error).__name__, "error": str(error)})
        failure = output / "selection-failed.json"
        if not failure.exists():
            write_exact(failure, (json.dumps(receipt, indent=2, sort_keys=True) + "\n").encode())
        raise
    finally:
        if resolver is not None:
            resolver.close()

if __name__ == "__main__":
    raise SystemExit(main())

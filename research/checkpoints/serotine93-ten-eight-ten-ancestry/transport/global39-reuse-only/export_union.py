#!/usr/bin/env python3
"""Reuse-only export of original P196 proof products; never run Lean or a checker."""
import argparse
import hashlib
import importlib.util
import json
import pathlib
import shutil
import stat
import tarfile

EXPECTED_PLAN = "375f09fa8a6139e8aa7ab6ed061f09c7aa2971ba2bf11bf2c8fb7cce181d7cc6"
EXPECTED_MODULES = 238
EXPECTED_OBJECTS = 240
MAX_SINGLE = 64 * 1024 * 1024

def need(value, message):
    if not value:
        raise ValueError(message)

def unique(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "Duplicate JSON key")
        result[key] = value
    return result

def parse(raw):
    return json.loads(raw, object_pairs_hook=unique)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def regular(path):
    need(path.is_file() and not path.is_symlink(), "Regular file required")
    return path

def read_pin(path, pin):
    raw = regular(path).read_bytes()
    need(sha(raw) == pin["sha256"], "Original SHA256 mismatch")
    if pin.get("bytes") is not None:
        need(len(raw) == pin["bytes"], "Original byte-length mismatch")
    return raw

def write_new(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(raw)

def json_bytes(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode()

def original_member_spec(archive, pin):
    return {"kind": "archive_member", "archive": archive, **pin}

def authenticated_manifest(resolver, archive, member, maximum):
    """Read one manifest authenticated by the exact enclosing archive identity."""
    (fmt, handle), index = resolver.archive(archive)
    need(fmt == "zip", "Original Global export must be a ZIP")
    found = index.get(member, [])
    need(len(found) == 1, "Missing or duplicate original export manifest")
    entry = found[0]
    need(entry.filename == member and not entry.is_dir(), "Manifest path alias")
    need(stat.S_IFMT(entry.external_attr >> 16) in (0, stat.S_IFREG), "Manifest link")
    need(0 <= entry.file_size <= maximum, "Manifest size bound")
    with handle.open(entry) as stream:
        raw = stream.read(maximum + 1)
    need(len(raw) == entry.file_size, "Manifest length mismatch")
    # The parent ZIP has already passed its frozen hash. Reuse the original
    # member validator before preserving the derived exact byte/hash pin.
    spec = {"kind": "archive_member", "archive": archive, "member": member,
            "bytes": len(raw), "sha256": sha(raw)}
    path = resolver.materialize(spec)
    need(read_pin(path, spec) == raw, "Manifest changed during validation")
    return raw, spec

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--plan", required=True)
    parser.add_argument("--original-packet", required=True)
    parser.add_argument("--work", required=True)
    parser.add_argument("--output", required=True)
    parser.add_argument("--archive", required=True)
    parser.add_argument("--run-export-only", action="store_true", required=True)
    args = parser.parse_args()
    plan_path = pathlib.Path(args.plan).resolve(strict=True)
    raw_plan = regular(plan_path).read_bytes()
    need(sha(raw_plan) == EXPECTED_PLAN, "Frozen export plan changed")
    plan = parse(raw_plan)
    need(plan["schema"] == "r93-global39-original-union-export-v1", "Wrong plan schema")
    need(plan["expected_module_names"] == EXPECTED_MODULES and
         plan["expected_distinct_object_payloads"] == EXPECTED_OBJECTS, "Wrong finite scope")
    need(plan["old_native_processes_allowed"] == 0 and
         plan["new_native_processes_allowed"] == 0 and plan["contexts_not_composed"], "Wrong export-only scope")
    packet = pathlib.Path(args.original_packet).resolve(strict=True)
    for name, pin in plan["original_global_packet"]["files"].items():
        read_pin(packet / name, pin)
    spec = importlib.util.spec_from_file_location("pinned_r71_original_restorer", packet / "restore_imports.py")
    need(spec is not None and spec.loader is not None, "Original restorer unavailable")
    original = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(original)
    # The imported file is the original, hash-pinned restoration-only module.
    # run_gate.py, runtime hydration, Lean and lean4checker are never imported.
    manifest = parse((packet / "accepted_imports.json").read_bytes())
    need(len(manifest["imports"]) == 207, "Original207 scope changed")
    work = pathlib.Path(args.work).absolute()
    output = pathlib.Path(args.output).absolute()
    archive_path = pathlib.Path(args.archive).absolute()
    need(not work.exists() and not output.exists() and not archive_path.exists(), "Fresh destinations required")
    need(work != output and work not in output.parents and output not in work.parents, "Separate work/export roots required")
    need(archive_path != output and output not in archive_path.parents, "Archive must be outside exported tree")
    work.mkdir(parents=True)
    output.mkdir(parents=True)
    cache = work / "cache"
    imports = work / "original207-objects"
    evidence = work / "original207-evidence"
    payloads = {}
    sources = {}
    contexts = {"global39": {}, "fourth12": {}, "refined50": {}}
    rows = {}
    total = 0
    receipt = {"schema": "r93-reuse-only-original-union-export-result-v1",
               "status": "COPYING_ORIGINAL_PRODUCTS", "plan_sha256": EXPECTED_PLAN,
               "old_dependency_builds": 0, "old_dependency_replays": 0,
               "new_source_compilations": 0, "new_checker_replays": 0,
               "lean_commands": 0, "checker_commands": 0,
               "common_context_acceptance": "NOT_ASSERTED",
               "canonical_main_integration": "NOT_PERFORMED", "p196": "UNRESOLVED",
               "source_review_or_proof_credit_added": False}
    resolver = None

    def put(raw, origin):
        nonlocal total
        digest = sha(raw)
        if digest not in payloads:
            need(len(raw) <= MAX_SINGLE, "Single preserved payload bound")
            total += len(raw)
            need(total <= plan["limits"]["total_exported_regular_bytes"], "Finite export size bound")
            relative = "payloads/" + digest
            write_new(output / relative, raw)
            payloads[digest] = {"path": relative, "bytes": len(raw), "sha256": digest, "origins": []}
        payloads[digest]["origins"].append(origin)
        return {"path": payloads[digest]["path"], "bytes": len(raw), "sha256": digest}

    def copy_spec(archive, pin, origin):
        spec = original_member_spec(archive, pin)
        path = resolver.materialize(spec)
        return put(read_pin(path, pin), {"provider": spec, **origin})

    def add_module(context, module, source_raw, object_raw, provenance, trace=None, accepted_key=None):
        source_pin = put(source_raw, {"context": context, "module": module, "kind": "source", **provenance})
        object_pin = put(object_raw, {"context": context, "module": module, "kind": "object", **provenance})
        imports_here = original.lean_imports(source_raw)
        if module in sources:
            need(sources[module]["sha256"] == source_pin["sha256"] and sources[module]["imports"] == imports_here,
                 "Same module has differing source bytes or imports")
        else:
            sources[module] = {**source_pin, "imports": imports_here}
        contexts[context][module] = {"source": source_pin, "object": object_pin,
                                     "trace": trace, "accepted_key": accepted_key,
                                     "original_provenance": provenance}
        rows.setdefault(module, set()).add(object_pin["sha256"])

    try:
        snapshot = original.restore_accepted_imports(packet, cache, imports, evidence)
        intake_raw = regular(evidence / "intake.json").read_bytes()
        intake = parse(intake_raw)
        need(intake["status"] == "passed" and intake["native_commands_run"] == 0 and
             len(snapshot) == 207 and len(intake["modules"]) == 207, "Original restoration failed")
        put(raw_plan, {"kind": "frozen-export-plan"})
        for name, pin in plan["original_global_packet"]["files"].items():
            put(read_pin(packet / name, pin), {"kind": "unchanged-original-packet-file", "file": name,
                                             "commit": plan["original_global_packet"]["commit"]})
        put(intake_raw, {"kind": "restoration-only-intake", "proof_execution": 0})
        for row in intake["modules"]:
            module = row["module"]
            sr = read_pin(pathlib.Path(row["source_path"]), {"bytes": row["source_bytes"], "sha256": row["source_sha256"]})
            ob = read_pin(pathlib.Path(row["object_path"]), {"bytes": row["object_bytes"], "sha256": row["object_sha256"]})
            add_module("global39", module, sr, ob,
                       {"original_acceptance": row["original_acceptance"],
                        "source_provider": row["source_provider"], "object_provider": row["object_provider"]},
                       accepted_key=row["original_acceptance"].get("replay_key"))
        for row in intake["records"] + intake["receipts"]:
            raw = read_pin(pathlib.Path(row["path"]), row)
            put(raw, {"kind": "unchanged-original-acceptance-evidence", "original_intake_entry": row})

        providers = dict(manifest["providers"])
        need(not set(providers) & set(plan["additional_providers"]), "Provider name collision")
        providers.update(plan["additional_providers"])
        resolver = original.Resolver({"providers": providers}, cache)
        global_spec = plan["global39"]
        export_raw, export_pin = authenticated_manifest(resolver, global_spec["archive"],
                              global_spec["export_manifest_member"], global_spec["export_manifest_max_bytes"])
        exported = parse(export_raw)
        need(exported["schema"] == "p196-r71-global-original-evidence-export-v1", "Original export schema changed")
        need(exported["old_import_roots_exported"] is False and exported["provider_cache_exported"] is False,
             "Original export boundary changed")
        put(export_raw, {"kind": "original-global-export-manifest", "authenticated_parent":
                         plan["additional_providers"]["global39_inner"], "exact_observed_pin": export_pin})
        members = exported["members"]
        result_pin = members[global_spec["result"]["member"]]
        need(result_pin["sha256"] == global_spec["result"]["sha256"], "Original Global result changed")
        global_result_raw = read_pin(resolver.materialize(original_member_spec(global_spec["archive"],
                                 {"member": global_spec["result"]["member"], **result_pin})), result_pin)
        result = parse(global_result_raw)
        need(result["status"] == "passed" and result["source_commit"] == global_spec["source_commit"] and
             result["accepted_import_count"] == 207 and result["native_processes_started"] == 9 and
             len(result["targets"]) == 3 and len(result["stages"]) == 9, "Original Global acceptance scope changed")
        need(all(s["status"] == "passed" and s["returncode"] == 0 for s in result["stages"]),
             "Original Global stage did not pass")
        put(global_result_raw, {"kind": "original-global-result", "run_id": global_spec["original_run_id"]})
        expected_objects = {t["object_member"] for t in global_spec["targets"]}
        need(set(exported["allowed_new_objects"]) == expected_objects, "Three-object original export changed")
        for target in global_spec["targets"]:
            actual = next((r for r in result["targets"] if r["module"] == target["module"]), None)
            need(actual is not None and actual["status"] == "passed" and
                 actual["source_sha256"] == target["source_sha256"] and
                 actual["object_sha256"] == target["object_sha256"] and
                 actual["audit_sha256"] == target["audit_sha256"] and
                 actual["endpoint_axioms"] == target["original_endpoint_axioms"], "Original Global target identity changed")
            loaded = {}
            for kind in ("source", "object", "audit"):
                member = target[kind + "_member"]
                pin = members[member]
                need(pin["sha256"] == target[kind + "_sha256"] and
                     0 <= pin["bytes"] <= plan["limits"]["global_single_payload_bytes"], "Global target member pin changed")
                loaded[kind] = read_pin(resolver.materialize(original_member_spec(global_spec["archive"],
                                         {"member": member, **pin})), pin)
            add_module("global39", target["module"], loaded["source"], loaded["object"],
                       {"run_id": global_spec["original_run_id"], "original_target": actual,
                        "result_sha256": global_spec["result"]["sha256"]})
            put(loaded["audit"], {"kind": "original-global-expanded-audit", "module": target["module"]})
        for stage in result["stages"]:
            member = "r71-global39/evidence/" + stage["log"]
            pin = members[member]
            need(pin["sha256"] == stage["log_sha256"], "Original Global stage log changed")
            copy_spec(global_spec["archive"], {"member": member, **pin},
                      {"kind": "original-global-stage-log", "module": stage["module"], "stage": stage["stage"]})

        for context in plan["r93_contexts"]:
            context_id = context["id"]
            archive = context["archive"]
            rr_raw = read_pin(resolver.materialize(original_member_spec(archive, context["result"])), context["result"])
            rr = parse(rr_raw)
            need(rr["status"] == "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPED_AUDIT_PASS" and
                 rr["source_commit"] == context["source_commit"] and
                 rr["expected_endpoint_count"] == context["expected_endpoint_count"] and
                 rr["old_dependency_builds"] == 0 and rr["old_dependency_replays"] == 0 and
                 rr["native_proof_invocations"] == 3 and len(rr["records"]) == 3 and rr["errors"] == [],
                 "Original R93 receipt scope changed")
            need([x["stage"] for x in rr["records"]] == ["compile", "replay", "audit"] and
                 all(x["status"] == "PASS" and x["exit_code"] == 0 and not x["timed_out"] for x in rr["records"]),
                 "Original R93 stage did not pass")
            root_record = rr["records"][0]
            need(all(x["object_sha256"] == root_record["object_sha256"] for x in rr["records"]) and
                 all(x["input_object_sha256"] == root_record["object_sha256"] for x in rr["records"][1:]),
                 "Original R93 same-object identity changed")
            put(rr_raw, {"kind": "original-r93-result", "context": context_id, "run_id": context["run_id"]})
            need(set(x["module"] for x in context["module_rows"]) ==
                 set(rr["imports"]) | {root_record["module"]}, "R93 context module set changed")
            for row in context["module_rows"]:
                module = row["module"]
                prior = rr["imports"].get(module)
                if prior is None:
                    need(module == root_record["module"] and row["source"]["sha256"] == root_record["source_sha256"] and
                         row["object"]["sha256"] == root_record["object_sha256"] and
                         row["object"]["bytes"] == root_record["object_bytes"], "R93 root identity changed")
                else:
                    need(row["source"]["sha256"] == prior["source_sha256"] and
                         row["object"]["sha256"] == prior["object_sha256"] and
                         (row["trace"]["sha256"] if row["trace"] else None) == prior["trace_sha256"] and
                         row["accepted_key"] == prior["accepted_key"], "R93 imported identity changed")
                sr = read_pin(resolver.materialize(original_member_spec(archive, row["source"])), row["source"])
                ob = read_pin(resolver.materialize(original_member_spec(archive, row["object"])), row["object"])
                trace = copy_spec(archive, row["trace"], {"kind": "original-trace", "module": module,
                                   "context": context_id}) if row["trace"] else None
                add_module(context_id, module, sr, ob,
                           {"run_id": context["run_id"], "original_result_sha256": context["result"]["sha256"],
                            "source_member": row["source"]["member"], "object_member": row["object"]["member"]},
                           trace=trace, accepted_key=row["accepted_key"])
            for pin in context["evidence_files"]:
                copy_spec(archive, pin, {"kind": "original-r93-acceptance-evidence", "context": context_id})

        original.verify_unchanged(imports, snapshot)
        need(len(rows) == EXPECTED_MODULES, "Distinct module-name count changed")
        actual_objects = {digest for hashes in rows.values() for digest in hashes}
        need(len(actual_objects) == EXPECTED_OBJECTS, "Distinct original object-payload count changed")
        variants = [{"module": name, "objects": sorted(values)} for name, values in sorted(rows.items()) if len(values) > 1]
        need(variants == sorted(plan["expected_object_variants"], key=lambda x: x["module"]), "Object variant set changed")
        project = tuple(manifest["project_prefixes"])
        missing = sorted({dep for source in sources.values() for dep in source["imports"]
                          if dep.startswith(project) and dep not in sources})
        need(not missing, "Incomplete preserved project closure")
        for context, mapping in contexts.items():
            write_new(output / "contexts" / (context + ".json"), json_bytes({
                "schema": "r93-original-context-object-map-v1", "context": context,
                "import_environment_created": False, "modules": mapping}))
        receipt.update({"status": "ORIGINAL_PRODUCTS_EXPORTED_CONTEXTS_NOT_COMPOSED",
                        "distinct_module_names": len(rows), "distinct_object_payloads": len(actual_objects),
                        "object_variants": variants, "source_graph": {n: s["imports"] for n, s in sorted(sources.items())},
                        "contexts": {k: len(v) for k, v in contexts.items()}, "payloads": payloads,
                        "payload_regular_bytes": total, "missing_project_dependencies": missing,
                        "new_downloads": resolver.downloads, "original207_restoration_status": intake["status"]})
        write_new(output / "EXPORT.json", json_bytes(receipt))
        with tarfile.open(archive_path, "x:gz") as archive:
            for path in sorted(output.rglob("*")):
                if path.is_dir():
                    continue
                regular(path)
                archive.add(path, arcname="reuse-only-union/" + path.relative_to(output).as_posix(), recursive=False)
        archive_raw = regular(archive_path).read_bytes()
        summary = {"status": receipt["status"], "archive_bytes": len(archive_raw),
                   "archive_sha256": sha(archive_raw), "module_names": len(rows),
                   "distinct_object_payloads": len(actual_objects), "lean_commands": 0, "checker_commands": 0,
                   "common_context_acceptance": "NOT_ASSERTED"}
        write_new(archive_path.with_suffix(archive_path.suffix + ".summary.json"), json_bytes(summary))
        print(json.dumps(summary, sort_keys=True))
        return 0
    except Exception as error:
        receipt.update({"status": "FAILED_EXPORT_NO_PROOF_EXECUTION",
                        "failure_type": type(error).__name__, "failure": str(error),
                        "payloads": payloads, "payload_regular_bytes": total})
        failure = output / "EXPORT_FAILED.json"
        if not failure.exists():
            write_new(failure, json_bytes(receipt))
        raise
    finally:
        if resolver is not None:
            resolver.close()

if __name__ == "__main__":
    raise SystemExit(main())

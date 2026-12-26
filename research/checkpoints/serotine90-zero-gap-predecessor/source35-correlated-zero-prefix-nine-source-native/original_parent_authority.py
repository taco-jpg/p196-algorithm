#!/usr/bin/env python3
"""Direct complete raw acceptance reader for the successful recovery parent.

Every accepted byte, key and receipt is checked after the complete parent ZIP.
This reader neither executes historical controllers nor compiles/replays proofs.
A live authority token is minted only after all raw semantic checks return.
"""
import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import sys
from types import SimpleNamespace

sys.dont_write_bytecode = True
_PACKET = Path(__file__).resolve(strict=True).parent
PINS = {
    "parent_archive.py": "41d3d41ff182529ce2159d0fff548e0231c23693",
    "producer_receipt_shapes.py": "4d359e4fd95d8f160c57f7e92545e3ecaa3d3a21",
    "producer_manifest.template.json": "45f1f1cd8b53f234470ad8f2f8d677271ab94df2",
}


def _load(name, label):
    path = _PACKET / name
    assert path.is_file() and not path.is_symlink()
    raw = path.read_bytes()
    assert hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest() == PINS[name]
    loader = importlib.util.spec_from_file_location(label, path)
    assert loader is not None and loader.loader is not None
    module = importlib.util.module_from_spec(loader)
    loader.loader.exec_module(module)
    return module


a = _load("parent_archive.py", "next9_complete_parent_archive")
h = _load("producer_receipt_shapes.py", "next9_original_receipt_shapes")
g, c, t, SPEC, P = a.g, a.c, a.t, a.SPEC, h.PRODUCER
require, record, regular_bytes, parse_json = c.require, c.record, c.regular_bytes, c.parse_json
_LIVE_AUTHORITY = object()
_SOURCE_BLOB = c.git_blob(regular_bytes(_PACKET, "original_parent_authority.py"))
_ROOT = Path.cwd().resolve(strict=True)
require(_PACKET == _ROOT / t.APPLICATION_PACKET, "Parent reader packet context differs")


def read_member(view, binding, name, remaining):
    remaining()
    expected = binding["files"][name]
    raw = regular_bytes(view, name, expected["bytes"])
    require(record(raw) == expected, "Original parent raw member differs: " + name)
    return raw


def historical_compiler_records(view, binding, remaining):
    result, checkout = {}, None
    runtime = SPEC["expected_producer"]["runtime"]
    for phase in ("before-acquisition", "before-installation", "after-native"):
        stem = runtime + "-compiler-" + phase
        raw = g.read_bound_role(view, binding, "compiler_" + phase + "_receipt")
        stdout = g.read_bound_role(view, binding, "compiler_" + phase + "_stdout")
        stderr = g.read_bound_role(view, binding, "compiler_" + phase + "_stderr")
        row = g.require_role_keys(parse_json(raw, "Parent strict compiler observation"), "compiler")
        require(row["source_commit"] == SPEC["parent"]["source_commit"]
                and row["phase"] == phase and row["command"] == ["lake", "env", "lean", "--version"]
                and row["timeout_seconds"] == 30 and row["returncode"] == 0
                and row["timed_out"] is False and row["stderr_used_for_version"] is False
                and row["expected_version"] == t.COMPILER_VERSION
                and row["stdout"] == {"path": stem + ".stdout", "record": record(stdout)}
                and row["stderr"] == {"path": stem + ".stderr", "record": record(stderr)}
                and row["acceptance_claimed"] is False
                and stdout.decode("utf-8", errors="strict").strip() == t.COMPILER_VERSION
                and isinstance(row["elapsed_seconds"], (int, float))
                and 0 <= row["elapsed_seconds"] <= 30,
                "Parent strict compiler source/streams/status differs")
        current_checkout = Path(row["cwd"])
        require(current_checkout.is_absolute() and current_checkout.name == "lean"
                and ".." not in current_checkout.parts,
                "Historical compiler directory is malformed")
        if checkout is None:
            checkout = current_checkout
        require(current_checkout == checkout, "Parent compiler phases used different checkouts")
        result[phase] = {"receipt": record(raw), "stdout": record(stdout), "stderr": record(stderr),
                         "returncode": 0, "timeout_seconds": 30}
        remaining()
    measured = SPEC["measured_parent_authority"]
    if measured["compiler_records"] is not None:
        require(result == measured["compiler_records"], "Observed parent compiler records differ")
    if measured["workspace_path"] is not None:
        require(str(checkout.parent) == measured["workspace_path"], "Observed historical workspace differs")
    return result, checkout.parent


def validate_manifest(view, binding):
    raw = g.read_bound_role(view, binding, "bound_manifest")
    value = parse_json(raw, "Actual parent bound manifest")
    template_raw = regular_bytes(_PACKET, "producer_manifest.template.json")
    require(c.git_blob(template_raw) == PINS["producer_manifest.template.json"]
            and record(template_raw) == SPEC["expected_producer"]["manifest_template"]["record"],
            "Pinned historical NULL manifest template differs")
    expected = parse_json(template_raw, "Historical source-only NULL manifest")
    require(expected["base_commit"] is None and len(expected) == 78,
            "Historical manifest source template is already bound")
    expected["base_commit"] = SPEC["parent"]["base_commit"]
    require(value == expected
            and value["restorer_source_git_blob"] == "13c72a90d46f987b8653aa9e043eca76b231b31b",
            "Complete actual bound parent manifest differs from its exact source template")
    return raw, value


def complete_report(report, label):
    require(isinstance(report, dict) and report["schema"] == 1
            and report["status"] == "passed" and report["errors"] == [],
            label + ": canonical result incomplete")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        require(report["phases"][phase]["status"] == "passed", label + ": phase incomplete")


def validate_sources(view, binding, report, intake, remaining):
    read = lambda name: read_member(view, binding, name, remaining)
    protected = intake["protected_sources"]
    require(isinstance(protected, dict) and set(protected) == {"files", "absent_instruction_files"}
            and isinstance(protected["files"], dict)
            and isinstance(protected["absent_instruction_files"], list)
            and len(set(protected["absent_instruction_files"])) == len(protected["absent_instruction_files"]),
            "Historical protected source shape differs")
    for name, pin in protected["files"].items():
        require(record(read(name)) == pin, "Historical protected source differs: " + name)
    for name in protected["absent_instruction_files"]:
        c._relative(name)
        require(name not in binding["files"], "Historically absent instruction source appeared")
    source_hashes = report["source_modules_sha256"]
    for module, row in t.EXPECTED_PARENT_SOURCE_PINS.items():
        raw = read(row["path"])
        require(c.git_blob(raw) == row["git_blob"] and len(raw) == row["bytes"]
                and source_hashes[module] == hashlib.sha256(raw).hexdigest(),
                "Parent canonical source identity differs: " + module)
    for row in P["APPLICATION_SOURCE_GRAPH"]:
        raw = read(row["path"])
        require(c.git_blob(raw) == row["git_blob"] and len(raw) == row["bytes"]
                and re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$", raw.decode("utf-8"), re.MULTILINE)
                    == row["imports"], "Parent exact import graph differs")
    for row in P["APPLICATION_SOURCE_INPUTS"]:
        require(read(row["path"]) == read(row["canonical_path"]),
                "Parent staged/canonical source bytes differ")
    for endpoint, header in P["APPLICATION_PUBLIC_TYPES"].items():
        module = endpoint.rsplit(".", 1)[0]
        source = read("lean/" + module.replace(".", "/") + ".lean").decode("utf-8")
        require(source.count(header + P["APPLICATION_SOURCE_DELIMITERS"][endpoint]) == 1,
                "Parent complete public source header differs")
    for owner_pin in t.EXPECTED_PARENT_OWNER_PINS:
        raw = read(owner_pin["path"])
        require(c.git_blob(raw) == owner_pin["git_blob"], "Parent owner identity differs")
        owner = parse_json(raw, "Complete historical registry owner")
        entry = owner["projects"][owner_pin["project"]] if owner_pin["central"] else owner[owner_pin["project"]]
        require(set(owner_pin["modules"]) <= set(entry["modules"]), "Parent owner module membership differs")
        for module in entry["modules"]:
            name = "lean/" + module.replace(".", "/") + ".lean"
            require(name in protected["files"]
                    and source_hashes[module] == hashlib.sha256(read(name)).hexdigest(),
                    "Parent complete owner source closure differs: " + module)
    for name, digest in t.CONTROL_PINS.items():
        require(hashlib.sha256(read(name)).hexdigest() == digest, "Parent canonical control differs")
    return protected


def validate_canonical(view, binding, products, keys, ledger_raw, remaining):
    read = lambda name: read_member(view, binding, name, remaining)
    report_raw = g.read_bound_role(view, binding, "canonical_report")
    log_raw = g.read_bound_role(view, binding, "canonical_log")
    report = parse_json(report_raw, "Actual parent canonical report")
    complete_report(report, "Successful parent")
    parent = SPEC["parent"]
    modules, project = P["APPLICATION_MODULES"], SPEC["expected_producer"]["project"]
    new_keys = {module: keys[module] for module in modules}
    require(report["source_commit"] == parent["source_commit"] and report["base"] == parent["base_commit"]
            and report["mode"] == "changed" and report["toolchain"] == t.TOOLCHAIN
            and report["compiler_version"] == t.COMPILER_VERSION
            and report["requested_build_modules"] == sorted(modules)
            and report["requested_audit_projects"] == [project]
            and report["phases"]["build"]["selected_module_count"] == 22
            and report["phases"]["build"]["returncode"] == 0
            and report["phases"]["axioms"]["endpoint_entries_checked"] == 24
            and report["phases"]["rules"]["errors"] == report["phases"]["axioms"]["errors"] == []
            and report["kernel_replay_batch_size"] == 1
            and report["allowed_axioms"] == sorted(t.AXIOMS),
            "Parent source/base/compiler/22-FIRST/24-audit scope differs")
    require(report["verification_script_sha256"] == hashlib.sha256(read("tools/verify.py")).hexdigest()
            and report["verification_support_sha256"] ==
                {"lean_source.py": hashlib.sha256(read("tools/lean_source.py")).hexdigest()},
            "Parent canonical engine/parser source identity differs")
    tree = hashlib.sha256(json.dumps({
        "modules": report["source_modules_sha256"], "registry": report["registry_sha256"],
        "toolchain": report["toolchain"]}, sort_keys=True).encode()).hexdigest()
    require(tree == report["source_tree_sha256"], "Parent canonical source-tree digest differs")
    replay = report["phases"]["kernel_replay"]
    require(replay["status"] == "passed" and replay["errors"] == []
            and replay["module_count"] == replay["requested_replay_count"] == 22
            and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
            and replay["batch_size"] == 1 and replay["accepted_module_keys"] == new_keys,
            "Parent actual22 FIRST SAME-object keys differ")
    require(set(report["endpoint_audits"]) == {project}, "Parent claimed an extra project audit")
    audit = report["endpoint_audits"][project]
    require(audit["requested"] == P["APPLICATION_AUDITS"]
            and set(audit["observed_axioms"]) == set(P["APPLICATION_AUDITS"])
            and all(isinstance(value, list) and set(value) <= set(t.AXIOMS)
                    for value in audit["observed_axioms"].values()),
            "Parent full24 source axiom audits differ")
    text = log_raw.decode("utf-8", errors="strict")
    require("ALL CHECKS PASSED" in text
            and "[kernel replay] 22 module(s); 0 unchanged since lean4checker last accepted them; 22 to re-check" in text,
            "Parent canonical completion/FIRST log is missing")
    compiled = [line for line in text.splitlines() if "Built " in line or "Building " in line]
    def mentions(line, module):
        return re.search(r"(?<![A-Za-z0-9_.])" + re.escape(module) + r"(?![A-Za-z0-9_.])", line) is not None
    unexpected = [line for line in compiled
                  if any(mentions(line, module) for module in P["APPLICATION_ACCEPTED_MODULES"])]
    require(unexpected == [], "Parent recompiled an accepted old source")
    observed = [module for module in modules if any(mentions(line, module) for line in compiled)]
    require(set(observed) <= set(P["APPLICATION_NEW_BUILD_MODULES"]),
            "Parent compiled a module outside its exact repaired-build selection")
    return {"report_raw": report_raw, "report": report, "log_raw": log_raw, "audit": audit,
            "keys": new_keys, "ledger_raw": ledger_raw,
            "unexpected_original_compilations": unexpected,
            "observed_new_compilation_modules": observed,
            "build_authority": "ONLY7_REPAIRED_PRODUCTS_ABSENT_BEFORE_BUILD;252_ACCEPTED_AND_CACHE_PRODUCTS_PRESERVED",
            "displayed_build_log_may_be_truncated": True}


def validate_historical_acquisition(view, binding, historical_spec, intake, compiler, remaining):
    download_raw = g.read_bound_role(view, binding, "download")
    selection_raw = g.read_bound_role(view, binding, "selection")
    download = parse_json(download_raw, "Original parent sole285 download")
    selection = parse_json(selection_raw, "Original parent raw selection")
    acquisition = intake["acquisition"]
    outer = acquisition["outer285"]
    inner = acquisition["retained279_transport"]
    source = SPEC["parent"]["source_commit"]
    require(outer["archive"] == binding["files"][SPEC["retained_inner"]["member"]]
            and outer["binding"] == historical_spec["parent"]["binding"]
            and outer["payload_files"] == historical_spec["parent"]["payload_files"] == 401
            and outer["zip_files"] == historical_spec["parent"]["zip_files"] == 402
            and outer["retained_inner_member"] == SPEC["retained_inner"]["nested_member"]
            and outer["retained_inner_record"] == SPEC["retained_inner"]["nested_record"]
            and outer["all_member_names_sizes_and_raw_identities_authenticated"] is True
            and outer["complete_original285_retained"] is True
            and outer["old_provider_acquisitions"] == 0
            and inner["archive"] == SPEC["retained_inner"]["nested_record"]
            and inner["complete_original279_retained"] is True
            and inner["all_member_names_sizes_and_raw_identities_authenticated"] is True
            and inner["old_provider_acquisitions"] == 0,
            "Historical parent transport identity/custody differs")
    expected_selection = {
        "schema": "p196-corridor22-original285-raw-selection-v1",
        "status": "COMPLETE_ORIGINAL285_MEMBER_VIEW_AUTHENTICATED",
        "source_commit": source, "raw_view": historical_spec["runtime"]["view_name"],
        "outer285": outer, "retained279_transport": inner,
        "current_parent_acquisitions": 1, "old_provider_acquisitions": 0,
        "historical_semantic_controller_calls": 0, "acceptance_claimed": False}
    require(selection == expected_selection, "Complete historical raw-selection receipt differs")
    provider_path = SPEC["expected_producer"]["packet"] + "/original285-provider.json"
    provider_raw = read_member(view, binding, provider_path, remaining)
    require(download["schema"] == "p196-corridor22-original285-download-v1"
            and download["status"] == "COMPLETE285_AND_RETAINED279_BYTES_AUTHENTICATED"
            and download["source_commit"] == source and download["parent"] == historical_spec["parent"]
            and download["saved_provider_records"] == {"provider": record(provider_raw)}
            and download["archive"] == outer["archive"] and download["outer285"] == outer
            and download["retained279_transport"] == inner
            and download["compiler_before_acquisition"] == compiler["before-acquisition"]
            and download["archive_endpoint_request_count"] == download["archive_transfer_count"]
                == download["current_parent_acquisitions"] == download["original285_acquisitions"] == 1
            and download["original279_acquisitions"] == download["old_provider_acquisitions"]
                == download["fresh_provider_metadata_request_count"]
                == download["separate_capsule_acquisitions"] == download["accepted_input_compilations"]
                == download["accepted_input_replays"] == download["ledger_entries_synthesized"]
                == download["historical_semantic_controller_calls"] == 0
            and download["selection"] == record(selection_raw)
            and download["acceptance_claimed"] is False and 0 <= download["elapsed_seconds"] <= 300,
            "Historical sole285 acquisition record differs")
    expected = {
        "archive": outer["archive"], "outer285": outer, "retained279_transport": inner,
        "download_receipt": record(download_raw), "selection_receipt": record(selection_raw),
        "compiler_before_acquisition": compiler["before-acquisition"],
        "current_parent_acquisitions": 1, "original285_acquisitions": 1,
        "original279_acquisitions": 0, "old_original_provider_acquisitions": 0,
        "separate_capsule_acquisitions": 0, "historical_semantic_controller_calls": 0}
    require(acquisition == expected, "Historical acquisition complete field correspondence differs")
    return expected


def validate_intake(intake, manifest_raw, manifest, products, keys, baseline_raw, compiler):
    g.require_role_keys(intake, "intake")
    source = SPEC["parent"]["source_commit"]
    protected_paths = P["APPLICATION_PROTECTED_PRODUCT_PATHS"]
    protected_products = {name: products[name] for name in protected_paths}
    cache_keys = {module: keys[module] for module in P["APPLICATION_COMPILE_CACHE_MODULES"]}
    traces = {module: record(products["lean/.lake/build/lib/lean/" + module.replace(".", "/") + ".trace"])
              for module in P["APPLICATION_COMPILE_CACHE_MODULES"]}
    require(len(protected_products) == 252 and len(cache_keys) == len(traces) == 21
            and intake["source_commit"] == source and intake["base_commit"] == manifest["base_commit"]
            and intake["manifest"] == record(manifest_raw)
            and intake["target_modules"] == P["APPLICATION_MODULES"]
            and intake["requested_full_audits"] == P["APPLICATION_AUDITS"]
            and intake["explicit_argument_counts"] == P["APPLICATION_EXPLICIT_ARGUMENT_COUNTS"]
            and intake["full_public_types"] == P["APPLICATION_PUBLIC_TYPES"]
            and intake["full_result_types"] == P["APPLICATION_RESULT_TYPES"]
            and intake["accepted_module_keys"] == t.HISTORICAL_ACCEPTED15_KEYS
            and intake["compiled_only_module_keys"] == cache_keys
            and intake["compiled_only_trace_records"] == traces
            and intake["compiled_only_status"] == "COMPILE_CACHE_ONLY_NO_KERNEL_REPLAY_OR_FULL_AUDIT"
            and intake["installed_original_product_records"] ==
                {name: record(raw) for name, raw in protected_products.items()}
            and intake["genuine_original279_ledger"] == record(baseline_raw)
            and intake["retained_native2_keys"] == P["NATIVE2_RETAINED_KEYS"]
            and intake["foundation_key_present_in_genuine_ledger"] is False,
            "Historical252 intake source/types/product/key correspondence differs")
    summary = intake["original_authority"]
    require(summary["accepted_module_keys"] == t.HISTORICAL_ACCEPTED15_KEYS
            and summary["compiled_only_module_keys"] == cache_keys
            and summary["compiled_only_trace_records"] == traces
            and summary["protected_product_records"] == intake["installed_original_product_records"]
            and summary["genuine_original279_ledger"] == record(baseline_raw)
            and summary["accepted_modules"] == 15 and summary["accepted_products"] == 105
            and summary["compiled_only_modules"] == P["APPLICATION_COMPILE_CACHE_MODULES"]
            and summary["compiled_only_products"] == 147
            and summary["fresh_acceptance_claimed"] is False
            and summary["foundation_key_present_in_ledger"] is False
            and summary["accepted_compilations"] == summary["accepted_replays"]
                == summary["old_provider_acquisitions"] == summary["historical_semantic_controller_calls"]
                == summary["failed_products_admitted"] == summary["synthetic_ledger_entries"] == 0,
            "Historical accepted/cache authority does not match its actual retained objects")
    install = {**protected_products, t.LEDGER: baseline_raw}
    require(len(install) == 253 and set(intake["destinations"]) == set(install),
            "Historical installed product/ledger path set differs")
    for name, raw in install.items():
        row = intake["destinations"][name]
        require(set(row) == {"record", "newly_installed"} and row["record"] == record(raw)
                and type(row["newly_installed"]) is bool, "Historical install destination differs")
    require(intake["fresh_products_absent"] == P["APPLICATION_NEW_BUILD_PRODUCT_PATHS"]
            and intake["initial_target_products_absent"] == P["APPLICATION_FRESH_PRODUCT_PATHS"]
            and intake["retained_modules"] == 15 and intake["retained_products"] == 105
            and intake["compiled_only_modules"] == 21 and intake["compiled_only_products"] == 147
            and intake["protected_products"] == 252 and intake["installed_files_including_ledger"] == 253
            and intake["accepted_input_compilations"] == intake["accepted_input_replays"]
                == intake["ledger_entries_synthesized"] == intake["source_overwrites"]
                == intake["historical_controller_calls"] == 0
            and intake["compiler_version_observation"] == t.COMPILER_VERSION
            and intake["compiler_observation_record"] == compiler["before-installation"]
            and 0 <= intake["elapsed_seconds"] <= 300,
            "Historical producer intake resources/status/counters differ")
    return {"summary": summary, "keys": t.HISTORICAL_ACCEPTED15_KEYS,
            "cache_keys": cache_keys, "cache_trace_records": traces,
            "products": protected_products, "ledger_raw": baseline_raw}, install


def validate_full_imported(view, binding, full, ledger_raw, final259, remaining):
    g.require_role_keys(full, "full_imported")
    expected_inputs = P["APPLICATION_IMPORTED_AUDIT_INPUTS"]
    require(full["source_commit"] == SPEC["parent"]["source_commit"]
            and full["inputs"] == expected_inputs and full["full_example_count"] == 24
            and full["accepted_input_compilations"] == full["kernel_replay_invocations"] == 0
            and full["all259_product_fingerprints_before"]
                == full["all259_product_fingerprints_after"] == final259
            and full["ledger_before"] == full["ledger_after"] == record(ledger_raw)
            and len(full["results"]) == 22,
            "Parent complete imported scope/product/ledger epoch differs")
    read = lambda name: read_member(view, binding, name, remaining)
    prefix = SPEC["expected_producer"]["runtime"] + "-full-imported-audits/"
    wanted = {prefix + "Audit" + str(j) + extension
              for j in range(22) for extension in (".lean", ".log")}
    require({name for name in binding["files"] if name.startswith(prefix)} == wanted,
            "Parent imported source/log inventory differs")
    historical_work = None
    for ordinal, (row, expected) in enumerate(zip(full["results"], expected_inputs, strict=True)):
        source = read(expected["path"])
        log = read(prefix + "Audit" + str(ordinal) + ".log")
        command = row["command"]
        require(isinstance(command, list) and len(command) == 4
                and command[:3] == ["lake", "env", "lean"] and isinstance(command[3], str),
                "Parent historical imported command shape differs")
        historical_source = Path(command[3])
        work = historical_source.parent
        require(historical_source.is_absolute() and ".." not in historical_source.parts
                and historical_source.name == "Audit" + str(ordinal) + ".lean"
                and work.name == SPEC["expected_producer"]["runtime"] + "-full-imported-audits",
                "Parent historical imported command path differs")
        if historical_work is None:
            historical_work = work
        require(work == historical_work, "Parent imported rows used different historical work directories")
        require(read(prefix + "Audit" + str(ordinal) + ".lean") == source
                and c.git_blob(source) == expected["git_blob"] and len(source) == expected["bytes"]
                and row["module"] == expected["module"] and row["source"] == record(source)
                and row["source_git_blob"] == expected["git_blob"]
                and row["endpoints"] == expected["endpoints"]
                and row["explicit_arguments"] == expected["explicit_arguments"]
                and row["returncode"] == 0 and row["timeout"] is False
                and 0 <= row["elapsed_seconds"] <= 900 and row["log"] == record(log),
                "Parent complete imported source/result differs")
        text = source.decode("utf-8", errors="strict")
        require(len(re.findall(r"^example\b", text, re.MULTILINE)) == len(expected["endpoints"]),
                "Parent full imported source is abbreviated")
        for header, delimiter in zip(expected["full_example_headers"], expected["proof_delimiters"], strict=True):
            require(text.count(header + delimiter) == 1, "Parent literal full audit header differs")
        cleanup = row["cleanup"]
        require(cleanup["parent_reaped"] is True and cleanup["group_absent"] is True
                and cleanup["output_pipe_complete"] is True
                and not cleanup.get("unexpected_residual_group", False)
                and type(cleanup["pid"]) is int and cleanup["pid"] > 0
                and cleanup["pgid"] == cleanup["pid"],
                "Parent imported process ownership/cleanup is incomplete")
    known_tmp = SPEC["measured_parent_authority"]["runner_temp_path"]
    if known_tmp is not None:
        require(str(historical_work.parent) == known_tmp, "Known historical RUNNER_TEMP differs")
    return str(historical_work.parent)


def validate_parent(context, remaining):
    view, binding = context["view"], context["binding"]
    read = lambda name: read_member(view, binding, name, remaining)
    raw = {role: g.read_bound_role(view, binding, role)
           for role in ("preparation", "intake", "after", "acceptance", "full_imported", "ledger")}
    preparation = g.require_role_keys(parse_json(raw["preparation"], "Parent preparation"), "preparation")
    intake = g.require_role_keys(parse_json(raw["intake"], "Parent intake"), "intake")
    after = g.require_role_keys(parse_json(raw["after"], "Parent preservation"), "after")
    acceptance = g.require_role_keys(parse_json(raw["acceptance"], "Parent full acceptance"), "acceptance")
    full = g.require_role_keys(parse_json(raw["full_imported"], "Parent imported audits"), "full_imported")
    manifest_raw, manifest = validate_manifest(view, binding)
    compiler, workspace = historical_compiler_records(view, binding, remaining)
    products = {name: read(name) for name in t.EXPECTED_PARENT_PRODUCTS}
    product_records, keys = g.validate_parent_products(binding, products)
    ledger, baseline, new_keys = g.validate_parent_ledger(
        binding, raw["ledger"], context["baseline_raw"], keys)
    canonical = validate_canonical(view, binding, products, keys, raw["ledger"], remaining)
    protected = validate_sources(view, binding, canonical["report"], intake, remaining)
    historical_authority, install = validate_intake(
        intake, manifest_raw, manifest, products, keys, context["baseline_raw"], compiler)
    validate_historical_acquisition(view, binding, context["historical_spec"], intake, compiler, remaining)
    before252, final259 = g.validate_producer_epochs(
        intake, after, full, acceptance, products, P["APPLICATION_PROTECTED_PRODUCT_PATHS"])
    canonical["final_fingerprints"] = final259
    runner_temp = validate_full_imported(view, binding, full, raw["ledger"], final259, remaining)
    source = SPEC["parent"]["source_commit"]
    require(preparation == h.expected_preparation(
        source, manifest_raw, manifest, historical_authority, intake, raw["intake"], install),
        "Complete parent preparation dictionary differs from actual installation")
    require(after == h.expected_after(
        source, manifest_raw, manifest, historical_authority, raw["intake"], intake,
        canonical, raw["full_imported"], compiler, before252),
        "Complete parent preservation dictionary differs from original producer")
    require(acceptance == h.expected_acceptance(
        source, view, manifest_raw, manifest, historical_authority, raw["intake"],
        intake, canonical, raw["full_imported"], compiler, record(raw["after"])),
        "Complete parent acceptance dictionary differs from original producer")
    records = {role: record(data) for role, data in raw.items()}
    records.update({"manifest": record(manifest_raw), "canonical_report": record(canonical["report_raw"]),
                    "canonical_log": record(canonical["log_raw"])})
    return {"products": products, "product_records": product_records, "keys": keys,
            "ledger_raw": raw["ledger"], "ledger": ledger, "baseline_raw": context["baseline_raw"],
            "baseline": baseline, "original22_keys": new_keys, "records": records,
            "compiler_observations": compiler, "historical_before252": before252,
            "historical_final259": final259, "historical_workspace": str(workspace),
            "historical_runner_temp": runner_temp, "historical_protected_sources": protected}


def prepare_raw_views(remaining):
    context = a.inspect_carrier(remaining, materialize=True)
    result = {
        "schema": "p196-next9-successful-parent-raw-selection-v1",
        "status": "COMPLETE_PARENT_MEMBERS_AUTHENTICATED_NO_ACCEPTANCE_GRANTED",
        "source_commit": os.environ["GITHUB_SHA"],
        "parent_source_commit": SPEC["parent"]["source_commit"],
        "raw_view": a.runtime_paths()["view_name"].name,
        "transport": context["transport"],
        "current_parent_acquisitions": 1, "old_provider_acquisitions": 0,
        "historical_semantic_controller_calls": 0, "acceptance_claimed": False}
    a.write_receipt(a.runtime_paths()["selection_name"], result)
    return result


def authenticate_inputs(remaining):
    context = a.inspect_carrier(remaining, materialize=False)
    value = validate_parent(context, remaining)
    p = SPEC["parent"]
    summary = {
        "schema": "p196-next9-direct-successful-recovery-parent-authority-v1",
        "status": "ACCEPTED37_259_BYTE_AUTHENTICATED_WITH_GENUINE_LEDGER",
        "source_commit": p["source_commit"], "base_commit": p["base_commit"], "tree": p["tree"],
        "run_id": p["run_id"], "job_id": p["job_id"], "attempt": p["attempt"],
        "root_acceptance": p["root_acceptance"], "independent_acceptance": p["independent_acceptance"],
        "outer": context["transport"], "raw_records": value["records"],
        "compiler_observations": value["compiler_observations"],
        "accepted_module_keys": value["keys"], "product_records": value["product_records"],
        "genuine_parent_ledger": record(value["ledger_raw"]),
        "retained_modules": 37, "retained_products": 259,
        "historical252_before259_after_correspondence_verified": True,
        "historical_stat_epochs_are_not_current_installation_stats": True,
        "complete_parent_archive_retention_required": True,
        "foundation_key_present_in_ledger": False,
        "accepted_compilations": 0, "accepted_replays": 0,
        "old_provider_acquisitions": 0, "historical_semantic_controller_calls": 0,
        "synthetic_ledger_entries": 0}
    value.update({"_token": _LIVE_AUTHORITY, "_reader_root": str(_ROOT),
                  "_reader_blob": _SOURCE_BLOB, "_current_source": os.environ["GITHUB_SHA"],
                  "view": context["view"], "binding": context["binding"],
                  "transport": context["transport"], "summary": summary})
    require_live_authority(value)
    return value


def require_live_authority(value):
    require(isinstance(value, dict) and value.get("_token") is _LIVE_AUTHORITY
            and value.get("_reader_root") == str(_ROOT)
            and value.get("_reader_blob") == _SOURCE_BLOB
            and value.get("_current_source") == os.environ["GITHUB_SHA"]
            and set(value["products"]) == set(t.EXPECTED_PARENT_PRODUCTS)
            and set(value["keys"]) == set(t.EXPECTED_PARENT_MODULES)
            and isinstance(value["ledger_raw"], bytes)
            and record(value["ledger_raw"]) == value["summary"]["genuine_parent_ledger"]
            and value["summary"]["source_commit"] == SPEC["parent"]["source_commit"],
            "Installation requires this reader's live current-context full parent authority")
    return value


if __name__ == "__main__":
    raise RuntimeError("Parent authority is called only through the pinned current host")

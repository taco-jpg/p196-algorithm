#!/usr/bin/env python3
"""Bind Root's frozen actual20/old57 inventory; never execute proof tools.

This is a copy adapter for an already reviewed closure, not a new admission of
its suppliers. Original per-module acceptance/context records remain verbatim
in ACCEPTED_OLD57_INPUTS.json. Only selected traces are copied; nonselection is
not evidence of historical absence. Descriptor models cannot validate objects.
"""
from __future__ import annotations
import hashlib
import importlib.util
import json
from pathlib import Path, PurePosixPath
import re
import stat
import sys

sys.dont_write_bytecode = True
CANONICAL = "18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e"
CANONICAL_DIRECTORY = "research/Direct196Nongrowth/ActualPairedClosure/native-preparation-v1"
BRANCH = "research/serotine91-actual-paired-ancestry-verify-20261224"
PLAN_PIN = {"bytes": 48299, "sha256": "debfaddc7755593f05aae71a025e18873bb7e506af0b4edf54ca330a0ea20b3c", "git_blob": "66cfec475c1be3e2baa81f7b0aceebd0385b959f"}
OLD_PIN = {"bytes": 303827, "sha256": "848c99a2b320acc6e0a7e50339fc76955d3adf89b3e2b2027a71fee3c3172725", "git_blob": "54380d1eeea2738e018a7c1d18a8dcbf3bed78f8"}
CHECKS_PIN = {"bytes": 5075, "sha256": "14b833d2fff159bb6878f552dfda12b5793f667557bde60ce5c2e5577a79c28b", "git_blob": "05f42223440847c46a99c2a92b952474403c88b5"}
API_PIN = {"bytes": 71965, "sha256": "49d6182864c1fb1ecac897871b845c0215f226c0c8f7dd45bbdb6ebbaf8985ce", "git_blob": "147e12fe220e1624375d4e792f554d2490dd7614"}
DOCUMENTS = {
    "NEW20_FULL22_PLAN.json": PLAN_PIN,
    "ACCEPTED_OLD57_INPUTS.json": OLD_PIN,
    "ROOT_INPUT_CHECKS.json": CHECKS_PIN,
    "CURRENT_ELEVEN_ACCEPTED_API_BINDINGS.json": API_PIN,
}
SCOPE = {"new_modules": 20, "full_endpoints": 22, "new_native_stages": 60,
         "old_modules": 57, "old_selected_files": 119, "old_native_stages": 0,
         "project_closure": 77}
HELPERS = {
    "successor_gate.py": "1168180f307e7f4dd05e81a8a07198923e75fbac",
    "lean_source.py": "e5be91155c1263d12742047dee17bfc1a831b411",
    "consumer_runtime_hydrate.py": "c8523ab3ec2d26bc584ef08ac2f0432c52f46970",
}
CODE_FILES = {"successor_gate.py", "lean_source.py", "consumer_runtime_hydrate.py",
              "frozen_input_binding.py", "prepare_actual_paired.py", "actual_paired_gate.py",
              "archive_inventory.py", "save_job_outcomes.py"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def dumps(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode()


def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def core_pin(row):
    return {key: row[key] for key in ("bytes", "sha256", "git_blob")}


def valid_pin(row):
    require(isinstance(row["bytes"], int) and row["bytes"] >= 0, "Invalid pinned length")
    require(re.fullmatch(r"[0-9a-f]{64}", row["sha256"]) is not None, "Invalid SHA256")
    require(re.fullmatch(r"[0-9a-f]{40}", row["git_blob"]) is not None, "Invalid Git blob")
    return core_pin(row)


def relative(name):
    path = PurePosixPath(name)
    require(isinstance(name, str) and path.parts and not path.is_absolute()
            and "\\" not in name and path.as_posix() == name
            and all(part not in {".", "..", ""} for part in path.parts), "Unsafe relative path")
    return path


def ordinary(path):
    path = Path(path).absolute()
    require(not any(p.is_symlink() for p in [path, *path.parents]), "Symlink rejected: " + str(path))
    require(path.is_file(), "Required ordinary file absent: " + str(path))
    return path


def file_pin(path):
    path = ordinary(path)
    size = path.stat().st_size
    sha = hashlib.sha256()
    blob = hashlib.sha1(b"blob " + str(size).encode() + b"\0")
    count = 0
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            count += len(block)
            sha.update(block)
            blob.update(block)
    require(count == size, "File size changed during hashing")
    return {"bytes": size, "sha256": sha.hexdigest(), "git_blob": blob.hexdigest()}


def exact(path, expected):
    raw = ordinary(path).read_bytes()
    require(pin(raw) == core_pin(expected), "Exact text identity differs: " + str(path))
    return raw


def ordered_files(rows):
    # Match Python Path ordering, including directory-component boundaries.
    return {name: rows[name] for name in sorted(rows, key=lambda name: tuple(relative(name).parts))}


def members(root):
    root = Path(root).absolute()
    require(root.is_dir() and not any(p.is_symlink() for p in [root, *root.parents]), "Unsafe root")
    result = set()
    for path in root.rglob("*"):
        require(not path.is_symlink(), "Symlink rejected: " + str(path))
        mode = path.stat().st_mode
        require(stat.S_ISDIR(mode) or stat.S_ISREG(mode), "Special file rejected")
        if stat.S_ISREG(mode):
            name = path.relative_to(root).as_posix()
            relative(name)
            result.add(name)
    return result


def validate_payload(root, expected_manifest):
    raw = ordinary(Path(root) / "payload_manifest.json").read_bytes()
    require(hashlib.sha256(raw).hexdigest() == expected_manifest, "Payload manifest differs")
    manifest = json.loads(raw)
    require(manifest["schema"] == "p196-actual20-strict-payload-v1"
            and manifest["canonical_commit"] == CANONICAL and manifest["scope"] == SCOPE,
            "Payload authority or scope differs")
    require(members(root) == set(manifest["files"]) | {"payload_manifest.json"},
            "Strict payload membership differs; review metadata belongs outside payload")
    for name, expected in manifest["files"].items():
        relative(name)
        require(file_pin(Path(root) / name) == valid_pin(expected), "Payload bytes differ: " + name)
    return manifest, raw


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def read_context(root):
    root = Path(root)
    data = {name: json.loads(exact(root / "provenance" / name, expected))
            for name, expected in DOCUMENTS.items()}
    origin = json.loads(ordinary(root / "provenance/BUNDLE_ORIGIN.json").read_bytes())
    require(origin["canonical_commit"] == CANONICAL
            and origin["canonical_directory"] == CANONICAL_DIRECTORY
            and origin["new_plan"] == PLAN_PIN and origin["old_inputs"] == OLD_PIN,
            "Frozen local bundle origin differs")
    for name in ["RUNTIME_AUTHORITY.json", "AUDIT_RENDER_ORDERS.json"]:
        data[name] = json.loads(exact(root / "provenance" / name, origin["files"][name]))
    for name, blob in HELPERS.items():
        expected = origin["files"]["helpers/" + name]
        require(expected["git_blob"] == blob, "Immutable helper authority differs")
        exact(root / name, expected)
    data["BUNDLE_ORIGIN.json"] = origin
    return data


def selected_files(old):
    result = {}
    for module in old["old_order"]:
        row = old["modules"][module]
        require(row["module"] == module, "Old module record key differs")
        for field, suffix in [("source", ".lean"), ("object", ".olean")]:
            expected = valid_pin(row[field])
            name = "work/" + module.replace(".", "/") + suffix
            require(name not in result, "Duplicate selected old path")
            result[name] = expected
        trace = row["selected_trace"]
        if trace is not None:
            result["work/" + module.replace(".", "/") + ".trace"] = valid_pin(trace)
    require(len(result) == 119 and sum(name.endswith(".trace") for name in result) == 5,
            "Exactly 57 source/object pairs and five selected traces required")
    return ordered_files(result)


def required_payload_files(context):
    names = set(selected_files(context["ACCEPTED_OLD57_INPUTS.json"])) | CODE_FILES
    names |= {"provenance/" + name for name in DOCUMENTS}
    names |= {"provenance/" + name for name in ["BUNDLE_ORIGIN.json", "RUNTIME_AUTHORITY.json", "AUDIT_RENDER_ORDERS.json"]}
    names |= {"history/physical_four_gate.py", "workflow.template.yml"}
    for row in context["NEW20_FULL22_PLAN.json"]["modules"]:
        prefix = "targets/" + row["module"].rsplit(".", 1)[1] + "/"
        names |= {prefix + name for name in ["source.lean.txt", "ImportedAudit.lean.txt", "ENDPOINTS.json"]}
    require(len(names) == 196, "Fixed payload shape differs")
    return names


def expected_audit(meta):
    return (meta["audit_header"] + "\n".join(meta["type_examples"]) + "\n"
            + "".join("#print axioms " + name + "\n" for name in meta["endpoints"])).encode()


def validate_texts(root, context):
    root = Path(root)
    plan, old = context["NEW20_FULL22_PLAN.json"], context["ACCEPTED_OLD57_INPUTS.json"]
    checks, api = context["ROOT_INPUT_CHECKS.json"], context["CURRENT_ELEVEN_ACCEPTED_API_BINDINGS.json"]
    require(plan["schema"] == "P196_ACTUAL20_FULL22_MINIMAL_OLD57_PLAN_V1"
            and old["schema"] == "P196_ACTUAL20_CURRENT_ACCEPTED_OLD57_V1", "Frozen input schemas differ")
    require(plan["authority_commit"] == old["authority_commit"] == "685ab527c7d56dd810724fed04f89b52c0bc4db5",
            "Original plan authority differs")
    require(plan["new_modules"] == 20 and plan["full_endpoints"] == 22
            and plan["new_native_stages"] == 60 and plan["old_modules"] == 57
            and plan["old_native_stages"] == old["old_native_processes"] == 0
            and plan["project_closure"] == old["project_closure_count"] == 77
            and plan["old_selected_copied_files"] == 119, "Exact frozen scope differs")
    require(plan["new_order"] == old["new_order"] and plan["old_order"] == old["old_order"], "Order differs")
    new_order, old_order = plan["new_order"], plan["old_order"]
    require(len(new_order) == len(set(new_order)) == 20 and len(old_order) == len(set(old_order)) == 57
            and not set(new_order) & set(old_order), "New/old scope overlap or duplicates")
    require(set(old["modules"]) == set(old["imports"]) == set(old_order), "Old inventory keys differ")
    require(plan["old_inputs"] == OLD_PIN and plan["source_api_bindings"] == old["api_bindings"] == API_PIN,
            "Actual current API and old-input bindings differ")
    require(checks["status"] == "PASS_DATA_ONLY" and checks["old57_whole_source_hashes_checked"] is True
            and checks["all57_original_object_git_locators_bound"] is True
            and checks["new_native_processes"] == checks["old_native_processes"] == 0,
            "Root frozen-input checks differ")
    require([row["module"] for row in checks["checks"]] == new_order
            and all(all(row[key] is True for key in ["literal_dependencies_precede", "complete_endpoint_metadata", "source_inventory_exact"])
                    for row in checks["checks"]), "Root source inventory checks differ")
    require(api["status"] == "PASS_ELEVEN_DIRECT_ACCEPTED_IMPORT_INTERFACES"
            and api["actual_source_nodes"] == 20 and api["direct_accepted_imports"] == len(api["bindings"]) == 11,
            "Current accepted API binding context differs")
    trace_policy = old["trace_policy"]
    require(trace_policy == checks["old_trace_policy"], "Selected-trace policy changed")
    selected = selected_files(old)
    policy = load_module("actual20_canonical_source_policy", root / "lean_source.py")
    helper = load_module("actual20_unchanged_native_helper", root / "successor_gate.py")
    require(helper.NATIVE_PROCESSES == 0 and helper.MEMORY == 8 * 1024**3
            and helper.SECONDS == 1200, "Native helper limits or import side effects differ")
    all_sources, rows, endpoints, available = {}, [], [], set(old_order)
    for module in old_order:
        record = old["modules"][module]
        source = exact(root / ("work/" + module.replace(".", "/") + ".lean"), record["source"])
        require([name for name in policy.imports(source.decode()) if name.startswith("P196.")] == old["imports"][module],
                "Pinned old project imports differ: " + module)
        require(record["source_readback"] == core_pin(record["source"]), "Root old-source readback differs")
        if record.get("acceptance") is not None:
            require(re.fullmatch(r"[0-9a-f]{40}", record["acceptance"]) is not None, "Root acceptance locator malformed")
        else:
            require(record.get("status", "").startswith("ACCEPTED") and record.get("accepted_key")
                    and record.get("report") and (record.get("carrier") or record.get("copy_receipt")),
                    "Original accepted context absent")
        all_sources[module] = source
    require(sum(old["modules"][name]["source"]["bytes"] for name in old_order) == old["source_bytes"] == 965614
            and sum(old["modules"][name]["object"]["bytes"] for name in old_order) == old["object_bytes"] == 99648408,
            "Original selected source/object totals differ")
    orders = context["AUDIT_RENDER_ORDERS.json"]
    require([r["module"] for r in orders] == new_order
            and all(r["order"] == "examples_then_queries" for r in orders), "Original audit render order differs")
    for index, row in enumerate(plan["modules"]):
        module = row["module"]
        require(row["index"] == index and module == new_order[index], "Target order differs")
        stem = module.rsplit(".", 1)[1]
        prefix = "targets/" + stem + "/"
        for field, name in [("source", "source.lean.txt"), ("audit", "ImportedAudit.lean.txt"), ("endpoints_file", "ENDPOINTS.json")]:
            require(row[field]["path"] == CANONICAL_DIRECTORY + "/" + prefix + name, "Canonical target path differs")
            require(context["BUNDLE_ORIGIN.json"]["files"][prefix + name] == core_pin(row[field]), "Root body inventory differs")
        source = exact(root / (prefix + "source.lean.txt"), row["source"])
        audit = exact(root / (prefix + "ImportedAudit.lean.txt"), row["audit"])
        meta = json.loads(exact(root / (prefix + "ENDPOINTS.json"), row["endpoints_file"]))
        require(meta["module"] == module and meta["endpoints"] == row["endpoints"], "Current endpoint metadata differs")
        count = row["full_endpoint_count"]
        require(count in {1, 2} and len(meta["endpoints"]) == len(meta["type_examples"]) == count == orders[index]["count"],
                "Complete full endpoint count differs")
        require(expected_audit(meta) == audit, "Unchanged original full audit render differs: " + module)
        helper.validate_source(source, policy, row["literal_imports"])
        helper.validate_source(audit, policy, [module])
        require(sum(line == "example" or line.startswith("example ") or line.startswith("example:")
                    for line in policy.strip(audit.decode()).splitlines()) == count, "Literal intended-type examples differ")
        require({name for name in row["literal_imports"] if name.startswith("P196.")} <= available,
                "Forward or missing target dependency: " + module)
        require(not (root / ("work/" + module.replace(".", "/") + ".olean")).exists(), "New target object already exists")
        rows.append({"index": index, "module": module, "imports": row["literal_imports"],
                     "source_sha256": row["source"]["sha256"], "source_bytes": row["source"]["bytes"],
                     "source_git_blob": row["source"]["git_blob"],
                     "source_origin": row["original_source_authority"], "canonical_source": row["source"],
                     "source_path": "work/" + module.replace(".", "/") + ".lean",
                     "audit_path": prefix + "ImportedAudit.lean.txt", "audit_sha256": row["audit"]["sha256"],
                     "audit_bytes": row["audit"]["bytes"], "audit_git_blob": row["audit"]["git_blob"],
                     "metadata_path": prefix + "ENDPOINTS.json", "metadata_pin": core_pin(row["endpoints_file"]),
                     "endpoints": meta["endpoints"], "type_examples": meta["type_examples"],
                     "audit_header": meta["audit_header"], "audit_query_order": "examples_then_queries",
                     "original_audit_layout": row["original_audit_layout"], "full_endpoint_count": count})
        endpoints.extend(meta["endpoints"])
        all_sources[module] = source
        available.add(module)
    require(len(rows) == 20 and len(endpoints) == len(set(endpoints)) == 22, "Full20/full22 target set differs")
    todo, closure = list(new_order), set()
    while todo:
        module = todo.pop()
        if module in closure:
            continue
        require(module in all_sources, "Missing project source in reviewed closure: " + module)
        closure.add(module)
        todo.extend(name for name in policy.imports(all_sources[module].decode()) if name.startswith("P196."))
    require(closure == set(new_order) | set(old_order) and len(closure) == 77, "Exact frozen closure differs")
    require(helper.NATIVE_PROCESSES == 0, "Data-only source validation launched native code")
    validation = {"schema": "p196-actual20-frozen-input-validation-v1", "status": "PASS_SOURCE_AND_DESCRIPTOR_DATA_ONLY",
                  "canonical_commit": CANONICAL, "plan": PLAN_PIN, "accepted_inventory": OLD_PIN,
                  "root_input_checks": CHECKS_PIN, "current_accepted_api_bindings": API_PIN,
                  "scope": SCOPE, "new_order": new_order, "old_order": old_order,
                  "full_endpoints": endpoints, "source_policy_checked_new_modules": 20,
                  "full_audits_exact": 20, "old_source_bodies_checked": 57,
                  "selected_trace_policy": trace_policy, "native_processes": 0,
                  "old_binary_body_validation": "Performed separately by actual_copy_receipt; descriptors alone do not validate objects"}
    return rows, selected, validation


def expected_copy_receipt(context, selected):
    return {"schema": "p196-actual20-old57-copy-receipt-v1", "status": "ACTUAL_SELECTED_BYTES_MATCH_ROOT_ACCEPTED_INPUTS",
            "authority_commit": CANONICAL, "root_accepted_inventory": OLD_PIN,
            "modules": context["ACCEPTED_OLD57_INPUTS.json"]["old_order"], "files": ordered_files(selected),
            "selected_files": 119, "selected_traces": 5,
            "trace_policy": context["ACCEPTED_OLD57_INPUTS.json"]["trace_policy"],
            "old_compilations": 0, "old_replays": 0, "old_audits": 0,
            "new_admission_by_copy_adapter": False}


def actual_copy_receipt(root, context, selected):
    # The production path hashes actual source/object/selected-trace bytes. There
    # is no fixture flag, descriptor fallback, remote acquisition, or native call.
    observed = {name: file_pin(Path(root) / name) for name in selected}
    require(observed == selected, "Actual old copied bytes differ from Root's accepted selection")
    return expected_copy_receipt(context, observed)


def prepare_model(root, manifest, manifest_raw, context, rows, selected, validation):
    """Pure expected layout/model. This does not claim binary bodies were read."""
    root = Path(root)
    require(manifest["schema"] == "p196-actual20-strict-payload-v1" and manifest["scope"] == SCOPE
            and manifest["canonical_commit"] == CANONICAL, "Manifest authority differs")
    require(set(manifest["files"]) == required_payload_files(context), "Exact controller payload shape differs")
    files = {name: core_pin(expected) for name, expected in manifest["files"].items()}
    require({name: files[name] for name in selected} == selected, "Manifest old material selection differs")
    generated = {
        "evidence/FROZEN_INPUT_VALIDATION.json": dumps(validation),
        "evidence/OLD57_COPY_RECEIPT.json": dumps(expected_copy_receipt(context, selected)),
        "payload_manifest.json": manifest_raw,
    }
    for name, raw in generated.items():
        require(name not in files, "Generated receipt collides with frozen payload")
        files[name] = pin(raw)
    for row in rows:
        name = row["source_path"]
        require(name not in files, "New target collides with copied old source")
        files[name] = {"bytes": row["source_bytes"], "sha256": row["source_sha256"], "git_blob": row["source_git_blob"]}
    old = context["ACCEPTED_OLD57_INPUTS.json"]
    dependencies = {}
    for module in old["old_order"]:
        record = old["modules"][module]
        data = {"source_sha256": record["source"]["sha256"], "object_sha256": record["object"]["sha256"],
                "source": core_pin(record["source"]), "object": core_pin(record["object"]),
                "original_record_in": "provenance/ACCEPTED_OLD57_INPUTS.json", "original_record_key": module}
        if record["selected_trace"] is not None:
            data["trace_sha256"] = record["selected_trace"]["sha256"]
            data["selected_trace"] = core_pin(record["selected_trace"])
        dependencies[module] = data
    runtime = context["RUNTIME_AUTHORITY.json"]
    control = {"schema": "p196-actual20-full22-control-v1", "branch": BRANCH,
               "canonical_commit": CANONICAL, "canonical_directory": CANONICAL_DIRECTORY,
               "scope": SCOPE, "source_plan": PLAN_PIN, "accepted_inputs": OLD_PIN,
               "root_input_checks": CHECKS_PIN, "current_accepted_api_bindings": API_PIN,
               "payload_manifest": pin(manifest_raw), "files": ordered_files(files),
               "modules": rows, "new_order": context["NEW20_FULL22_PLAN.json"]["new_order"],
               "old_order": old["old_order"], "dependencies": dependencies,
               "dependency_compilations": 0, "dependency_replays": 0, "dependency_audits": 0,
               "runtime": runtime["runtime"], "toolchain": runtime["toolchain"],
               "checker_commit": runtime["checker_commit"],
               "limits": {"memory_bytes": 8 * 1024**3, "cpu_seconds": 1200, "wall_seconds": 1200, "jobs": 1},
               "original_intake": {"preferred": "ONE_ZIP_ARTIFACT", "provider_acquisitions_by_controller": 0,
                                   "console_binary_export": False, "root_exclusive_acquisition": True},
               "scope_note": "Compile/replay/full-audit only these twenty original targets. Copy exactly Root's accepted old57/119 files. No claim about the unresolved whole196 problem."}
    return control, generated

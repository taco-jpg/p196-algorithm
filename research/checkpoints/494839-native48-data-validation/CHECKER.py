#!/usr/bin/env python3
"""Evaluate only exact pinned validate_inputs functions on an offline immutable blob cache."""
import ast
import base64
import builtins
import collections
import hashlib
import json
import os
from pathlib import Path
import re
import sys
import tempfile
import traceback

SCHEMA = "P196_COMPLETE_VALIDATE_INPUTS_DATA_ONLY_SPEC_V1"
FUNCTIONS = ("require", "sha", "blobsha", "identity", "check", "save",
             "imports_of", "get_blob", "select_path", "validate_inputs")
CONSTANTS = ("REPO", "WORKFLOW_PATH", "CHECKPOINT_ROOT", "ACTIVATION_PATH",
             "MANIFEST_PIN", "EXPECTED_COUNTS", "CURRENT_CONSUMED_COUNT",
             "EXPECTED_RUNTIME", "OFFICIAL_SDK_MODULES")
BUILTINS = ("RuntimeError", "ValueError", "TypeError", "KeyError",
            "all", "any", "bool", "dict", "enumerate", "int", "isinstance",
            "len", "list", "range", "set", "sorted", "str", "sum", "tuple", "zip")
ALLOWED_NAME_CALLS = set(BUILTINS) | set(FUNCTIONS) | {"api_json"}
FORBIDDEN_ENTRIES = ("main", "activation_guard", "restore_qualified",
                    "install_runtime", "invoke_original_guard", "import_type_audit",
                    "install_fresh_object", "emit_cloud_files", "write_api",
                    "publish_blob", "request", "download", "transport_event",
                    "preserve_current_evidence")
ALLOWED_METHODS = {
    "loads", "sha256", "sha1", "hexdigest", "encode", "decode",
    "fullmatch", "findall", "search", "b64decode", "join", "split", "splitlines",
    "startswith", "endswith", "replace", "get", "keys", "items", "values",
    "add", "append", "issubset", "open", "read_bytes", "write_bytes",
    "write", "flush", "fileno", "fsync", "chmod", "dump"
}

def identity(raw):
    return {
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest(),
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
    }

def pinned(raw, pin, label):
    got = identity(raw)
    if any(got[k] != pin[k] for k in ("git_blob", "bytes", "sha256")):
        raise RuntimeError("PIN_MISMATCH " + label)
    return raw

def assertion(value, label):
    if not value:
        raise RuntimeError(label)

def literal_metadata(node, values):
    if isinstance(node, ast.Name):
        assertion(node.id in values, "Only already-read literal metadata names")
        return values[node.id]
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
        return literal_metadata(node.left, values) + literal_metadata(node.right, values)
    if isinstance(node, ast.Call):
        assertion(
            isinstance(node.func, ast.Attribute)
            and isinstance(node.func.value, ast.Name)
            and node.func.value.id == "json" and node.func.attr == "loads"
            and len(node.args) == 1 and not node.keywords
            and isinstance(node.args[0], ast.Constant)
            and isinstance(node.args[0].value, str),
            "Metadata call is exactly json.loads of one literal")
        return json.loads(node.args[0].value)
    return ast.literal_eval(node)

# Narrow exception: four exact calls slicing whole pinned prior validation text.
# Global ALLOWED_METHODS remains unchanged; generic .index access is forbidden.
EXACT_PRIOR_VALIDATION_INDEX_DUMPS = frozenset((
    "Call(func=Attribute(value=Name(id='n43_prior_controller41', ctx=Load()), attr='index', ctx=Load()), args=[Constant(value='def validate_inputs(')], keywords=[])",
    "Call(func=Attribute(value=Name(id='n43_prior_controller41', ctx=Load()), attr='index', ctx=Load()), args=[Constant(value='\\ndef '), BinOp(left=Call(func=Attribute(value=Name(id='n43_prior_controller41', ctx=Load()), attr='index', ctx=Load()), args=[Constant(value='def validate_inputs(')], keywords=[]), op=Add(), right=Constant(value=1))], keywords=[])",
    "Call(func=Attribute(value=Name(id='n43_prior_controller42', ctx=Load()), attr='index', ctx=Load()), args=[Constant(value='def validate_inputs(')], keywords=[])",
    "Call(func=Attribute(value=Name(id='n43_prior_controller42', ctx=Load()), attr='index', ctx=Load()), args=[Constant(value='\\ndef '), BinOp(left=Call(func=Attribute(value=Name(id='n43_prior_controller42', ctx=Load()), attr='index', ctx=Load()), args=[Constant(value='def validate_inputs(')], keywords=[]), op=Add(), right=Constant(value=1))], keywords=[])",
))

def exact_prior_validation_index_call(node):
    return (isinstance(node, ast.Call)
            and ast.dump(node, annotate_fields=True, include_attributes=False)
            in EXACT_PRIOR_VALIDATION_INDEX_DUMPS)

def verify_exact_prior_validation_index_guard():
    positives = ["n43_prior_controller41.index(\"def validate_inputs(\")","n43_prior_controller41.index(\"\\ndef \", n43_prior_controller41.index(\"def validate_inputs(\") + 1)","n43_prior_controller42.index(\"def validate_inputs(\")","n43_prior_controller42.index(\"\\ndef \", n43_prior_controller42.index(\"def validate_inputs(\") + 1)"]
    negatives = ["other.index(\"def validate_inputs(\")","n43_prior_controller43.index(\"def validate_inputs(\")","n43_prior_controller41.index(\"def main(\")","n43_prior_controller41.index(\"def validate_inputs(\", 0)","n43_prior_controller42.index(\"\\ndef \", 1)","n43_prior_controller41.index(\"\\ndef \", n43_prior_controller41.index(\"def validate_inputs(\") - 1)","n43_prior_controller41.index(\"\\ndef \", n43_prior_controller41.index(\"def validate_inputs(\") + 2)","n43_prior_controller41.index(\"\\ndef \", n43_prior_controller42.index(\"def validate_inputs(\") + 1)","n43_prior_controller42.index(\"def validate_inputs(\", start=0)","n43_prior_controller41.index(needle)","container.n43_prior_controller41.index(\"def validate_inputs(\")","n43_prior_controller41.index(*needles)"]
    checks = []
    assertion("index" not in ALLOWED_METHODS,
              "The global method allowlist must still exclude index")
    assertion(len(EXACT_PRIOR_VALIDATION_INDEX_DUMPS) == 4,
              "Exactly four historical validation index expression shapes")
    for expression in positives:
        parsed = ast.parse(expression, mode="eval")
        assertion(exact_prior_validation_index_call(parsed.body),
                  "Exact positive historical index shape")
        check_function_calls(parsed)
        checks.append({"kind": "positive", "expression": expression, "matched": True})
    for expression in negatives:
        parsed = ast.parse(expression, mode="eval")
        assertion(not exact_prior_validation_index_call(parsed.body),
                  "Near-miss historical index shape must be rejected")
        rejection = None
        try:
            check_function_calls(parsed)
        except RuntimeError as error:
            rejection = str(error)
        assertion(rejection == "Unapproved selected-function method: index",
                  "Negative index call stays outside the selected-function boundary")
        checks.append({"kind": "negative", "expression": expression, "matched": True,
                       "rejection": rejection})
    return {"status": "PASS_EXACT_FOUR_SHAPE_AST_BOUNDARY",
            "allowed_ast_dumps": sorted(EXACT_PRIOR_VALIDATION_INDEX_DUMPS),
            "positive_controls": len(positives), "negative_controls": len(negatives),
            "comparisons": len(checks), "checks": checks, "findings": [],
            "global_index_allowance": False, "expression_evaluations": 0,
            "controller_or_Lean_execution": 0}


def check_function_calls(node):
    for item in ast.walk(node):
        if isinstance(item, (ast.Import, ast.ImportFrom, ast.ClassDef,
                             ast.AsyncFunctionDef, ast.Await)):
            raise RuntimeError("No imports, classes or async work inside selected functions")
        if isinstance(item, ast.Call):
            if isinstance(item.func, ast.Name):
                assertion(item.func.id in ALLOWED_NAME_CALLS,
                          "Unapproved selected-function call: " + item.func.id)
            elif isinstance(item.func, ast.Attribute):
                assertion(item.func.attr in ALLOWED_METHODS or exact_prior_validation_index_call(item),
                          "Unapproved selected-function method: " + item.func.attr)
            else:
                raise RuntimeError("Unapproved indirect selected-function call")
        if isinstance(item, ast.Attribute):
            assertion(not item.attr.startswith("__"), "No dunder attribute access")

def function_segment(text, node):
    value = ast.get_source_segment(text, node)
    assertion(value is not None, "Complete exact function source segment")
    return value

def compare_nested(left, right, path=()):
    if type(left) is not type(right):
        return [list(path)]
    if isinstance(left, dict):
        if set(left) != set(right):
            return [list(path)]
        out = []
        for key in left:
            out.extend(compare_nested(left[key], right[key], path + (key,)))
        return out
    if isinstance(left, list):
        if len(left) != len(right):
            return [list(path)]
        out = []
        for index, (a, b) in enumerate(zip(left, right)):
            out.extend(compare_nested(a, b, path + (index,)))
        return out
    return [] if left == right else [list(path)]

def execute_case(case, paths, catalog):
    controller_bytes = pinned(paths[case["controller"]["git_blob"]].read_bytes(),
                              case["controller"], "case controller")
    manifest_bytes = pinned(paths[case["manifest"]["git_blob"]].read_bytes(),
                            case["manifest"], "case manifest")
    text = controller_bytes.decode("utf-8", errors="strict")
    tree = ast.parse(text, filename=case["controller"]["git_blob"], mode="exec")
    selected = {}
    constants = {}
    for node in tree.body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1:
            target = node.targets[0]
            if isinstance(target, ast.Name) and target.id in CONSTANTS:
                assertion(target.id not in constants, "One selected constant assignment")
                constants[target.id] = literal_metadata(node.value, constants)
        if isinstance(node, ast.FunctionDef) and node.name in FUNCTIONS:
            assertion(node.name not in selected, "One exact selected function definition")
            assertion(not node.decorator_list and not node.args.defaults
                      and not node.args.kw_defaults, "No selected function decorators/defaults")
            check_function_calls(node)
            selected[node.name] = node
    assertion(set(constants) == set(CONSTANTS), "Every required literal controller constant")
    assertion(set(selected) == set(FUNCTIONS), "Every exact data-validation helper")
    assertion(constants["MANIFEST_PIN"] == case["manifest"],
              "Controller literal manifest pin equals case manifest")
    manifest = json.loads(manifest_bytes)
    assertion(manifest["counts"] == case["expected_counts"],
              "Pinned case retains exact expected counts")
    assertion(constants["CURRENT_CONSUMED_COUNT"] == case["expected_consumed_count"],
              "Pinned case retains actual exclusion count")
    assertion(case["controller"]["git_blob"] != case["manifest"]["git_blob"],
              "Controller and manifest have distinct identities")

    validate_node = selected["validate_inputs"]
    predicate_sites = {}
    for node in ast.walk(validate_node):
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "require":
            assertion(len(node.args) == 2 and not node.keywords, "Exact two-argument require")
            condition = function_segment(text, node.args[0]).encode("utf-8")
            label = function_segment(text, node.args[1])
            predicate_sites[node.lineno] = {
                "line": node.lineno, "end_line": node.end_lineno,
                "condition_sha256": hashlib.sha256(condition).hexdigest(),
                "label_expression": label, "evaluations": 0, "passed": 0, "failed": 0,
            }

    segments = {name: identity(function_segment(text, selected[name]).encode("utf-8"))
                for name in FUNCTIONS}
    checks = []
    blob_calls = []
    network_attempts = []
    module = ast.Module(body=[selected[name] for name in FUNCTIONS], type_ignores=[])
    ast.fix_missing_locations(module)

    with tempfile.TemporaryDirectory(prefix="p196-validate-inputs-data-only-") as tmp:
        folder = Path(tmp)
        out = folder / "output"
        inputs = folder / "unused-network-cache"
        out.mkdir()
        inputs.mkdir()
        env = {
            "__builtins__": {name: getattr(builtins, name) for name in BUILTINS},
            "base64": base64, "hashlib": hashlib, "json": json, "os": os, "re": re,
            "BLOB_CACHE": dict(paths), "OUT": out, "INPUTS": inputs,
            "CURRENT_MANIFEST": None,
        }
        env.update(constants)

        def api_json_unavailable(*args, **kwargs):
            network_attempts.append({"args": list(args)})
            raise RuntimeError("OFFLINE_ONLY_IMMUTABLE_BLOB_CACHE_MISS")

        env["api_json"] = api_json_unavailable
        exec(compile(module, filename=case["controller"]["git_blob"], mode="exec"), env)
        original_require = env["require"]
        original_get_blob = env["get_blob"]

        def recorded_require(value, message):
            caller = sys._getframe(1)
            function_name = caller.f_code.co_name
            line = caller.f_lineno
            passed = bool(value)
            checks.append({"function": function_name, "line": line,
                           "message": message, "passed": passed})
            if function_name == "validate_inputs":
                matching_sites = [site for site in predicate_sites.values()
                                  if site["line"] <= line <= site["end_line"]]
                assertion(len(matching_sites) == 1, "Every actual predicate has one exact AST site")
                site = matching_sites[0]
                site["evaluations"] += 1
                site["passed" if passed else "failed"] += 1
            return original_require(value, message)

        def recorded_get_blob(pin):
            assertion(isinstance(pin, dict), "get_blob receives its exact pin dictionary")
            key = pin.get("git_blob")
            blob_calls.append({k: pin.get(k) for k in ("git_blob", "bytes", "sha256")})
            assertion(key in catalog, "Unlisted immutable document requested: " + str(key))
            assertion(all(pin.get(k) == catalog[key]["pin"][k]
                          for k in ("git_blob", "bytes", "sha256")),
                      "Requested document matches all catalog identity fields")
            return original_get_blob(pin)

        env["require"] = recorded_require
        env["get_blob"] = recorded_get_blob
        assertion(all(name not in env for name in FORBIDDEN_ENTRIES),
                  "Native, compiler, provider, publication and original-endpoint functions absent")
        for helper in ("get_blob", "require"):
            assertion(helper in env, "Exact helper delegate installed")

        returned = None
        exception = None
        try:
            returned = env["validate_inputs"]()
        except Exception as error:
            exception = {
                "type": type(error).__name__, "message": str(error),
                "traceback": traceback.format_exc(),
            }

        artifacts = []
        inputs_verified = None
        for path in sorted(out.iterdir()):
            assertion(path.is_file() and path.name in ("MANIFEST.json", "INPUTS_VERIFIED.json"),
                      "Only exact original validate_inputs data outputs")
            raw = path.read_bytes()
            artifacts.append({"path": path.name, "pin": identity(raw)})
            if path.name == "INPUTS_VERIFIED.json":
                inputs_verified = json.loads(raw)
            if path.name == "MANIFEST.json":
                assertion(raw == manifest_bytes, "Exact pinned manifest written by original function")

        outcome = "RETURNED" if exception is None else "RAISED"
        expected = case["expected"]
        matches = False
        failure_details = []
        if expected["outcome"] == "RAISED":
            matches = exception is not None and exception["type"] == expected["type"] \
                and exception["message"] == expected["message"]
            if not matches:
                failure_details.append("Original failure was not reproduced exactly")
            if env["CURRENT_MANIFEST"] is not None or returned is not None or artifacts:
                matches = False
                failure_details.append("Original failure unexpectedly reached final validation outputs")
        else:
            matches = exception is None
            if matches:
                assertion(isinstance(returned, tuple) and len(returned) == 2,
                          "Complete exact validator returned its pair")
                returned_manifest, providers = returned
                assertion(returned_manifest == manifest == env["CURRENT_MANIFEST"],
                          "Complete function assigned and returned exact manifest")
                assertion(isinstance(providers, list)
                          and len(providers) == case["expected_counts"]["copied_providers"],
                          "Complete function returned exact qualified provider cardinality")
                assertion(sum(p["object"]["bytes"] for p in providers)
                          == case["expected_counts"]["copied_object_bytes"],
                          "Complete function returned exact existing-object byte sum")
                assertion(inputs_verified is not None
                          and inputs_verified["manifest"] == case["manifest"]
                          and len(inputs_verified["verified"]) == case["expected_counts"]["new_sources"],
                          "All frozen source/driver/API/peer data checks reached original final output")
                missing = [site["line"] for site in predicate_sites.values()
                           if site["evaluations"] == 0]
                if missing:
                    matches = False
                    failure_details.append("Some exact require sites were not evaluated: " + str(missing))
            else:
                failure_details.append("Corrected full validation did not return")
        if network_attempts:
            matches = False
            failure_details.append("Unexpected cache miss attempted the unavailable API adapter")
        failing_checks = [row for row in checks if not row["passed"]]
        if expected["outcome"] == "RETURNED" and failing_checks:
            matches = False
            failure_details.append("Corrected execution contains failed exact require calls")
        counts = collections.Counter(row["function"] for row in checks)
        unique_blobs = {}
        for pin in blob_calls:
            unique_blobs[pin["git_blob"]] = pin
        result = {
            "name": case["name"],
            "controller": case["controller"], "manifest": case["manifest"],
            "controller_constants": constants,
            "selected_exact_functions": segments,
            "actual_outcome": outcome, "expected": expected, "matches_expected": matches,
            "exception": exception,
            "require_evaluations": len(checks),
            "require_evaluations_by_exact_function": dict(sorted(counts.items())),
            "require_failures": failing_checks,
            "require_sequence_sha256": hashlib.sha256(
                json.dumps(checks, ensure_ascii=False, separators=(",", ":")).encode("utf-8")).hexdigest(),
            "validate_inputs_predicate_sites": list(sorted(predicate_sites.values(), key=lambda r: r["line"])),
            "validate_inputs_distinct_require_sites": len(predicate_sites),
            "validate_inputs_unvisited_require_sites": [
                r["line"] for r in predicate_sites.values() if r["evaluations"] == 0],
            "get_blob_calls": len(blob_calls),
            "whole_local_documents_requested": list(unique_blobs.values()),
            "api_adapter_attempts": network_attempts,
            "data_output_artifacts": artifacts,
            "inputs_verified": inputs_verified,
            "failure_details": failure_details,
            "scope": {
                "extracted_validate_inputs_invocations": 1,
                "whole_controller_module_execution": 0,
                "controller_main_invocations": 0,
                "runtime_installs": 0, "provider_restores": 0,
                "source_compiler_invocations": 0, "imported_type_compiler_invocations": 0,
                "original_endpoint_requests": 0, "observer_invocations": 0,
                "adopter_invocations": 0, "publisher_invocations": 0,
                "source_and_driver_documents_read_only": True,
                "all_blob_access_via_preloaded_pinned_cache": not network_attempts,
            },
        }
        return result, text, selected, manifest

def main():
    assertion(len(sys.argv) == 4,
              "usage: ValidateInputsOnly.py INPUT.json DOCUMENT_DIRECTORY OUTPUT.json")
    input_path, document_dir, output_path = map(Path, sys.argv[1:])
    input_raw = input_path.read_bytes()
    spec = json.loads(input_raw)
    assertion(spec["schema"] == SCHEMA, "Exact data-only evaluation input schema")
    assertion(spec["mode"] == "EXACT_FUNCTION_OFFLINE_PINNED_DATA_ONLY", "Explicit data-only mode")
    catalog = {}
    paths = {}
    verified = []
    for row in spec["documents"]:
        pin = row["pin"]
        key = pin["git_blob"]
        assertion(re.fullmatch("[0-9a-f]{40}", key) is not None, "Exact local blob filename")
        assertion(key not in catalog, "No duplicate input document")
        path = document_dir / key
        raw = pinned(path.read_bytes(), pin, "document " + key)
        catalog[key] = row
        paths[key] = path
        verified.append({"pin": identity(raw), "roles": row["roles"]})
    assertion(len(catalog) == spec["document_count"], "Exact document catalog cardinality")
    assertion(sum(row["pin"]["bytes"] for row in verified) == spec["document_bytes"],
              "Exact whole-document catalog byte count")

    exact_index_guard = verify_exact_prior_validation_index_guard()
    results = []
    run_material = {}
    for case in spec["cases"]:
        case_result, text, selected, manifest = execute_case(case, paths, catalog)
        results.append(case_result)
        run_material[case["name"]] = (text, selected, manifest)

    relations = []
    for rule in spec.get("relations", []):
        left = run_material[rule["before"]]
        right = run_material[rule["after"]]
        if rule["kind"] == "EXACT_FUNCTION_BODY_UNCHANGED":
            name = rule["function"]
            a = function_segment(left[0], left[1][name])
            b = function_segment(right[0], right[1][name])
            matched = a == b
            detail = {"before": identity(a.encode("utf-8")), "after": identity(b.encode("utf-8"))}
        elif rule["kind"] == "EXACT_MANIFEST_CHANGED_PATHS":
            got = compare_nested(left[2], right[2])
            matched = sorted(json.dumps(p) for p in got) == sorted(
                json.dumps(p) for p in rule["paths"])
            detail = {"actual_paths": got}
        elif rule["kind"] == "EXACT_FUNCTION_BODY_WITH_BOUNDED_ROUTING_AND_HISTORY":
            name = rule["function"]
            a = function_segment(left[0], left[1][name])
            b = function_segment(right[0], right[1][name])
            for replacement in rule["routing"]:
                a = re.sub(re.escape(replacement["before"]) + r"(?![0-9])",
                           replacement["after"], a)
            block_pin = rule["history_block"]
            block = pinned(paths[block_pin["git_blob"]].read_bytes(),
                           block_pin, "exact inserted zero-entry history").decode("utf-8")
            marker = rule["anchor"]
            assertion(a.count(marker) == 1, "One exact complete history insertion anchor")
            reconstructed = a.replace(marker, block + marker)
            matched = reconstructed == b
            detail = {"reconstructed": identity(reconstructed.encode("utf-8")),
                      "actual": identity(b.encode("utf-8")),
                      "history_block": block_pin}
        elif rule["kind"] == "SAME_FROZEN_MATHEMATICAL_SUBJECTS":
            keys = ("build_order", "public_type_audits_by_module", "counts", "limits",
                    "runtime", "current_consumption", "current_parent_qualification")
            matched = all(left[2][key] == right[2][key] for key in keys)
            detail = {"exact_manifest_fields": list(keys)}
        else:
            raise RuntimeError("Unknown explicit case relation")
        relations.append({"rule": rule, "matched": matched, "detail": detail})

    findings = []
    for row in results:
        if not row["matches_expected"]:
            findings.append({"case": row["name"], "details": row["failure_details"],
                             "exception": row["exception"]})
    for row in relations:
        if not row["matched"]:
            findings.append({"relation": row["rule"], "detail": row["detail"]})
    output = {
        "schema": "P196_COMPLETE_VALIDATE_INPUTS_DATA_ONLY_RESULT_V1",
        "status": "PASS_COMPLETE_PINNED_VALIDATION"
                  if not findings else "INVALID_FULL_VALIDATION_EVIDENCE",
        "input": identity(input_raw), "python_version": sys.version,
        "documents_whole_read": len(verified),
        "document_bytes": sum(row["pin"]["bytes"] for row in verified),
        "whole_document_readback": verified,
        "cases": results, "relations": relations, "findings": findings,
        "exact_prior_validation_index_guard": exact_index_guard,
        "execution": {
            "data_only_checker_invocations": 1,
            "extracted_validate_inputs_invocations": len(results),
            "whole_controller_module_execution": 0, "controller_main_invocations": 0,
            "runtime_installs": 0, "provider_restores": 0,
            "source_compiler_invocations": 0, "imported_type_compiler_invocations": 0,
            "original_endpoint_requests": 0, "observer_invocations": 0,
            "adopter_invocations": 0, "publisher_invocations": 0,
        },
    }
    raw = (json.dumps(output, ensure_ascii=False, indent=2) + "\n").encode("utf-8")
    output_path.write_bytes(raw)
    print(json.dumps({"status": output["status"], "result": identity(raw),
                      "cases": len(results), "findings": len(findings)}, sort_keys=True))
    return 0 if not findings else 1

if __name__ == "__main__":
    raise SystemExit(main())

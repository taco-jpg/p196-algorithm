#!/usr/bin/env python3
"""Pure metadata fixture. No controller main, native process, network or source claim.
Input run/creation values are synthetic. Execution is not claimed by the author.
"""
import ast
import copy
import hashlib
import json
from pathlib import Path
import re
import sys

EXPECTED_INPUT = {"bytes":1111684,"sha256":"7e29230ebfa271496c46e0689b5695ed6debfc2bd5c5070db4adfcad80fafe02","git_blob":"785eb02a426beeb85bbc1a741b556c4ed7c38b17"}
raw = Path(sys.argv[1] if len(sys.argv) > 1 else "PYTHON_FIXTURE_INPUT.json").read_bytes()
def identity(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}
assert identity(raw) == EXPECTED_INPUT
data = json.loads(raw)
assert data["fixture_only"] is True
assert identity(data["controller"]["full_text"].encode()) == data["controller"]["identity"]
tree = ast.parse(data["controller"]["full_text"], filename="selected-controller-parse-only.py")
names = ("ident", "checked", "module_path", "build_imported_audit", "direct_dependency_plan",
         "root_binding_expected", "root_file_creation_authority", "audit_output")
nodes = {node.name: node for node in tree.body if isinstance(node, ast.FunctionDef)}
assert all(name in nodes for name in names)
namespace = {"hashlib": hashlib, "json": json, "re": re, "Path": Path}
for name in names:
    node = ast.Module(body=[nodes[name]], type_ignores=[])
    exec(compile(node, "isolated-pure-function.py", "exec"), namespace)
exec(compile(data["source_loop"]["full_text"], "exact-source-loop.py", "exec"), namespace)
class ManifestBytes:
    def read_bytes(self):
        return data["manifest_utf8"].encode()
namespace.update(data["runtime_fixture"])
namespace["TARGET_SOURCES"] = tuple(namespace["TARGET_SOURCES"])
namespace["EXCLUDED_PRIOR_SOURCES"] = tuple(namespace["EXCLUDED_PRIOR_SOURCES"])
namespace["MANIFEST_PATH"] = ManifestBytes()
namespace["M"] = data["manifest"]
namespace["CONTEXT"] = Path("/SYNTHETIC_FIXTURE_NO_FILES_CREATED")
namespace["PROVIDERS"] = data["providers"]
namespace["TARGET_SPECS"] = data["source_specs"]
namespace["SOURCE_BYTES"] = {}
namespace["CATALOG"] = copy.deepcopy(data["source_catalog"])
namespace["TARGETS"] = namespace["CATALOG"]["sources"]
providers = data["providers"]["accepted_pairs"] + data["providers"]["compiled_proof_providers"]
modules = {p["module"] for p in providers}
assert len(modules) == 13
results = []
def check(condition, label):
    if not condition:
        raise AssertionError(label)
    results.append({"label": label, "passed": True})
def rejects(label, operation):
    try:
        operation()
    except (RuntimeError, AssertionError, KeyError, TypeError, ValueError):
        results.append({"label": label, "rejected": True})
        return
    raise AssertionError("Mutation accepted: " + label)

targets = namespace["fixture_source_loop"](modules, providers, {"synthetic_fixture_only": set()})
check(len(targets) == 3, "literal source-loop cardinality")
for i, target in enumerate(targets):
    driver = namespace["build_imported_audit"](target)
    check(driver == data["source_catalog"]["sources"][i]["imported_audit_source_utf8"], "complete driver " + str(i + 1))
    check(len(target["imported_type_bindings"]) == (63, 42, 60)[i], "full type count " + str(i + 1))
    check(target["audits"] == [] and target["imported_audits"] == [], "zero axiom counts " + str(i + 1))
    actual = namespace["root_binding_expected"](target)
    check(actual == data["expected_bindings"][i], "Python binding equals JS renderer " + str(i + 1))
    check(len(actual) == 31, "actual Python binding cardinality " + str(i + 1))
    check(type(actual["run_id"]) is str and type(actual["run_attempt"]) is int, "actual Python binding scalar types " + str(i + 1))

commits = {"/commits/" + c["sha"]: c for c in data["creation_commits"]}
api_calls = []
def synthetic_api(path, timeout=15):
    api_calls.append(path)
    if path not in commits:
        raise AssertionError("Fixture attempted an unlisted API path")
    return commits[path]
namespace["api"] = synthetic_api
namespace["LIVE_ANCHOR_BODY"] = data["raw_admission"]
for i, target in enumerate(targets):
    binding_raw = (json.dumps(data["expected_bindings"][i], ensure_ascii=False, indent=2) + "\n").encode()
    authority = namespace["root_file_creation_authority"](target, identity(binding_raw))
    check(authority["commit"] == data["creation_commits"][i]["sha"], "exact synthetic creation authority " + str(i + 1))
check(len(data["admission"]) == 7 and len(data["admission"]["entries"]) == 3, "seven-field three-entry admission")
check(len(api_calls) == 3, "three synthetic commit lookups; no network")

for i in range(3):
    target = copy.deepcopy(targets[i])
    target["imported_audit_source_utf8"] += "\n"
    rejects("wrong complete driver " + str(i + 1), lambda t=target: namespace["build_imported_audit"](t))
    target = copy.deepcopy(targets[i])
    target["imported_type_bindings"][0]["qualified_name"] += "Wrong"
    rejects("wrong full type name " + str(i + 1), lambda t=target: namespace["build_imported_audit"](t))
    target = copy.deepcopy(targets[i])
    target["source_identity"] = data["source_specs"][(i + 1) % 3]["source"]
    rejects("wrong source-driver pairing " + str(i + 1), lambda t=target: namespace["build_imported_audit"](t))

original_catalog = data["source_catalog"]
def source_mutation(mutator):
    cat = copy.deepcopy(original_catalog)
    mutator(cat)
    namespace["CATALOG"] = cat
    namespace["TARGETS"] = cat["sources"]
    namespace["SOURCE_BYTES"] = {}
    return namespace["fixture_source_loop"](modules, providers, {"synthetic_fixture_only": set()})
rejects("extra diagnostic", lambda: source_mutation(lambda c: c["sources"][0].update(full_source_utf8=c["sources"][0]["full_source_utf8"] + "\n#check Nat\n")))
rejects("extra diagnostic metadata", lambda: source_mutation(lambda c: c["sources"][0]["literal_diagnostic_directives"].append("#check Nat")))
rejects("borrowed aggregate audit", lambda: source_mutation(lambda c: c["sources"][0].update(expected_audit_count=22)))
rejects("missing dependency edge", lambda: source_mutation(lambda c: c["selected_target_dependencies"].pop()))
rejects("wrong type vector", lambda: source_mutation(lambda c: c.update(imported_full_type_vector=[60,60,60])))
namespace["TARGETS"] = targets
namespace["CATALOG"] = copy.deepcopy(original_catalog)
def admission_mutation(mutator):
    block = copy.deepcopy(data["admission"])
    mutator(block)
    namespace["LIVE_ANCHOR_BODY"] = namespace["ROOT_ADMISSION_BEGIN"] + "\n" + json.dumps(block) + "\n" + namespace["ROOT_ADMISSION_END"]
    binding_raw = (json.dumps(data["expected_bindings"][0], ensure_ascii=False, indent=2) + "\n").encode()
    return namespace["root_file_creation_authority"](targets[0], identity(binding_raw))
rejects("admission run id number", lambda: admission_mutation(lambda b: b.update(run_id=int(b["run_id"]))))
rejects("admission attempt boolean", lambda: admission_mutation(lambda b: b.update(run_attempt=True)))
rejects("admission extra key", lambda: admission_mutation(lambda b: b.update(extra=True)))
rejects("admission extra entry", lambda: admission_mutation(lambda b: b["entries"].append(b["entries"][0])))
rejects("admission duplicate source", lambda: admission_mutation(lambda b: b["entries"].__setitem__(1,b["entries"][0])))
rejects("admission wrong source", lambda: admission_mutation(lambda b: b["entries"][0].update(source_git_blob="f"*40)))
namespace["LIVE_ANCHOR_BODY"] = namespace["ROOT_ADMISSION_BEGIN"] + data["raw_admission"] + namespace["ROOT_ADMISSION_END"]
rejects("double-wrapped admission", lambda: namespace["root_file_creation_authority"](targets[0], identity(b"synthetic")))

report = {"schema": "B581_H10_PREFIX_THREE_PYTHON_FIXTURE_RESULT_V1", "fixture_only": True,
          "controller_main_executed": False, "native_processes": 0, "network_requests": 0,
          "source_claims": 0, "checks": results, "count": len(results)}
print(json.dumps(report, ensure_ascii=False, indent=2))

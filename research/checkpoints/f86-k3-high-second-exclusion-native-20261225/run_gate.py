#!/usr/bin/env python3
"""Inactive242 gate: original212, Scalar1, Future27 and originalIncoming2 stay distinct."""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import resource
import shutil
import signal
import stat
import subprocess
import sys
import time

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED_BINDINGS = ("original74Joint16", "original17Head3", "original10Prior2_9", "StrongEntry185")
EXPECTED_COUNTS = (4, 1)
TOOLCHAIN = "leanprover/lean4:v4.19.0"
MEMORY_BYTES, WALL_SECONDS, STACK_BYTES = 8 * 1024**3, 1200, 64 * 1024**2


def digest(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def sha(value):
    if not isinstance(value, str) or re.fullmatch(r"[0-9a-f]{64}", value) is None:
        raise RuntimeError("Missing exact SHA256 binding")
    return value


def rel(value):
    if not isinstance(value, str):
        raise RuntimeError("Expected relative path")
    p = PurePosixPath(value)
    if p.is_absolute() or ".." in p.parts or "\\" in value or str(p) != value:
        raise RuntimeError("Unsafe/noncanonical relative path: " + value)
    return Path(*p.parts)


def module_path(module, suffix):
    if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)+", module) is None:
        raise RuntimeError("Invalid module identifier")
    return rel(module.replace(".", "/") + suffix)


def regular(path):
    path = Path(path)
    return path.is_file() and not path.is_symlink() and path.resolve(strict=True) == path


def check_file(root, spec):
    path = root / rel(spec["file"])
    if not regular(path) or digest(path) != sha(spec["sha256"]):
        raise RuntimeError("Frozen evidence/input mismatch: " + str(path))
    return path


def project(module):
    return module.startswith(("P196.", "P196Research13."))


def imports(source):
    clean, depth, i = [], 0, 0
    while i < len(source):
        pair = source[i:i+2]
        if depth:
            if pair == "/-":
                depth += 1
                i += 2
            elif pair == "-/":
                depth -= 1
                i += 2
            else:
                if source[i] == "\n":
                    clean.append("\n")
                i += 1
        elif pair == "/-":
            depth = 1
            i += 2
        elif pair == "--":
            end = source.find("\n", i)
            i = len(source) if end == -1 else end
        else:
            clean.append(source[i])
            i += 1
    result = []
    for line in "".join(clean).splitlines():
        line = line.strip()
        if not line or line == "prelude":
            continue
        match = re.match(r"^import\s+(.+)$", line)
        if match is None:
            break
        for name in match.group(1).split():
            if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", name) is None:
                raise RuntimeError("Unsupported header import syntax")
            if not (project(name) or name in ("Init", "Std", "Lean")
                    or name.startswith(("Init.", "Std.", "Lean."))):
                raise RuntimeError("Unbound import namespace: " + name)
            result.append(name)
    return result


def limits():
    os.setsid()
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY_BYTES,) * 2)
    resource.setrlimit(resource.RLIMIT_CPU, (WALL_SECONDS,) * 2)
    resource.setrlimit(resource.RLIMIT_STACK, (STACK_BYTES,) * 2)


def parse_axioms(text, target):
    result = {}
    for name in target["endpoints"]:
        aliases = {name, target["audit_print_names"][name]}
        alternatives = "|".join(re.escape("'" + n + "'") for n in sorted(aliases))
        pattern = r"(?:" + alternatives + r") (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
        hits = list(re.finditer(pattern, text))
        if len(hits) != 1:
            raise RuntimeError("Expected exactly one actual axiom report: " + name)
        axioms = [a.strip() for a in (hits[0].group(1) or "").split(",") if a.strip()]
        if set(axioms) - ALLOWED_AXIOMS:
            raise RuntimeError("Forbidden axioms: " + name + " " + repr(axioms))
        result[name] = axioms
    reports = re.findall(r"'[^']+' (?:depends on axioms: \[[^\]]*\]|does not depend on any axioms)", text)
    if len(reports) != len(target["endpoints"]):
        raise RuntimeError("Unexpected/duplicate audit axiom report")
    return result


EXACT_TARGETS = (
    ("P196.Direct196Nongrowth.K3NotNineHighSecondAncestry",
     "6b7a9a7aebeb092d11a2ec346bc62fa4a406610a8a0fdb9b906bfb64e4329d0b",
     "1b1fbe5ff56cccdef1f0086aa335f3efab914684000c92b38282e74237afe7d5"),
    ("P196.Direct196Nongrowth.K3NotNineHighSecondExclusion",
     "fe9660fd494099c874afa4014f4b939e8202d1e98f5ba7449ad060e382ae72be",
     "8df228b0deddf8896d38cef9ee1f157a15a2eece5753d8527b65e1fa93b9d1c2"),
)



def preflight(packet, pins):
    if pins.get("schema") != 1 or pins.get("toolchain") != TOOLCHAIN:
        raise RuntimeError("Gate schema/toolchain mismatch")
    if pins.get("context_conflicts") != []:
        raise RuntimeError("Unresolved same-source/different-object import contexts")
    targets = pins["targets"]
    exact = tuple((t["module"], t["source_sha256"], t["audit_sha256"]) for t in targets)
    if exact != EXACT_TARGETS or tuple(len(t["endpoints"]) for t in targets) != EXPECTED_COUNTS:
        raise RuntimeError("Frozen two K3 source/audit pairs changed")
    if len(set(e for t in targets for e in t["endpoints"])) != 5:
        raise RuntimeError("Duplicate endpoint")
    frozen = {}
    needed = {"run_gate.py", "restore_imports.py", pins["closure"]["file"],
              pins["dependency_bindings"]["file"], pins["runtime"]["inventory"]["file"],
              "additional_imports.py", pins["additional_imports"]["file"],
              "EXACT_SOURCE_CLOSURE.json", "INDEPENDENT_SOURCE_REVIEW.json",
              "scalar_import.py", "scalar_original_validator.py", "SCALAR_INPUT.json",
              "future_imports.py", "FUTURE_INPUTS.json", "CURRENT212_INPUT_BINDINGS.json",
              "incoming_imports.py", "trace_boundary.py", "materialize_originals.py",
              "PREREQUISITE_RESOLUTION.json", "PREREQUISITE_MATERIALIZATION.json",
              "incoming_authority/SOURCE_MANIFEST.json",
              "incoming_authority/INDEPENDENT_INPUT_CONTEXT_REVIEW.json"}
    needed.update(t[k] for t in targets for k in ("source_file", "audit_file"))
    if not needed.issubset(pins["files"]):
        raise RuntimeError("Missing exact input pins")
    for name, expected in pins["files"].items():
        path = check_file(packet, {"file": name, "sha256": expected})
        frozen[str(path)] = expected
    if Path(__file__).resolve() != packet / "run_gate.py":
        raise RuntimeError("Controller is outside frozen packet")
    if pins.get("limits") != {"memory_bytes": MEMORY_BYTES, "cpu_seconds": WALL_SECONDS,
                              "wall_seconds": WALL_SECONDS, "cpus": 1, "stack_bytes": STACK_BYTES}:
        raise RuntimeError("Original per-process resource limits differ")
    if pins.get("new_scope") != {"accepted_inputs": 242, "new_modules": 2, "new_endpoints": 5, "native_stages": 6}:
        raise RuntimeError("Exact HighSecond242 two-target/five-endpoint scope differs")
    from scalar_import import preflight_scalar_requirement
    preflight_scalar_requirement(packet, pins)
    from future_imports import require_resolution
    require_resolution(packet, pins)
    check_file(packet, pins["closure"])
    check_file(packet, pins["runtime"]["inventory"])
    bindings = json.loads(check_file(packet, pins["dependency_bindings"]).read_text())
    if bindings.get("status") != "original_acceptances_bound":
        raise RuntimeError("Original dependency acceptances remain unbound")
    compatibility = bindings.get("context_compatibility", {})
    if (compatibility.get("status") != "accepted_same_object_context"
            or compatibility.get("unresolved_conflicts") != []
            or not compatibility.get("records")):
        raise RuntimeError("Exact merged-object compatibility evidence remains unbound")
    if set(bindings["groups"]) != set(REQUIRED_BINDINGS):
        raise RuntimeError("Missing required original acceptance/closure group")
    for name, group in bindings["groups"].items():
        if group.get("status") != "accepted" or group.get("scope") != "original_acceptance":
            raise RuntimeError("Original acceptance pending: " + name)
        if not group.get("modules"):
            raise RuntimeError("Unbound original group module set: " + name)
        for key in ("original_receipt", "independent_review"):
            rel(group[key]["file"])
            sha(group[key]["sha256"])
    for target in targets:
        source = check_file(packet, {"file": target["source_file"], "sha256": target["source_sha256"]})
        audit = check_file(packet, {"file": target["audit_file"], "sha256": target["audit_sha256"]})
        frozen[str(source)] = target["source_sha256"]
        frozen[str(audit)] = target["audit_sha256"]
        if imports(source.read_text()) != target["source_imports"]:
            raise RuntimeError("Original source imports changed")
        if imports(audit.read_text()) != target["audit_imports"]:
            raise RuntimeError("Original audit imports changed")
        actual = re.findall(r"(?m)^#print axioms\s+(\S+)\s*$", audit.read_text())
        if actual != [target["audit_print_names"][n] for n in target["endpoints"]]:
            raise RuntimeError("Original audit report order changed")
    return targets, bindings, frozen


COMPATIBILITY_SELECTION = [
    {
        "module": "P196.Foundations.LychrelDigitSums",
        "imports": [
            "Std"
        ],
        "source_sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
        "object_sha256": "a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4"
    },
    {
        "module": "P196.Agent1PeriodicEighteenReturn.RunAncestry",
        "imports": [
            "P196.Foundations.LychrelDigitSums"
        ],
        "source_sha256": "d3728fa7a54007de9d698a5810fb4e5275215f438595c6510e2bbaab50eb7781",
        "object_sha256": "172e717a0ebb6af04ff14634b727a95867a9973236606f6b6bdc4ea2ff291cf2"
    },
    {
        "module": "P196.Drafts.Agent106RunBirths.ModuleAttempt01",
        "imports": [
            "P196.Foundations.LychrelDigitSums"
        ],
        "source_sha256": "f0f7adfd4e878206d62e5fc9b821ca2dd63003e5a45a46ac953560d4693f43c9",
        "object_sha256": "66b9b51e03fe56756f0c87e12754f9bf19722be2e85e71263c59f91b89119ddf"
    },
    {
        "module": "P196.Drafts.Agent106RunBirths.OverflowBirths",
        "imports": [
            "P196.Foundations.LychrelDigitSums"
        ],
        "source_sha256": "3b58692a71b0ab3e7ae32dac6cb255f994c5fd2a70435a38a876007f0c4f4709",
        "object_sha256": "af4493ef576ed0a40ab7bad99da4bb8a0353cf2009cc2d873252512c5a05007a"
    },
    {
        "module": "P196.Direct196Nongrowth.IncomingNineEighteen",
        "imports": [
            "P196.Agent1PeriodicEighteenReturn.RunAncestry",
            "P196.Drafts.Agent106RunBirths.ModuleAttempt01",
            "P196.Drafts.Agent106RunBirths.OverflowBirths"
        ],
        "source_sha256": "f630e981a86b753d4c63f2e2cee2651f5472fa9b4f6cd26005d431beaa9f17ac",
        "object_sha256": "63bbc8a21eef858f5f55dcc017794912eeafc7a0142be25876551f3b6659417c"
    },
    {
        "module": "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction",
        "imports": [
            "P196.Foundations.LychrelDigitSums"
        ],
        "source_sha256": "16c980f7c35972080a9e03e614b763f89082cf1f0da95492be0f5573ef62b1da",
        "object_sha256": "d9d0de75de2312341174a403f67b2deedf7396f688b79fc5636dae7a69484e92"
    },
    {
        "module": "P196.Actual196NongrowthAdjacency.OneNineGrowthHead",
        "imports": [
            "P196.Direct196Nongrowth.IncomingNineEighteen",
            "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"
        ],
        "source_sha256": "779b8647ff2cae2cc0f3ff95590524c04b53c11a3d3f97d555875fdd40376f50",
        "object_sha256": "e07fcfc2668d1ea63c10ff50355871d0376c4ab918d6c72babf8175f86d89efc"
    }
]

COMPATIBILITY_TARGETS = (
    "P196.Direct196Nongrowth.IncomingNineEighteen",
    "P196.Actual196NongrowthAdjacency.OneNineGrowthHead",
)
COMPATIBILITY_CHECKER = (
    "/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"
)
COMPATIBILITY_STRONG_CONTEXT_SHA = "29dc455c8341313f3fa80a3c5bfc40e99d1fb993b656ca0883991663d933ca87"
COMPATIBILITY_RUNTIME_MANIFEST_SHA = "7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"
COMPATIBILITY_RUNTIME_RECORDS_SHA = "8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"
FINAL_ACCEPTED_IMPORT_COUNT = 207


def compatibility_need(condition, message):
    if not condition:
        raise RuntimeError("Accepted compatibility binding: " + message)


def compatibility_json(path):
    def unique_pairs(items):
        result = {}
        for key, value in items:
            compatibility_need(key not in result, "duplicate JSON key " + key)
            result[key] = value
        return result
    result = json.loads(path.read_text(), object_pairs_hook=unique_pairs)
    compatibility_need(isinstance(result, dict), "receipt/review must be JSON objects")
    return result


def compatibility_count(value, expected):
    return type(value) is int and value == expected


def compatibility_state(state, parents=None):
    need = compatibility_need
    need(state.get("status") == "passed"
         and compatibility_count(state.get("accepted_import_count"), 7)
         and compatibility_count(state.get("actual_link_count"), 7)
         and state.get("new_object_hashes") == {}
         and state.get("failures") == [], "original object/source/link guard did not pass")
    restored = state.get("restored_objects", {})
    need(restored.get("status") == "passed"
         and compatibility_count(restored.get("object_count"), 7)
         and set(restored) == {"status", "object_count"},
         "original immutable-object inventory guard differs")
    runtime = state.get("runtime", {})
    need(runtime.get("status") == "passed"
         and runtime.get("manifest_sha256") == COMPATIBILITY_RUNTIME_MANIFEST_SHA
         and compatibility_count(runtime.get("declared_records"), 5145)
         and compatibility_count(runtime.get("actual_entries"), 5151)
         and compatibility_count(runtime.get("declared_regular_files"), 4672),
         "original complete runtime guard differs")
    need(runtime.get("expected_records_sha256") == COMPATIBILITY_RUNTIME_RECORDS_SHA
         and runtime.get("actual_records_sha256") == COMPATIBILITY_RUNTIME_RECORDS_SHA
         and runtime.get("missing") == runtime.get("extra") == runtime.get("changed") == [],
         "original runtime representation changed")
    actual = runtime.get("hydrator_parent_directories", {})
    need(set(actual) == set(RUNTIME_PARENT_DIRS), "original six parent directories differ")
    for name, row in actual.items():
        need(set(row) == {"path", "type", "mode"} and row["path"] == name
             and row["type"] == "directory" and type(row["mode"]) is int
             and 0 <= row["mode"] <= 0o7777, "original parent-directory representation differs")
    if parents is not None:
        need(actual == parents, "original parent-directory modes changed")
    return actual


def validate_accepted_compatibility(pins, bindings, indexed, snapshot, evidence, frozen):
    """Bind a genuinely accepted original two-replay receipt to the restored Global closure."""
    need = compatibility_need
    binding = bindings["context_compatibility"]
    need(binding.get("status") == "accepted_same_object_context"
         and binding.get("unresolved_conflicts") == [], "context acceptance remains pending")
    need(binding.get("expected_selected_modules") == COMPATIBILITY_SELECTION
         and compatibility_count(binding.get("expected_selected_count"), 7)
         and binding.get("expected_replayed_modules") == list(COMPATIBILITY_TARGETS),
         "reviewed seven-input/two-consumer scope differs")
    need(compatibility_count(binding.get("expected_final_accepted_import_count"), FINAL_ACCEPTED_IMPORT_COUNT)
         and compatibility_count(pins["closure"].get("expected_import_count"), FINAL_ACCEPTED_IMPORT_COUNT)
         and len(indexed) == FINAL_ACCEPTED_IMPORT_COUNT
         and len(snapshot) == FINAL_ACCEPTED_IMPORT_COUNT,
         "the final 207-import closure is not restored")
    need(set(snapshot) == {module_path(n, ".olean").as_posix() for n in indexed},
         "restored snapshot module set differs")
    for module, row in indexed.items():
        need(snapshot[module_path(module, ".olean").as_posix()] == row["object_sha256"],
             "restored full object snapshot differs: " + module)
    receipt_spec = binding.get("acceptance_receipt")
    review_spec = binding.get("independent_review")
    need(isinstance(receipt_spec, dict) and isinstance(review_spec, dict),
         "actual original receipt or independent review is missing")
    record_pins = {(spec["file"], spec["sha256"]) for spec in binding.get("records", [])}
    need((receipt_spec["file"], receipt_spec["sha256"]) in record_pins
         and (review_spec["file"], review_spec["sha256"]) in record_pins,
         "receipt/review are not included in the preserved evidence records")
    receipt_path = check_file(evidence, receipt_spec)
    review_path = check_file(evidence, review_spec)
    frozen[str(receipt_path)] = receipt_spec["sha256"]
    frozen[str(review_path)] = review_spec["sha256"]
    receipt = compatibility_json(receipt_path)
    review = compatibility_json(review_path)
    need(receipt.get("schema") == "p196-r71-two-consumer-context-receipt-v1"
         and receipt.get("status") == "passed" and "failure" not in receipt,
         "the actual original controller did not pass")
    need(review.get("status") == "PASS_ACTUAL_TWO_CONSUMER_COMPATIBILITY"
         and review.get("compatibility_accepted") is True
         and review.get("failure") is None
         and review.get("actual_run_conclusion") == review.get("actual_job_conclusion") == "success",
         "the independent actual-evidence review did not accept")
    need(review.get("run_receipt_sha256") == receipt_spec["sha256"],
         "independent review names a different original receipt")
    commit = receipt.get("source_commit")
    need(isinstance(commit, str) and re.fullmatch(r"[0-9a-f]{40}", commit) is not None
         and review.get("source_commit") == commit, "original source commit differs")
    sha(receipt["gate_pins_sha256"])
    sha(receipt["intake_sha256"])
    sha(review["expected_bindings_sha256"])
    for key in ("actual_run_id", "actual_job_id", "actual_artifact_id"):
        need(type(review.get(key)) is int and review[key] > 0, "missing genuine review run identity")
    need(receipt.get("original_strong_context_sha256") == COMPATIBILITY_STRONG_CONTEXT_SHA,
         "original StrongEntry185 context differs")
    need(receipt.get("runtime") == pins["runtime"]
         and pins["runtime"]["inventory"]["sha256"] == COMPATIBILITY_RUNTIME_MANIFEST_SHA
         and pins["runtime"]["checker_source_commit"] == "e11f65c651edd58d68ba260015d2bfde5102cd7f"
         and pins["runtime"]["checker_binary_sha256"] == "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",
         "original checker/full-runtime identity differs")
    for key in ("old_source_compilations", "new_theorem_credit", "canonical_key_updates"):
        need(compatibility_count(receipt.get(key), 0) and compatibility_count(review.get(key), 0),
             "original scope or credit changed: " + key)
    need(receipt.get("global_three_nine_accepted") is False
         and review.get("global_three_nine_accepted") is False,
         "old compatibility evidence claims new Global acceptance")
    for key in ("native_launch_attempts", "native_processes_started"):
        need(compatibility_count(receipt.get(key), 2) and compatibility_count(review.get(key), 2),
             "original native execution count differs")
    need(compatibility_count(review.get("original_sources_byte_identical"), 7)
         and compatibility_count(review.get("selected_objects_bound"), 7)
         and review.get("all_actual_recorded_postchecks_passed") is True
         and review.get("second_checker_started") is True
         and review.get("old_objects_exported") is False,
         "independent source/object/guard scope differs")
    need(compatibility_count(review.get("native_proof_processes_by_verifier"), 0)
         and compatibility_count(review.get("network_requests_by_verifier"), 0),
         "independent intake executed unreviewed work")
    selected_sources, selected_objects, selected_graph = {}, {}, {}
    for expected in COMPATIBILITY_SELECTION:
        module = expected["module"]
        need(module in indexed, "selected original module is absent: " + module)
        actual = indexed[module]
        relative = module_path(module, ".olean").as_posix()
        need(actual["source_sha256"] == expected["source_sha256"]
             and actual["object_sha256"] == expected["object_sha256"]
             and actual["imports"] == expected["imports"]
             and snapshot[relative] == expected["object_sha256"],
             "selected original differs from restored closure: " + module)
        selected_sources[module] = expected["source_sha256"]
        selected_objects[relative] = expected["object_sha256"]
        selected_graph[module] = [name for name in expected["imports"] if project(name)]
    need(receipt.get("selected_source_hashes") == selected_sources
         and receipt.get("selected_object_hashes") == selected_objects
         and receipt.get("source_graph") == selected_graph,
         "original exact seven source/object/project-import sets differ")
    context = receipt.get("context_compatibility", {})
    need(context.get("status") == "accepted_same_object_context"
         and context.get("selected_objects") == selected_objects
         and context.get("affected_consumers") == list(COMPATIBILITY_TARGETS)
         and context.get("original_keys_relabelled") is False
         and receipt.get("affected_consumers") == list(COMPATIBILITY_TARGETS),
         "original context conclusion or keys differ")
    original_root_text = receipt.get("lean_path")
    need(isinstance(original_root_text, str), "original physical search root is missing")
    original_root = Path(original_root_text)
    need(original_root.is_absolute() and original_root.name == "r71-compatibility-imports"
         and ".." not in original_root.parts and original_root.as_posix() == original_root_text,
         "accepted compatibility must use its physical import root")
    expected_links = {
        relative: {"target": str(original_root / rel(relative)), "object_sha256": digest_value}
        for relative, digest_value in selected_objects.items()
    }
    need(receipt.get("selected_object_links") == expected_links,
         "original controlled link destinations differ")
    stages, reviewed_stages = receipt.get("stages"), review.get("stage_results")
    need(isinstance(stages, list) and len(stages) == 2
         and isinstance(reviewed_stages, list) and len(reviewed_stages) == 2,
         "exactly two original replay stages are required")
    parents = compatibility_state(receipt["before_native"])
    for index, (stage, reviewed, module) in enumerate(zip(stages, reviewed_stages, COMPATIBILITY_TARGETS), 1):
        object_sha = selected_objects[module_path(module, ".olean").as_posix()]
        expected_log = str(index).zfill(2) + "-compatibility-replay.log"
        expected_cwd = str(original_root.parent / "r71-compatibility" / "lean")
        need(stage.get("module") == module
             and stage.get("command") == [COMPATIBILITY_CHECKER, module]
             and stage.get("cwd") == expected_cwd and stage.get("log") == expected_log,
             "original checker argv/order/cwd differs")
        need(stage.get("status") == "passed" and compatibility_count(stage.get("returncode"), 0)
             and stage.get("timeout", False) is False and "launch_error" not in stage,
             "an original checker did not succeed")
        need(stage.get("object_sha256_before") == stage.get("object_sha256_after") == object_sha,
             "an original target object changed")
        seconds = stage.get("seconds")
        need(type(seconds) in (int, float) and 0 <= seconds < float("inf"),
             "original replay timing is invalid")
        log_sha = sha(stage["log_sha256"])
        need(reviewed.get("module") == module and compatibility_count(reviewed.get("returncode"), 0)
             and reviewed.get("object_sha256") == object_sha
             and reviewed.get("log_sha256") == log_sha
             and reviewed.get("seconds") == seconds
             and type(reviewed.get("log_bytes")) is int and reviewed["log_bytes"] >= 0,
             "independent original-stage/log binding differs")
        parents = compatibility_state(stage["postcheck"], parents)
    compatibility_state(receipt["latest_postcheck"], parents)
    compatibility_state(receipt["final_postcheck"], parents)
    return {
        "status": "passed",
        "original_receipt_sha256": receipt_spec["sha256"],
        "independent_review_sha256": review_spec["sha256"],
        "original_source_commit": commit,
        "original_run_id": review["actual_run_id"],
        "original_job_id": review["actual_job_id"],
        "original_artifact_id": review["actual_artifact_id"],
        "restored_import_count": FINAL_ACCEPTED_IMPORT_COUNT,
        "selected_source_hashes": selected_sources,
        "selected_object_hashes": selected_objects,
        "selected_project_graph": selected_graph,
        "original_replay_stages": list(COMPATIBILITY_TARGETS),
        "old_source_compilations": 0,
        "new_theorem_credit": 0,
        "canonical_key_updates": 0,
    }


def global_project_search_path(object_root, import_root, additional_root, scalar_root, future_root, incoming_root):
    """Overlay first; all five original input cohorts stay read-only."""
    roots = (object_root, import_root, additional_root, scalar_root, future_root, incoming_root)
    if len(set(roots)) != 6 or any(a in b.parents for a in roots for b in roots if a != b):
        raise RuntimeError("Project search roots must remain physically distinct")
    return os.pathsep.join(map(str, roots))


def normalized240_boundaries(packet, pins, evidence, additional, scalar, future):
    """Retain exact historical trace hashes/keys without inventing missing paths."""
    from trace_boundary import expected_union
    current = json.loads((packet / "CURRENT212_INPUT_BINDINGS.json").read_text())
    manifest = json.loads((packet / "FUTURE_INPUTS.json").read_text())
    resolution = json.loads((packet / "PREREQUISITE_RESOLUTION.json").read_text())
    expected, additions = expected_union(current, manifest, resolution)
    rows = []
    for root in (evidence, Path(additional["evidence"]), Path(scalar["evidence"]),
                 Path(future["evidence"])):
        intake = json.loads((root / "intake.json").read_text())
        if intake.get("status") != "passed":
            raise RuntimeError("Unaccepted original intake at the trace boundary")
        rows.extend(intake["modules"])
    if len(rows) != 240 or len({r["module"] for r in rows}) != 240:
        raise RuntimeError("Complete original240 boundary union differs")
    result = {}
    future_names = {r["module"] for r in additions}
    for row in rows:
        name = row["module"]
        spec = expected[name]
        trace_path = None
        if name in future_names and spec["trace_sha256"] is not None:
            trace_path = str(Path(future["evidence"]) / "original-traces" / (name + ".trace"))
        result[name] = {
            "source_path": row["source_path"], "source_sha256": row["source_sha256"],
            "object_path": row["object_path"], "object_sha256": row["object_sha256"],
            "trace_path": trace_path, "trace_sha256": spec["trace_sha256"],
            "accepted_key": spec["accepted_key"],
        }
    return result


def bind_imports(packet, pins, targets, bindings, import_root, evidence, snapshot, frozen,
                 additional, cache_root, scalar_root, scalar_evidence,
                 future_root, future_evidence, incoming_root, incoming_evidence, trace_evidence):
    intake_path = evidence / "intake.json"
    if not regular(intake_path):
        raise RuntimeError("Missing regular import intake")
    intake = json.loads(intake_path.read_text())
    frozen[str(intake_path)] = digest(intake_path)
    if intake.get("context_conflicts") != []:
        raise RuntimeError("Restored intake has unresolved or undeclared context conflicts")
    if intake.get("status") != "passed":
        raise RuntimeError("Accepted import restoration did not pass")
    rows = intake["modules"]
    count = pins["closure"]["expected_import_count"]
    indexed = {r["module"]: r for r in rows}
    names = [t["module"] for t in targets]
    expected = {module_path(n, ".olean").as_posix() for n in indexed}
    if len(rows) != count or len(indexed) != count or set(snapshot) != expected:
        raise RuntimeError("Exact import intake/snapshot count or key set mismatch")
    if set(indexed) & set(names):
        raise RuntimeError("New target already present in accepted imports")
    graph, plan = {}, {}
    for module, row in indexed.items():
        relative = module_path(module, ".olean").as_posix()
        target = import_root / rel(relative)
        source = evidence / module_path(module, ".lean")
        if str(target) != row["object_path"] or str(source) != row["source_path"]:
            raise RuntimeError("Unexpected literal source/object path: " + module)
        if (not regular(target) or not regular(source)
                or digest(target) != sha(snapshot[relative])
                or snapshot[relative] != sha(row["object_sha256"])
                or digest(source) != sha(row["source_sha256"])):
            raise RuntimeError("Accepted source/object binding mismatch: " + module)
        frozen[str(source)] = row["source_sha256"]
        dependencies = [n for n in imports(source.read_text()) if project(n)]
        if dependencies != [n for n in row["imports"] if project(n)]:
            raise RuntimeError("Restored source/import metadata mismatch: " + module)
        graph[module] = dependencies
        plan[relative] = {"target": str(target), "object_sha256": row["object_sha256"]}
    for spec in bindings["context_compatibility"]["records"]:
        path = check_file(evidence, spec)
        frozen[str(path)] = spec["sha256"]
    for name, group in bindings["groups"].items():
        if not set(group["modules"]).issubset(indexed):
            raise RuntimeError("Original acceptance group not contained in exact imports: " + name)
        for key in ("original_receipt", "independent_review"):
            path = check_file(evidence, group[key])
            frozen[str(path)] = group[key]["sha256"]
    # Historical compatibility is evaluated on the unchanged original207 subset.
    compatibility = validate_accepted_compatibility(
        pins, bindings, indexed, snapshot, evidence, frozen)
    from additional_imports import bind_additional_imports
    extra_plan, extra_graph = bind_additional_imports(
        packet, pins, additional, indexed, snapshot, frozen)
    if set(extra_graph) & set(indexed) or set(extra_plan) & set(plan):
        raise RuntimeError("Additional accepted inputs overlap original207")
    graph.update(extra_graph)
    plan.update(extra_plan)
    all_imports = set(indexed) | set(extra_graph)
    if len(indexed) != 207 or len(extra_graph) != 5 or len(all_imports) != 212:
        raise RuntimeError("Exact original207 plus additional5 scope differs")
    from scalar_import import restore_scalar_import
    scalar_plan, scalar_graph, scalar = restore_scalar_import(
        packet, pins, cache_root, scalar_root, scalar_evidence,
        evidence, snapshot, additional, plan, graph, frozen)
    if set(scalar_graph) & all_imports or set(scalar_plan) & set(plan):
        raise RuntimeError("Accepted Scalar overlaps an original import")
    graph.update(scalar_graph)
    plan.update(scalar_plan)
    all_imports.update(scalar_graph)
    if len(scalar_graph) != 1 or len(scalar_plan) != 1 or len(all_imports) != 213:
        raise RuntimeError("Exact original212 plus Scalar1 scope differs")
    from future_imports import restore_future_imports, bind_future_imports
    future = restore_future_imports(
        packet, pins, future_root, future_evidence, evidence, additional, scalar)
    future_plan, future_graph = bind_future_imports(packet, pins, future, frozen)
    if set(future_graph) & all_imports or set(future_plan) & set(plan):
        raise RuntimeError("Original24/prerequisite3 overlap original213")
    graph.update(future_graph)
    plan.update(future_plan)
    all_imports.update(future_graph)
    if len(future_graph) != 27 or len(future_plan) != 27 or len(all_imports) != 240:
        raise RuntimeError("Exact original213 plus separate future27 scope differs")
    from trace_boundary import normalize_shared_traces, verify_shared_trace_result
    original_boundaries = normalized240_boundaries(packet, pins, evidence, additional, scalar, future)
    trace_result = normalize_shared_traces(
        packet, pins, future, original_boundaries, trace_evidence)
    verify_shared_trace_result(trace_result, original_boundaries)
    for path, value in trace_result["frozen_files"].items():
        if path in frozen and frozen[path] != value:
            raise RuntimeError("Shared trace authority hash conflict")
        frozen[path] = value
    from incoming_imports import restore_incoming_imports, bind_incoming_imports
    authority = packet / "incoming_authority"
    incoming_pins = {"runtime": pins["runtime"], "files": {
        name[len("incoming_authority/"):]: value for name, value in pins["files"].items()
        if name.startswith("incoming_authority/")}}
    incoming = restore_incoming_imports(
        authority, incoming_pins, os.environ["P196_K3_INCOMING_PAYLOAD_ROOT"],
        incoming_root, incoming_evidence, trace_result["boundaries"])
    incoming_plan, incoming_graph = bind_incoming_imports(authority, incoming_pins, incoming, frozen)
    if set(incoming_graph) & all_imports or set(incoming_plan) & set(plan):
        raise RuntimeError("OriginalIncoming2 collides with existing240")
    graph.update(incoming_graph)
    plan.update(incoming_plan)
    all_imports.update(incoming_graph)
    if len(incoming_graph) != 2 or len(incoming_plan) != 2 or len(all_imports) != 242:
        raise RuntimeError("Exact original240 plus originalIncoming2 scope differs")
    for name in names:
        if any(module != name and module.startswith(name + ".") for module in all_imports | set(names)):
            raise RuntimeError("Checker prefix would select an additional old/new module: " + name)
    for i, target in enumerate(targets):
        dependencies = [n for n in target["source_imports"] if project(n)]
        graph[target["module"]] = dependencies
        if any(n in names and names.index(n) >= i for n in dependencies):
            raise RuntimeError("New targets are not topologically ordered")
    reached, visiting = set(), set()

    def walk(module):
        if module in reached:
            return
        if module not in graph or module in visiting:
            raise RuntimeError("Missing/cyclic exact source dependency: " + module)
        visiting.add(module)
        for dependency in graph[module]:
            walk(dependency)
        visiting.remove(module)
        reached.add(module)

    for name in names:
        walk(name)
    if reached != all_imports | set(names):
        raise RuntimeError("Restored imports are not the exact transitive source closure")
    expected = json.loads((packet / "EXACT_SOURCE_CLOSURE.json").read_text())
    if (set(expected["accepted_import_names"]) != all_imports
            or expected["targets"] != names or expected["required_accepted_imports"] != 242
            or {n: [x for x in ds if project(x)] for n, ds in expected["graph"].items()} != graph):
        raise RuntimeError("Actual source closure differs from the frozen 244-node graph")
    return plan, graph, intake, compatibility, scalar, future, incoming, trace_result, original_boundaries


def install_links(root, plan):
    if any(root.iterdir()):
        raise RuntimeError("Unified object root must start empty")
    for name, row in sorted(plan.items()):
        path = root / rel(name)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.symlink_to(row["target"])


def check_state(root, plan, objects, files, partial=None):
    allowed = set(plan) | set(objects)
    if partial is not None:
        allowed.add(partial)
    dirs = {p.as_posix() for n in allowed for p in rel(n).parents if p.as_posix() != "."}
    failures, entries = [], list(root.rglob("*"))
    for path in entries:
        name = path.relative_to(root).as_posix()
        if name in plan:
            row = plan[name]
            if (not path.is_symlink() or os.readlink(path) != row["target"]
                    or str(path.resolve(strict=True)) != row["target"]):
                failures.append("link:" + name)
        elif name in objects or name == partial:
            if not regular(path):
                failures.append("new-object-kind:" + name)
        elif name not in dirs or not path.is_dir() or path.is_symlink():
            failures.append("unexpected-entry:" + name)
    for name, row in plan.items():
        link, target = root / rel(name), Path(row["target"])
        if (not link.is_symlink() or not regular(target)
                or digest(target) != row["object_sha256"]):
            failures.append("accepted-object:" + name)
    for name, expected in objects.items():
        path = root / rel(name)
        if not regular(path) or digest(path) != expected:
            failures.append("new-object:" + name)
    for name, expected in files.items():
        path = Path(name)
        if not regular(path) or digest(path) != expected:
            failures.append("frozen-input:" + name)
    link_count = sum(p.is_symlink() for p in entries)
    if link_count != len(plan):
        failures.append("link-count")
    return {"status": "passed" if not failures else "failed",
            "accepted_import_count": len(plan), "actual_link_count": link_count,
            "new_object_hashes": dict(objects), "failures": failures}


def main():
    if len(sys.argv) != 3:
        raise RuntimeError("Usage: run_gate.py PACKET NEW_WORK_DIRECTORY")
    packet = Path(sys.argv[1]).resolve(strict=True)
    pins_path = packet / "gate_pins.json"
    pins = json.loads(pins_path.read_text())
    if pins.get("enabled") is not True:
        print(json.dumps({"status": "disabled", "native_processes_started": 0,
                          "required_bindings": list(REQUIRED_BINDINGS)}), flush=True)
        return 2
    targets, bindings, frozen = preflight(packet, pins)
    frozen[str(pins_path)] = digest(pins_path)
    work = Path(sys.argv[2]).absolute()
    import_root = Path(os.environ["P196_GLOBAL39_IMPORT_ROOT"]).absolute()
    cache_root = Path(os.environ["P196_GLOBAL39_CACHE_ROOT"]).resolve(strict=True)
    additional_root = Path(os.environ["P196_K3_ADDITIONAL_ROOT"]).absolute()
    scalar_root = Path(os.environ["P196_K3_SCALAR_ROOT"]).absolute()
    future_root = Path(os.environ["P196_K3_FUTURE_ROOT"]).absolute()
    incoming_root = Path(os.environ["P196_K3_INCOMING_ROOT"]).absolute()
    roots = (work, import_root, additional_root, scalar_root, future_root, incoming_root, cache_root, packet)
    if any(a == b or a in b.parents or b in a.parents
           for i, a in enumerate(roots) for b in roots[i + 1:]):
        raise RuntimeError("K3 packet/work/cache/import roots must be disjoint")
    if (additional_root.resolve() != additional_root or scalar_root.resolve() != scalar_root
            or future_root.resolve() != future_root or incoming_root.resolve() != incoming_root):
        raise RuntimeError("Additional/Scalar/future roots must have canonical physical parents")
    if (import_root == work or work in import_root.parents or import_root in work.parents
            or work.resolve() != work or import_root.resolve() != import_root):
        raise RuntimeError("Accepted objects require a separate canonical physical root")
    work.mkdir(parents=True, exist_ok=False)
    source_root, object_root, output = work / "lean", work / "objects", work / "evidence"
    for path in (source_root, object_root, output):
        path.mkdir()
    record = {"status": "running", "source_commit": os.environ.get("GITHUB_SHA"),
              "source_ancestry": pins["source_ancestry"], "pins_sha256": digest(pins_path),
              "targets": [], "stages": [], "native_processes_started": 0,
              "canonical_activation": False}
    plan, objects, runtime_context, additional = None, {}, None, None
    future = incoming = trace_result = original_boundaries = None

    def save():
        (output / "run.json").write_text(json.dumps(record, indent=2) + "\n")

    def postcheck(partial=None):
        result = check_state(object_root, plan, objects, frozen, partial)
        if trace_result is not None:
            from trace_boundary import verify_shared_trace_result
            from restore_imports import verify_unchanged
            verify_shared_trace_result(trace_result, original_boundaries)
            verify_unchanged(Path(future["root"]), future["snapshot"])
            verify_unchanged(Path(incoming["root"]), incoming["snapshot"])
            result["original240_trace_boundary"] = "passed"
            result["originalIncoming2_objects"] = "passed"
        if runtime_context is not None:
            result["runtime"] = verify_runtime_inventory(*runtime_context)
            if result["runtime"]["status"] != "passed":
                result["status"] = "failed"
        record["latest_postcheck"] = result
        save()
        if result["status"] != "passed":
            raise RuntimeError("Frozen source/object/link/runtime identity changed")
        return result

    save()
    try:
        from materialize_originals import materialize
        record["original_materialization"] = materialize(
            packet, pins, cache_root, output / "original-materialization.json")
        save()
        from restore_imports import restore_accepted_imports
        evidence_root = output / "imports"
        snapshot = restore_accepted_imports(packet, cache_root, import_root, evidence_root)
        from additional_imports import restore_additional_imports
        additional = restore_additional_imports(
            packet, pins, cache_root, additional_root, output / "additional-inputs",
            evidence_root, snapshot)
        plan, graph, intake, compatibility, scalar, future, incoming, trace_result, original_boundaries = bind_imports(
            packet, pins, targets, bindings, import_root, evidence_root, snapshot, frozen, additional,
            cache_root, scalar_root, output / "scalar-input",
            future_root, output / "future-inputs", incoming_root, output / "incoming2",
            output / "shared-original-traces")
        record["accepted_import_snapshot"] = snapshot
        record["accepted_import_links"] = plan
        record["accepted_import_count"] = len(plan)
        record["original207_import_count"] = len(snapshot)
        record["additional_import_count"] = len(additional["snapshot"])
        record["additional_import_snapshot"] = additional["snapshot"]
        record["additional_original_acceptance"] = additional["acceptance"]
        record["additional_intake_sha256"] = digest(output / "additional-inputs/intake.json")
        record["scalar_import_count"] = len(scalar["snapshot"])
        record["scalar_import_snapshot"] = scalar["snapshot"]
        record["scalar_original_acceptance"] = scalar["acceptance"]
        record["scalar_intake_sha256"] = scalar["intake_sha256"]
        record["future_import_count"] = len(future["snapshot"])
        record["future_import_snapshot"] = future["snapshot"]
        record["future_intake_sha256"] = digest(output / "future-inputs/intake.json")
        record["incoming2_import_count"] = len(incoming["snapshot"])
        record["incoming2_import_snapshot"] = incoming["snapshot"]
        record["incoming2_intake_sha256"] = digest(output / "incoming2/intake.json")
        record["shared_trace_receipt_sha256"] = trace_result["receipt_sha256"]
        record["intake_sha256"] = digest(evidence_root / "intake.json")
        record["source_graph"] = graph
        record["compatibility_binding"] = compatibility
        install_links(object_root, plan)
        for target in targets:
            source = source_root / module_path(target["module"], ".lean")
            audit = source_root / "Audits" / (target["module"].split(".")[-1] + ".lean")
            source.parent.mkdir(parents=True, exist_ok=True)
            audit.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(packet / rel(target["source_file"]), source)
            shutil.copyfile(packet / rel(target["audit_file"]), audit)
            frozen[str(source)] = target["source_sha256"]
            frozen[str(audit)] = target["audit_sha256"]
        runtime_root = Path(os.environ["P196_GLOBAL39_RUNTIME_ROOT"]).resolve(strict=True)
        sysroot = Path(os.environ["LEAN_SYSROOT"]).resolve(strict=True)
        compiler = sysroot / "bin/lean"
        checker = Path(os.environ["P196_GLOBAL39_CHECKER"]).resolve(strict=True)
        runtime = pins["runtime"]
        if (sysroot != runtime_root / "toolchain"
                or checker != runtime_root / "checker/.lake/build/bin/lean4checker"):
            raise RuntimeError("Lean/checker paths must belong to the full exported runtime")
        if runtime_root == work or runtime_root in work.parents or work in runtime_root.parents:
            raise RuntimeError("Exported runtime must be physically separate")
        for path, expected in (
            (compiler, runtime["compiler_sha256"]),
            (sysroot / "lib/lean/libleanshared.so", runtime["libleanshared_sha256"]),
            (checker, runtime["checker_binary_sha256"]),
        ):
            if not regular(path) or digest(path) != sha(expected):
                raise RuntimeError("Pinned compiler/library/checker mismatch")
            frozen[str(path)] = expected
        runtime_context = prepare_runtime_inventory(packet, runtime, runtime_root, output)
        record["runtime_inventory_before_native"] = verify_runtime_inventory(*runtime_context)
        if record["runtime_inventory_before_native"]["status"] != "passed":
            raise RuntimeError("Full pinned runtime identity failed before any Lean process")
        record["version_probes"] = 0
        project_path = global_project_search_path(object_root, import_root, additional_root, scalar_root, future_root, incoming_root)
        env = dict(os.environ, LEAN_PATH=project_path, LEAN_NUM_THREADS="1")
        record["lean_path"] = project_path
        record["project_lean_roots"] = [str(object_root), str(import_root), str(additional_root), str(scalar_root), str(future_root), str(incoming_root)]
        record["runtime"] = runtime
        postcheck()

        def stage(target, stage_name, command, new_object=None):
            label = target["module"].split(".")[-1] + "." + stage_name
            log = output / (label + ".log")
            row = {"module": target["module"], "stage": stage_name, "command": command,
                   "cwd": str(source_root), "log": log.name, "status": "running"}
            record["stages"].append(row)
            record["native_launch_attempts"] = record.get("native_launch_attempts", 0) + 1
            save()
            started = time.monotonic()
            try:
                with log.open("wb") as stream:
                    proc = subprocess.Popen(command, cwd=source_root, env=env, stdout=stream,
                                            stderr=subprocess.STDOUT, preexec_fn=limits)
                    record["native_processes_started"] += 1
                    save()
                    try:
                        row["returncode"] = proc.wait(timeout=WALL_SECONDS)
                    except subprocess.TimeoutExpired:
                        os.killpg(proc.pid, signal.SIGKILL)
                        proc.wait()
                        row["returncode"] = 124
                        row["timeout"] = True
            except OSError as exc:
                row["status"], row["returncode"] = "launch_failed", None
                row["launch_error"] = str(exc)
                row["seconds"] = time.monotonic() - started
                row["log_sha256"] = digest(log)
                save()
                postcheck()
                raise
            row["seconds"] = time.monotonic() - started
            row["log_sha256"] = digest(log)
            row["status"] = "passed" if row["returncode"] == 0 else "failed"
            if new_object is not None and row["returncode"] == 0:
                path = object_root / rel(new_object)
                if not regular(path):
                    raise RuntimeError("Compiler succeeded without the required regular object")
                objects[new_object] = digest(path)
            row["postcheck"] = postcheck(new_object if row["returncode"] != 0 else None)
            save()
            print(json.dumps(row), flush=True)
            if row["returncode"] != 0:
                raise RuntimeError("Actual stage failure: " + label)
            return log

        flags = ["-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true", "-DautoImplicit=false"]
        for target in targets:
            name = target["module"]
            relative = module_path(name, ".olean").as_posix()
            obj = object_root / rel(relative)
            obj.parent.mkdir(parents=True, exist_ok=True)
            if obj.exists() or obj.is_symlink():
                raise RuntimeError("Refusing an existing new target object")
            postcheck()
            stage(target, "compile", [str(compiler), *flags, "-o", str(obj),
                                     module_path(name, ".lean").as_posix()], relative)
            same_hash = objects[relative]
            stage(target, "official_replay", [str(checker), name])
            if digest(obj) != same_hash:
                raise RuntimeError("Same-object replay identity changed")
            audit = "Audits/" + name.split(".")[-1] + ".lean"
            log = stage(target, "imported_audit", [str(compiler), *flags, audit])
            axioms = parse_axioms(log.read_text(), target)
            if digest(obj) != same_hash:
                raise RuntimeError("Same-object imported audit identity changed")
            record["targets"].append({"module": name, "status": "passed",
                                      "source_sha256": target["source_sha256"],
                                      "audit_sha256": target["audit_sha256"],
                                      "object_sha256": same_hash, "endpoint_axioms": axioms})
            save()
        postcheck()
        if len(record["targets"]) != 2 or record["native_processes_started"] != 6 or len(record["stages"]) != 6:
            raise RuntimeError("Unexpected target/native-stage count")
        record["status"] = "passed"
        record["scope"] = (
            "Exactly two new K3 modules and their two original imported public-type/axiom audits; "
            "accepted imports reused unchanged without old proof compilation/replay. "
            "Canonical repository integration remains separate."
        )
        save()
        return 0
    except Exception as exc:
        record["status"], record["failure"] = "failed", str(exc)
        if plan is not None:
            try:
                record["failure_postcheck"] = check_state(object_root, plan, objects, frozen)
                if runtime_context is not None:
                    record["failure_runtime_postcheck"] = verify_runtime_inventory(*runtime_context)
            except Exception as extra:
                record["failure_postcheck"] = {"status": "failed", "failure": str(extra)}
        save()
        raise


RUNTIME_PARENT_DIRS = (
    "runtime/checker", "runtime/toolchain", "runtime/system-libraries",
    "runtime/system-libraries/usr", "runtime/system-libraries/usr/lib",
    "runtime/system-libraries/usr/lib/x86_64-linux-gnu",
)
RUNTIME_FIELDS = {
    "file": {"bytes", "mode", "path", "sha256", "source", "type"},
    "directory": {"mode", "path", "source", "type"},
    "symlink": {"path", "source", "source_target", "target", "type"},
}


def runtime_path(root, name):
    parts = rel(name).parts
    if len(parts) < 2 or parts[0] != "runtime":
        raise RuntimeError("Runtime path requires runtime/ prefix")
    return root.joinpath(*parts[1:])


def prepare_runtime_inventory(packet, runtime, runtime_root, output):
    manifest_path = check_file(packet, runtime["inventory"])
    raw = json.loads(manifest_path.read_text())
    if (raw.get("schema") != "p196-runtime-export-v1" or raw["toolchain"] != TOOLCHAIN
            or raw["checker_commit"] != runtime["checker_source_commit"]
            or raw["checker_sha256"] != runtime["checker_binary_sha256"]
            or raw["lean_sha256"] != runtime["compiler_sha256"]):
        raise RuntimeError("Original runtime identity header mismatch")
    if (raw["checker_path"] != "runtime/checker/.lake/build/bin/lean4checker"
            or raw["lean_path"] != "runtime/toolchain/bin/lean"
            or raw["git_metadata_excluded"] is not True
            or raw["host_libraries_policy"] != "preserved for provenance; no host-library substitution"
            or runtime.get("inventory_codec") != "p196-runtime-export-v1-exact-fields"):
        raise RuntimeError("Original runtime representation/policy mismatch")
    expected, counts = {}, {"file": 0, "directory": 0, "symlink": 0}
    for row in raw["files"]:
        kind, name = row["type"], row["path"]
        if kind not in RUNTIME_FIELDS or set(row) != RUNTIME_FIELDS[kind]:
            raise RuntimeError("Undeclared or missing original runtime fields")
        runtime_path(runtime_root, name)
        if name in expected or name in RUNTIME_PARENT_DIRS:
            raise RuntimeError("Duplicate or misclassified runtime record")
        if not isinstance(row["source"], str) or not row["source"].startswith("/"):
            raise RuntimeError("Invalid original source provenance")
        if kind in ("file", "directory") and (type(row["mode"]) is not int or row["mode"] not in (420, 493)):
            raise RuntimeError("Original numeric permission mode changed")
        if kind == "file":
            sha(row["sha256"])
            if type(row["bytes"]) is not int or row["bytes"] < 0:
                raise RuntimeError("Invalid original byte count")
        if kind == "symlink" and not all(isinstance(row[k], str) for k in ("target", "source_target")):
            raise RuntimeError("Invalid literal symlink provenance/target")
        expected[name], counts[kind] = row, counts[kind] + 1
    if counts != {"file": 4672, "directory": 461, "symlink": 12} or len(expected) != 5145:
        raise RuntimeError("Original complete runtime counts mismatch")
    parents = {}
    for name in RUNTIME_PARENT_DIRS:
        path = runtime_path(runtime_root, name)
        info = path.lstat()
        if not stat.S_ISDIR(info.st_mode) or path.is_symlink():
            raise RuntimeError("Hydrator parent is not a normal directory: " + name)
        parents[name] = {"path": name, "type": "directory", "mode": stat.S_IMODE(info.st_mode)}
    return runtime_root, expected, parents, runtime["inventory"], output


def verify_runtime_inventory(root, expected, parents, inventory_pin, output):
    paths = {}
    for current, directories, files in os.walk(root, followlinks=False):
        for name in directories + files:
            path = Path(current) / name
            paths["runtime/" + path.relative_to(root).as_posix()] = path
    allowed = set(expected) | set(parents)
    missing, extra = sorted(allowed - set(paths)), sorted(set(paths) - allowed)
    actual, actual_parents, changed = {}, {}, []
    for name, path in sorted(paths.items()):
        if name not in allowed:
            continue
        info = path.lstat()
        kind = ("file" if stat.S_ISREG(info.st_mode) else
                "directory" if stat.S_ISDIR(info.st_mode) else
                "symlink" if stat.S_ISLNK(info.st_mode) else "unsupported")
        if name in parents:
            row = {"path": name, "type": kind, "mode": stat.S_IMODE(info.st_mode)}
            actual_parents[name] = row
            if row != parents[name]:
                changed.append(name + ":parent-directory")
            continue
        wanted = expected[name]
        if kind != wanted["type"]:
            changed.append(name + ":type")
            continue
        # source/source_target are pinned archival provenance, not relocated paths.
        row = {"path": name, "type": kind, "source": wanted["source"]}
        if kind == "file":
            row.update(bytes=info.st_size, mode=stat.S_IMODE(info.st_mode), sha256=digest(path))
        elif kind == "directory":
            row["mode"] = stat.S_IMODE(info.st_mode)
        elif kind == "symlink":
            row.update(source_target=wanted["source_target"], target=os.readlink(path))
        actual[name] = row
        if row != wanted:
            changed.append(name + ":declared-fields")
    canonical = lambda rows: json.dumps(rows, sort_keys=True, separators=(",", ":")).encode()
    passed = (not missing and not extra and not changed and actual == expected
              and actual_parents == parents and len(paths) == 5151)
    result = {"status": "passed" if passed else "failed",
              "manifest_sha256": inventory_pin["sha256"],
              "declared_records": 5145, "actual_entries": len(paths),
              "declared_regular_files": 4672, "hydrator_parent_directories": actual_parents,
              "expected_records_sha256": hashlib.sha256(canonical(expected)).hexdigest(),
              "actual_records_sha256": hashlib.sha256(canonical(actual)).hexdigest(),
              "missing": missing, "extra": extra, "changed": changed,
              "provenance_fields": "Original source/source_target retained from the exact pinned manifest."}
    if not passed:
        (output / "actual_runtime_inventory.json").write_text(json.dumps(
            {"records": actual, "hydrator_parents": actual_parents}, indent=2) + "\n")
    return result


def bind_compatibility_inputs(import_root, evidence_root, snapshot, expected_modules, frozen_files):
    """Seven restored inputs only; this does not mark their mixed context accepted."""
    intake_path = evidence_root / "intake.json"
    if not regular(intake_path):
        raise RuntimeError("Missing compatibility intake")
    intake = json.loads(intake_path.read_text())
    if intake.get("status") != "inputs_restored":
        raise RuntimeError("Compatibility inputs require their separate restoration status")
    rows = intake["modules"]
    modules = {r["module"] for r in rows}
    if len(rows) != 7 or len(modules) != 7 or modules != set(expected_modules):
        raise RuntimeError("Compatibility helper permits exactly the reviewed seven modules")
    expected_paths = {module_path(n, ".olean").as_posix() for n in modules}
    if set(snapshot) != expected_paths:
        raise RuntimeError("Compatibility snapshot key mismatch")
    frozen_files[str(intake_path)] = digest(intake_path)
    plan, graph = {}, {}
    for row in rows:
        module = row["module"]
        name = module_path(module, ".olean").as_posix()
        obj = import_root / rel(name)
        source = evidence_root / module_path(module, ".lean")
        if str(obj) != row["object_path"] or str(source) != row["source_path"]:
            raise RuntimeError("Compatibility literal path mismatch")
        if (not regular(obj) or not regular(source)
                or digest(obj) != sha(snapshot[name])
                or snapshot[name] != sha(row["object_sha256"])
                or digest(source) != sha(row["source_sha256"])):
            raise RuntimeError("Compatibility source/object identity mismatch")
        frozen_files[str(source)] = row["source_sha256"]
        dependencies = [n for n in imports(source.read_text()) if project(n)]
        if (dependencies != [n for n in row["imports"] if project(n)]
                or not set(dependencies).issubset(modules)):
            raise RuntimeError("Seven-input compatibility closure mismatch")
        graph[module] = dependencies
        plan[name] = {"target": str(obj), "object_sha256": row["object_sha256"]}
    return plan, graph, intake


if __name__ == "__main__":
    sys.exit(main())

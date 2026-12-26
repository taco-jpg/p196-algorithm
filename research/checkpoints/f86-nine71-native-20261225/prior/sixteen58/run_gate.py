#!/usr/bin/env python3
"""Disabled consumer-only gate over 56 global plus two admitted original inputs."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import signal
import stat
import subprocess
import sys
import time

sys.dont_write_bytecode = True
SCHEMA = 'p196-r64-sixteen-joint-native-v1'
TASK = 'p196-r64-sixteen-joint-native-58-1-1'
BRANCH = 'research/f86-sixteen-joint-native-20261225'
SCOPE = {'accepted_inputs': 58, 'new_modules': 1, 'new_endpoints': 1, 'native_stages': 3}
LIMITS = {'memory_bytes': 8589934592, 'cpu_seconds': 1200, 'wall_seconds': 1200, 'cpus': 1, 'stack_bytes': 67108864}
EXACT_TARGETS = [{'module': 'P196.Actual196NongrowthAdjacency.OuterElevenTenNinthNineEighthSixteenSupport', 'source_file': 'sources/OuterElevenTenNinthNineEighthSixteenSupport.lean.txt', 'source_sha256': 'bc0c4b7826ef4cf173af6d14b66eb293b645f9e7e3a3f806bd6880d384292d51', 'source_bytes': 4006, 'source_imports': ['P196.Actual196NongrowthAdjacency.OuterElevenTenNinthNineEighthJoint', 'P196.Actual196NongrowthAdjacency.OuterElevenTenNinthZeroThirdGrowth'], 'audit_file': 'audits/OuterElevenTenNinthNineEighthSixteenSupport.lean.txt', 'audit_sha256': '5b1b84ada8ab79460ba529bd7726c78a908d9f111cde2f060fb5fb8f802b2609', 'audit_bytes': 2259, 'audit_imports': ['P196.Actual196NongrowthAdjacency.OuterElevenTenNinthNineEighthSixteenSupport'], 'endpoints': ['P196.Actual196NongrowthAdjacency.OuterElevenTenNinthNineEighthSixteenSupport.actual196_0001000_ten_ninth_nine_eighth_sixteen_support'], 'audit_print_names': {'P196.Actual196NongrowthAdjacency.OuterElevenTenNinthNineEighthSixteenSupport.actual196_0001000_ten_ninth_nine_eighth_sixteen_support': 'P196.Actual196NongrowthAdjacency.OuterElevenTenNinthNineEighthSixteenSupport.actual196_0001000_ten_ninth_nine_eighth_sixteen_support'}}]
STAGE_ORDER = [['P196.Actual196NongrowthAdjacency.OuterElevenTenNinthNineEighthSixteenSupport', 'compile'], ['P196.Actual196NongrowthAdjacency.OuterElevenTenNinthNineEighthSixteenSupport', 'official_replay'], ['P196.Actual196NongrowthAdjacency.OuterElevenTenNinthNineEighthSixteenSupport', 'imported_audit']]
CODE = ('run_gate.py', 'input58.py', 'legacy_intake.py', 'runtime_helpers.py', 'restore_imports.py', 'consumer_runtime_hydrate.py')
EXACT_HELPERS = {'legacy_intake.py': 'ca6fecde0195fe5a315c71d60befcce11c58ca94997b10b2b95f845ccc2b89e6', 'runtime_helpers.py': '9d19e6ed73b13e9213d9596601decf76fffa4d242b0d1d9e7eca9b9bf6799429', 'restore_imports.py': '0797f1f7669fd3077e497491f8192266331b9dfef52d8c5f8e352d35a0d83802', 'consumer_runtime_hydrate.py': '801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867'}
RUNTIME_SHA = '7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9'
SOURCE_REVIEW_SHA = 'e6a8944f003523fd97b3e1598c3dc122a2b38f681f5228c6267fc14b5a6a15e5'

def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def regular(path):
    return path.is_file() and not path.is_symlink() and path.resolve(strict=True) == path


def unique_object(pairs):
    out = {}
    for key, value in pairs:
        need(key not in out, "Duplicate JSON key: " + key)
        out[key] = value
    return out


def read_json(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique_object)


def relative(name):
    need(isinstance(name, str) and name and "\\" not in name and "\0" not in name,
         "Invalid relative path")
    path = Path(name)
    need(not path.is_absolute() and ".." not in path.parts and path.as_posix() == name,
         "Unsafe or noncanonical relative path")
    return path


def load_helper(packet, name):
    spec = importlib.util.spec_from_file_location("r64_ten_ninth_upper_repair_" + name, packet / (name + ".py"))
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def preflight(packet, pins):
    need(pins.get("schema") == SCHEMA and pins.get("enabled") is True
         and pins.get("toolchain") == "leanprover/lean4:v4.19.0"
         and pins.get("new_scope") == SCOPE and pins.get("limits") == LIMITS
         and pins.get("activation_blockers") == [], "Disabled or changed exact consumer scope")
    need(os.environ.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm"
         and os.environ.get("GITHUB_EVENT_NAME") == "push"
         and os.environ.get("GITHUB_RUN_ATTEMPT") == "1"
         and os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH,
         "Exact first owned push attempt required")
    files = pins["files"]
    required = set(CODE) | {"WORKFLOW.yml", "ACTUAL_NATIVE_CLAIM.json",
        "accepted_imports.json", "SUPPLEMENTAL_INPUTS.json", "ADMISSION_RESOLUTION.json",
        "runtime_manifest.json", "EXACT_SOURCE_CLOSURE.json", "SOURCE_AUTHORITIES.json",
        "ENDPOINTS.json", "INPUTS58_HANDOFF.json", "CONTROL_REVIEW_REQUIREMENTS.json",
        "INDEPENDENT_CONTROL_REVIEW.json", "source_reviews/INDEPENDENT_SOURCE_REVIEW.json",
        "union/SOURCE_MANIFEST.json", "union/EXACT_INPUT_UNION.json",
        "union_review/INDEPENDENT_INPUT_UNION_REVIEW.json", "original51/gate_pins.json",
        "original51/INDEPENDENT_CONTROL_REVIEW.json", "original51/actual_51852282934_1/OUTCOME.json"}
    required.update(t[k] for t in EXACT_TARGETS for k in ("source_file", "audit_file"))
    need(required.issubset(files), "Required immutable consumer authority absent")
    frozen = {str(packet / "gate_pins.json"): digest(packet / "gate_pins.json")}
    for name, expected in files.items():
        path = packet / relative(name)
        need(re.fullmatch("[0-9a-f]{64}", expected) is not None
             and regular(path) and digest(path) == expected, "Frozen payload differs: " + name)
        frozen[str(path)] = expected
    need(Path(__file__).resolve() == packet / "run_gate.py"
         and all(files[name] == value for name, value in EXACT_HELPERS.items()), "Reviewed reusable helper changed")
    review = read_json(packet / "INDEPENDENT_CONTROL_REVIEW.json")
    immutable = {name: value for name, value in files.items() if name != "INDEPENDENT_CONTROL_REVIEW.json"}
    need(review.get("schema") == 1
         and review.get("status") == "PASS_SIXTEEN_JOINT58_SOURCE_CONTROL_REVIEW_INACTIVE"
         and review.get("approved_scope") == SCOPE and review.get("approved_limits") == LIMITS
         and review.get("approved_code_sha256") == {name: files[name] for name in CODE}
         and review.get("approved_immutable_input_sha256") == immutable
         and review.get("approved_workflow_sha256") == files["WORKFLOW.yml"]
         and review.get("approved_input_handoff_sha256") == files["INPUTS58_HANDOFF.json"]
         and review.get("approved_stage_order") == STAGE_ORDER
         and review.get("approved_complete_input_count") == 58
         and review.get("old_source_compilations") == review.get("old_replays") == 0,
         "Complete independent consumer controls approval missing")
    need(pins["control_review"] == {"file": "INDEPENDENT_CONTROL_REVIEW.json", "sha256": files["INDEPENDENT_CONTROL_REVIEW.json"]}
         and pins["closure"] == {"file": "accepted_imports.json", "sha256": files["accepted_imports.json"], "expected_import_count": 56}
         and pins["complete_input_boundary"] == {"file": "SUPPLEMENTAL_INPUTS.json", "sha256": files["SUPPLEMENTAL_INPUTS.json"], "expected_total_input_count": 58},
         "Operative two-field review or complete input descriptors differ")
    claim = read_json(packet / "ACTUAL_NATIVE_CLAIM.json")["task"]
    need(claim.get("taskId") == TASK and claim.get("agentNumber") == 64 and claim.get("owner") == "bowen"
         and claim.get("status") == "active" and claim.get("resultEventId") is None
         and type(claim.get("fence")) is int and claim["fence"] == 1
         and type(pins.get("native_task_fence")) is int and pins["native_task_fence"] == 1
         and type(claim.get("updatedAt")) is int and type(claim.get("expiresAt")) is int
         and claim["expiresAt"] - claim["updatedAt"] == 900000, "Genuine owned task snapshot differs")
    helper = load_helper(packet, "runtime_helpers")
    restore = load_helper(packet, "restore_imports")
    legacy = load_helper(packet, "legacy_intake")
    adapter = load_helper(packet, "input58")
    need((helper.MEMORY_BYTES, helper.WALL_SECONDS, helper.STACK_BYTES) ==
         (LIMITS["memory_bytes"], LIMITS["wall_seconds"], LIMITS["stack_bytes"]), "Resource helper differs")
    need(pins["targets"] == EXACT_TARGETS, "Only the reviewed Sixteen target may be selected")
    targets = pins["targets"]
    review_path = packet / "source_reviews/INDEPENDENT_SOURCE_REVIEW.json"
    source_review = read_json(review_path)
    need(digest(review_path) == SOURCE_REVIEW_SHA and review_path.stat().st_size == 16800
         and source_review["schema"] == 1 and source_review["status"] == "PASS_UNCOMPILED"
         and source_review["candidate"]["commit"] == "1290945fabe2d79558fd8e71c38c6d9967e0a5b4"
         and source_review["source"]["sha256"] == targets[0]["source_sha256"]
         and source_review["audit"]["sha256"] == targets[0]["audit_sha256"]
         and source_review["exact_source_scope"] == {"new_modules": 1, "endpoints": 1}
         and source_review["endpoint"] == targets[0]["endpoints"][0]
         and source_review["original_public_binders"] == 17 and source_review["original_telescope_premises"] == 14,
         "Genuine complete Sixteen source review differs")
    authority = read_json(packet / "SOURCE_AUTHORITIES.json")
    need(pins["source_authorities"] == authority
         and authority["source_commit"] == "1290945fabe2d79558fd8e71c38c6d9967e0a5b4"
         and authority["source_review"] == {"commit": "00666ebd2f8a9d8320f31dbe2cbac559db3458c9",
             "file": "source_reviews/INDEPENDENT_SOURCE_REVIEW.json", "sha256": SOURCE_REVIEW_SHA, "bytes": 16800}
         and authority["union_review_commit"] == "a19da39955dd6d87f025f6511bb7641a3461315b"
         and authority["supplemental_acceptance_commit"] == "26285568a1b8245c98b932af737948ab74ab4120",
         "Operative source and genuine input authority differs")
    endpoints = read_json(packet / "ENDPOINTS.json")["endpoints"]
    need(len(endpoints) == 1 and endpoints[0]["endpoint"] == targets[0]["endpoints"][0], "Exactly one full literal consumer type is required")
    target = targets[0]
    source, audit = packet / relative(target["source_file"]), packet / relative(target["audit_file"])
    for role, path in (("source", source), ("audit", audit)):
        need(files[target[role + "_file"]] == target[role + "_sha256"]
             and path.stat().st_size == target[role + "_bytes"]
             and restore.lean_imports(path.read_bytes()) == target[role + "_imports"], "Exact target bytes or literal imports differ")
    source_text, audit_text = source.read_text(), audit.read_text()
    name = target["endpoints"][0]
    marker = "theorem " + name.rsplit(".", 1)[1]
    need(source_text.count(marker) == 1 and len(re.findall(r"(?m)^theorem\s+", source_text)) == 1
         and re.findall(r"(?m)^#print axioms\s+(\S+)\s*$", audit_text) == [name]
         and len(re.findall(r"(?m)^example\b", audit_text)) == 1, "Ambiguous or incomplete public endpoint audit")
    literal = source_text.split(marker, 1)[1].split(" := by", 1)[0]
    audit_literal = re.split(r"(?m)^example\b", audit_text)[1].split(" :=", 1)[0]
    api = read_json(packet / "union/source/PUBLIC_API_TYPES.json")
    row = endpoints[0]
    compact = lambda text: re.sub(r"\s", "", text)
    need(row["module"] == target["module"] and row["literal_type"] == literal
         and row["audit_literal_type"] == audit_literal
         and row["literal_type_sha256"] == hashlib.sha256(literal.encode()).hexdigest()
         and compact(literal) == compact(audit_literal) == compact(api["literal_public_type"])
         and compact(literal) == compact(source_review["literal_full_public_type"])
         and compact(audit_literal) == compact(source_review["literal_imported_example_type"])
         and api["binder_count"] == 17 and api["original_premise_count"] == 14
         and len(api["retained_ordered_support"]) == 16
         and api["retained_ordered_support"] == source_review["retained_ordered_support"]
         and api["removed_only"] == source_review["removed_only"] == [[0, 15], [0, 16]],
         "Complete original17/14 literal type or exact sixteen pairs differ")
    handoff, manifest, global_modules, modules, graph, original_run = adapter.validate(packet, pins, helper, restore, legacy)
    need(pins["runtime"]["inventory"]["sha256"] == RUNTIME_SHA and files["runtime_manifest.json"] == RUNTIME_SHA, "Exact full runtime differs")
    return helper, restore, legacy, adapter, targets, handoff, manifest, global_modules, modules, graph, frozen


def main():
    if len(sys.argv) not in (3, 4):
        raise RuntimeError("Usage: run_gate.py PACKET NEW_WORK_DIRECTORY [--check]")
    packet = Path(sys.argv[1]).resolve(strict=True)
    pins = read_json(packet / "gate_pins.json")
    if pins.get("enabled") is not True:
        print(json.dumps({"status": "disabled", "native_processes_started": 0}), flush=True)
        return 2
    helper, restore, legacy, adapter, targets, handoff, manifest, global_modules, modules, graph, frozen = preflight(packet, pins)
    if len(sys.argv) == 4:
        need(sys.argv[3] == "--check", "Unknown preflight-only argument")
        print(json.dumps({"status": "preflight_passed", "scope": SCOPE, "native_processes_started": 0}), flush=True)
        return 0
    work = Path(sys.argv[2]).absolute()
    import_root = Path(os.environ["P196_GLOBAL39_IMPORT_ROOT"]).absolute()
    global_root = Path(os.environ["P196_SIXTEEN_GLOBAL56_ROOT"]).absolute()
    accepted_source_root = Path(os.environ["P196_SIXTEEN_SOURCE58_ROOT"]).absolute()
    cache_root = Path(os.environ["P196_GLOBAL39_CACHE_ROOT"]).resolve(strict=True)
    runtime_root = Path(os.environ["P196_GLOBAL39_RUNTIME_ROOT"]).resolve(strict=True)
    roots = (work, import_root, global_root, accepted_source_root, cache_root, packet, runtime_root)
    need(all(p.resolve() == p for p in roots), "Physical roots must be canonical")
    need(not any(a == b or a in b.parents or b in a.parents
                 for i, a in enumerate(roots) for b in roots[i + 1:]), "All accepted source/object/runtime/cache/work roots must be disjoint")
    need(all(not p.exists() and not p.is_symlink() for p in (work, import_root, global_root, accepted_source_root)),
         "All new physical preservation roots must be fresh")
    work.mkdir(parents=True, exist_ok=False)
    source_root, object_root, output = work / "lean", work / "objects", work / "evidence"
    for path in (source_root, object_root, output):
        path.mkdir()
    record = {"schema": SCHEMA + "-receipt", "status": "running",
              "source_commit": os.environ.get("GITHUB_SHA"), "pins_sha256": digest(packet / "gate_pins.json"),
              "targets": [], "stages": [], "native_processes_started": 0,
              "old_source_compilations": 0, "old_replays": 0, "canonical_key_updates": 0,
              "canonical_activation": False, "scope": SCOPE}
    plan, objects, runtime_context, frozen_modes = None, {}, None, {}

    def save():
        (output / "run.json").write_text(json.dumps(record, indent=2) + "\n")

    def check_boundary(function, root, expected):
        try:
            valid = function(root, expected)
            if isinstance(valid, dict):
                return valid
            return {"status": "passed" if valid else "failed", "count": len(expected)}
        except Exception as exc:
            return {"status": "failed", "count": len(expected), "failure": str(exc)}

    def preservation_state(partial=None):
        result = helper.check_state(object_root, plan, objects, frozen, partial)
        result["restored_objects"] = check_boundary(restore.verify_unchanged, import_root, snapshot)
        result["original56_objects"] = check_boundary(restore.verify_unchanged, global_root, global_snapshot)
        result["accepted58_sources"] = check_boundary(adapter.source_boundary_state, accepted_source_root, source_snapshot)
        if any(result[key]["status"] != "passed" for key in ("restored_objects", "original56_objects", "accepted58_sources")):
            result["status"] = "failed"
        result["mode_failures"] = [name for name, mode in frozen_modes.items()
                                  if not Path(name).is_file() or stat.S_IMODE(Path(name).stat().st_mode) != mode]
        if result["mode_failures"]:
            result["status"] = "failed"
        if runtime_context is not None:
            result["runtime"] = helper.verify_runtime_inventory(*runtime_context)
            if result["runtime"]["status"] != "passed":
                result["status"] = "failed"
            observed = legacy.observe_runtime_symlinks(runtime_root, handoff["finite_runtime"]["unknown_historical_symlink_modes"])
            same_modes = observed == record["current_runtime_symlink_observations"]
            result["current_runtime_symlink_observations"] = {"status": "passed" if same_modes else "failed", "count": 12, "historical_mode_claim": False}
            if not same_modes:
                result["status"] = "failed"
        return result

    def postcheck(partial=None):
        result = preservation_state(partial)
        record["latest_postcheck"] = result
        save()
        need(result["status"] == "passed", "Frozen source/object/link/mode/runtime identity changed")
        return result

    save()
    try:
        evidence_root = output / "imports56"
        plan, snapshot, global_snapshot, source_snapshot, intake = adapter.restore_complete(
            packet, cache_root, global_root, import_root, evidence_root, accepted_source_root,
            handoff, manifest, global_modules, modules, helper, restore, legacy, frozen)
        record.update(accepted_import_snapshot=snapshot, accepted_import_links=plan,
                      accepted_import_count=len(plan), global_accepted_import_count=56,
                      supplemental_accepted_import_count=2, global_snapshot=global_snapshot,
                      accepted_source_snapshot=source_snapshot, supplemental_old_proof_processes=0,
                      source_graph={**graph, **{t["module"]: t["source_imports"] for t in targets}},
                      intake_sha256=digest(output / "intake58.json"), original_acceptance_authority=manifest["authority"],
                      supplemental_acceptance=read_json(packet / "SUPPLEMENTAL_INPUTS.json"),
                      original_compiler_binary_sha256=None, original_full_std_inventory=None,
                      original_unknown_runtime_fields_preserved=True)
        helper.install_links(object_root, plan)
        for target in targets:
            source = source_root / helper.module_path(target["module"], ".lean")
            audit = source_root / "Audits" / (target["module"].split(".")[-1] + ".lean")
            source.parent.mkdir(parents=True, exist_ok=True)
            audit.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(packet / target["source_file"], source)
            shutil.copyfile(packet / target["audit_file"], audit)
            frozen[str(source)], frozen[str(audit)] = target["source_sha256"], target["audit_sha256"]
        sysroot = Path(os.environ["LEAN_SYSROOT"]).resolve(strict=True)
        compiler = sysroot / "bin/lean"
        checker = Path(os.environ["P196_GLOBAL39_CHECKER"]).resolve(strict=True)
        runtime = pins["runtime"]
        need(sysroot == runtime_root / "toolchain"
             and checker == runtime_root / "checker/.lake/build/bin/lean4checker",
             "Compiler/checker are outside the exact exported runtime")
        for path, expected in ((compiler, runtime["compiler_sha256"]),
                               (sysroot / "lib/lean/libleanshared.so", runtime["libleanshared_sha256"]),
                               (checker, runtime["checker_binary_sha256"])):
            need(regular(path) and digest(path) == expected, "Pinned compiler/library/checker differs")
            frozen[str(path)] = expected
        runtime_context = helper.prepare_runtime_inventory(packet, runtime, runtime_root, output)
        record["current_runtime_symlink_observations"] = legacy.observe_runtime_symlinks(
            runtime_root, handoff["finite_runtime"]["unknown_historical_symlink_modes"])
        record["runtime_inventory_before_native"] = helper.verify_runtime_inventory(*runtime_context)
        need(record["runtime_inventory_before_native"]["status"] == "passed",
             "Full runtime inventory failed before any native process")
        frozen_modes = {name: stat.S_IMODE(Path(name).stat().st_mode) for name in frozen}
        frozen_modes.update({str(import_root / adapter.module_path(n, ".olean")): 0o444 for n in modules})
        frozen_modes.update({str(global_root / helper.module_path(n, ".olean")): 0o444 for n in global_modules})
        project_path = str(object_root)
        env = dict(os.environ, LEAN_PATH=project_path, LEAN_NUM_THREADS="1")
        record.update(lean_path=project_path, project_lean_roots=[project_path],
                      runtime=runtime, version_probes=0)
        postcheck()
        limits = helper.limits
        WALL_SECONDS = helper.WALL_SECONDS
        rel = helper.rel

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
            relative_object = helper.module_path(name, ".olean").as_posix()
            obj = object_root / relative(relative_object)
            obj.parent.mkdir(parents=True, exist_ok=True)
            need(not obj.exists() and not obj.is_symlink(), "Refusing an existing new target object")
            stage(target, "compile", [str(compiler), *flags, "-o", str(obj),
                                     helper.module_path(name, ".lean").as_posix()], relative_object)
            same_hash = objects[relative_object]
            stage(target, "official_replay", [str(checker), name])
            need(digest(obj) == same_hash, "Same-object replay identity changed")
            log = stage(target, "imported_audit", [str(compiler), *flags, "Audits/" + name.split(".")[-1] + ".lean"])
            axioms = helper.parse_axioms(log.read_text(), target)
            need(len(axioms) == 1, "Exact one-endpoint target audit differs")
            need(digest(obj) == same_hash, "Same-object imported audit identity changed")
            record["targets"].append({"module": name, "status": "passed", "source_sha256": target["source_sha256"],
                                      "audit_sha256": target["audit_sha256"], "object_sha256": same_hash,
                                      "trace_sha256": None, "canonical_replay_key": None,
                                      "endpoint_axioms": axioms})
            postcheck()
        need(len(record["targets"]) == 1 and len(record["stages"]) == 3
             and record["native_processes_started"] == 3 and record["native_launch_attempts"] == 3
             and len(objects) == 1 and sum(len(t["endpoint_axioms"]) for t in record["targets"]) == 1
             and [(r["module"], r["stage"]) for r in record["stages"]] ==
             [(t["module"], stage_name) for t in targets for stage_name in ("compile", "official_replay", "imported_audit")],
             "Exact one-module/one-endpoint/three-stage scope differs")
        record["status"] = "passed"
        record["acceptance_scope"] = "Only the new Sixteen full-type endpoint. The original56 global objects and two admitted finite/bridge objects are unchanged accepted inputs; no old proof process, ledger or canonical key is created."
        save()
        return 0
    except Exception as exc:
        record["status"], record["failure"] = "failed", str(exc)
        if plan is not None:
            try:
                record["failure_postcheck"] = preservation_state()
            except Exception as extra:
                record["failure_postcheck"] = {"status": "failed", "failure": str(extra)}
        save()
        raise


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Exactly24 original-object checks in a previously unverified current context; no source build."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time
import zipfile

SCHEMA = "p196-r64-r92-context-compatibility-gate-v1"
TARGETS = (
    ("P196.Actual196NongrowthAdjacency.Incoming1711FourthLower", "8180a2e886aa306a526343263a2ef7b159c7403a6843ec5a105cb1a6dfa34077"),
    ("P196.Actual196NongrowthAdjacency.OuterElevenSupport", "5ef45cccd1477510c75a5c1cd031e2b81438f885145c3cf75d7bbb314b6f6dae"),
    ("P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport", "9b6a15fda89cdb9e9cc4d673354087eb726a8507bde08a7c9a29d730fb6a839c"),
    ("P196.Actual196NongrowthAdjacency.OuterElevenHistory", "ddeb91540d7cbc71884868ad22233a97c78f3ee37e276cef26594cf58df4d2ec"),
    ("P196.Actual196NongrowthAdjacency.OuterElevenConsequence", "bb0441786a1e9ad028a807abf01992e152593df748ef6860f8034ffcd157464a"),
    ("P196.Direct196Nongrowth.OuterOneSupportScalar", "d9296675753264a0611131356af9ecfe186be6b5a3c5203d09ad44d19575e29b"),
    ("P196.Direct196Nongrowth.OuterOneSupportWitness", "94210810d50d9c631c000cb4146e67d3a622f6b658011f1d01307300c6670db4"),
    ("P196.Direct196Nongrowth.OuterOneSupport", "8531ce0a65c054957643da735060fec6f2650e47c6e76e5f51b300591d806afa"),
    ("P196.Actual196NongrowthAdjacency.OuterElevenSecondThree", "14b6770d6e81828569ca2b0667f3ff4e59bdcd74ce03b6cc3cdc5c1dc7ea0ca0"),
    ("P196.Actual196NongrowthAdjacency.OuterElevenTrace36", "2cc596527d8f36211870c01a17dc659d69ccf1a3ada0b6bc163c0c82a91fb022"),
    ("P196.Actual196NongrowthAdjacency.SuccessorPrefix1716", "05e825cb8991dfbeee05be6f39a3b58f0afec494c5acd63525aab95833e9e20d"),
    ("P196.Actual196NongrowthAdjacency.OuterElevenResidualComposition", "b8f958e2bd2f566a46f2a58f1273b38d61f0698437fadc5fe210dea8ae5c6987"),
    ("P196.Actual196NongrowthAdjacency.OuterElevenZeroThird", "dd7dea4f58c61fff501ca66d41ba9e20da0780f4df4255cd76b884fd3fe2085f"),
    ("P196.Actual196NongrowthAdjacency.OuterElevenZeroThirdProjection", "dd5ab3fb19351dd170e58edf7e3e57ecd55536ff5cf76f00867050d63a156d0b"),
    ("P196.Actual196NongrowthAdjacency.OuterElevenTrace27FourthScalar", "02c3775860c2c024ccdce2ce2d199db57e8af324a9e4706566adb95346cd35c9"),
    ("P196.Actual196NongrowthAdjacency.OuterElevenTrace27FourthProjection", "10f38af7af32ca142c41a3a5bc55cf40a1c89e7b6fb6e5db7faf915f6b4324a7"),
    ("P196.Actual196NongrowthAdjacency.OuterElevenZeroElevenScalar", "a34a936ecec1015e32b72d0f86bcf9474bedc70aacd9547b244ad9cda5143203"),
    ("P196.Actual196NongrowthAdjacency.OuterElevenZeroElevenExclusion", "c241c5082af1c59cc3dfb791f5d1f6004b839092b1c4aa8f6badc905b0fefac2"),
    ("P196.Direct196Nongrowth.OuterOne17159Fifth", "1c8c5e08867797c5bf2d5cc5f0ca79433d510cb6db36674e3158fb17fe0db14f"),
    ("P196.Direct196Nongrowth.Prefix10690Ancestry", "3f2819e3849dc0b5fb050b0eba8f3bfdb52a4a16b4b70484d5afbcefc0b5a48c"),
    ("P196.Direct196Nongrowth.Prefix17159RemainingAncestry", "39cd4ecd3ff0e4c9c02518cfd1a09287cdddba221832aad6c4db5208521ed7b4"),
    ("P196.Direct196Nongrowth.Prefix17159AfterFive", "a848478185eb11fd4fe341caa5392edd38362f943dc4aadb612282e34c30c9cf"),
    ("P196.Direct196Nongrowth.OuterOneExtremal", "6df3fa65cac1d5f099068eb07af7f5043350338932c2803aaccd9387077d5f05"),
    ("P196.Actual196NongrowthAdjacency.OuterElevenActual196Residual", "7d6943cb5530f0a517c32f763e9af7e5049b4e6b55900da9f82829b4df6fbd4a"),
)
MODULES = (
    "P196.Drafts.Agent3TwoHistory.InverseFibers",
    "P196.Actual196NongrowthAdjacency.Basic",
    "P196.Drafts.Agent3PrefixContraction.PathCounts",
    "P196.Drafts.Agent3TwoHistory.WordBridge",
    "P196.Foundations.LychrelDigitSums",
    "P196.Actual196NongrowthAdjacency.Profiles",
    "P196.Actual196NongrowthAdjacency.Incoming1000Prefix",
    "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction",
    "P196.Actual196NongrowthAdjacency.Incoming1711FourthLower",
    "P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix",
    "P196.Actual196NongrowthAdjacency.OuterElevenSupport",
    "P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport",
    "P196.Actual196NongrowthAdjacency.OuterElevenHistory",
    "P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn",
    "P196.Actual196NongrowthAdjacency.OuterElevenConsequence",
    "P196.Direct196Nongrowth.OuterOneSupportScalar",
    "P196.Direct196Nongrowth.OuterOneSupportWitness",
    "P196.Direct196Nongrowth.OuterOneSupport",
    "P196.Actual196NongrowthAdjacency.OuterElevenSecondThree",
    "P196.Actual196NongrowthAdjacency.OuterElevenForwardPrefix",
    "P196.Actual196NongrowthAdjacency.OuterElevenTrace36",
    "P196.Actual196NongrowthAdjacency.SuccessorPrefix1716",
    "P196.Actual196NongrowthAdjacency.OuterElevenResidualComposition",
    "P196.Actual196NongrowthAdjacency.OuterElevenZeroThird",
    "P196.Actual196NongrowthAdjacency.OuterElevenZeroThirdProjection",
    "P196.Actual196NongrowthAdjacency.OuterElevenTrace27FourthScalar",
    "P196.Actual196NongrowthAdjacency.OuterElevenTrace27FourthProjection",
    "P196.Actual196NongrowthAdjacency.OuterElevenZeroElevenScalar",
    "P196.Actual196NongrowthAdjacency.OuterElevenZeroElevenExclusion",
    "P196.Direct196Nongrowth.OuterOne17159Fifth",
    "P196.Direct196Nongrowth.Prefix10690Ancestry",
    "P196.Direct196Nongrowth.Prefix17159RemainingAncestry",
    "P196.Direct196Nongrowth.Prefix17159AfterFive",
    "P196.Direct196Nongrowth.OuterOneExtremal",
    "P196.Actual196NongrowthAdjacency.OuterElevenActual196Residual",
)
FILES = ["run_context.py","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","runtime_manifest.json","CONTEXT_PLAN.json","INPUTS35.json","ORIGINAL_PHYSICAL35.json","CURRENT212_INPUT_BINDINGS.json","ORIGINAL_RUNTIME_EVIDENCE.json","NATIVE_CLAIM.json","INDEPENDENT_CONTROL_REVIEW.json"]

def digest(path):
    import hashlib
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def regular(path):
    return path.is_file() and not path.is_symlink() and path.resolve(strict=True) == path

def load_helper(packet, name):
    spec = importlib.util.spec_from_file_location("r64_r92_" + name, packet / (name + ".py"))
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module

def prepare(packet, pins):
    need = lambda ok, msg: None if ok else (_ for _ in ()).throw(RuntimeError(msg))
    need(pins.get("schema") == SCHEMA and pins.get("purpose") == "original24_current_context_replay_only",
         "Exact context schema/purpose mismatch")
    need(set(pins.get("files", {})) == set(FILES), "Exact frozen payload set differs")
    frozen = {str(packet / "gate_pins.json"): digest(packet / "gate_pins.json")}
    for name, expected in pins["files"].items():
        path = packet / name
        need(regular(path) and digest(path) == expected, "Frozen context input mismatch: " + name)
        frozen[str(path)] = expected
    need(Path(__file__).resolve() == packet / "run_context.py", "Controller outside frozen packet")
    scope = {"context_modules": 35, "current_boundary_modules": 11,
             "official_replay_modules": [n for n, _ in TARGETS],
             "new_source_compilations": 0, "new_theorem_credit": 0,
             "canonical_key_updates": 0, "native_process_limit": 24}
    need(pins.get("native_scope") == scope, "Exact24 context replay scope differs")
    need(tuple(pins.get("expected_modules", ())) == MODULES, "Exact35 module order differs")
    review = json.loads((packet / "INDEPENDENT_CONTROL_REVIEW.json").read_text())
    need(review.get("schema") == 1 and
         review.get("status") == "PASS_R92_PHYSICAL24_CONTEXT_CONTROL_REVIEW_INACTIVE",
         "Exact independent control approval missing")
    need(review.get("approved_scope") == scope and
         review.get("approved_runtime_inventory_sha256") == pins["runtime"]["inventory"]["sha256"],
         "Independent context/runtime approval differs")
    approved_inputs = {name: value for name, value in pins["files"].items()
                       if name != "INDEPENDENT_CONTROL_REVIEW.json"}
    need(review.get("approved_immutable_input_sha256") == approved_inputs,
         "Independent immutable context input approval differs")
    for name in ("run_context.py", "runtime_helpers.py", "restore_imports.py",
                 "consumer_runtime_hydrate.py"):
        need(review.get("approved_code_sha256", {}).get(name) == pins["files"][name],
             "Independent executed/imported code approval differs: " + name)
    claim = json.loads((packet / "NATIVE_CLAIM.json").read_text())
    need(claim.get("taskId") == "p196-r64-r92-physical24-current-context-compatibility"
         and claim.get("agentNumber") == 64 and claim.get("owner") == "bowen"
         and claim.get("fence") == 1 and claim.get("status") == "active",
         "Original exact task/fence snapshot differs")
    plan = json.loads((packet / "CONTEXT_PLAN.json").read_text())
    need(plan.get("schema") == "p196-r64-r92-context-compatibility-plan-v1"
         and plan.get("status") == "PREPARED_NOT_EXECUTED"
         and plan.get("actual_result") is None and plan.get("native_activation") is False,
         "Historical context plan was relabelled")
    need(plan.get("topological_context") == list(MODULES)
         and plan.get("target_modules") == [n for n, _ in TARGETS]
         and plan.get("context_count") == 35 and plan.get("target_count") == 24
         and plan.get("planned_official_replays") == 24,
         "Plan graph/scope differs")
    need(all(plan.get(k) == 0 for k in
             ("old_source_compilations", "new_theorem_credit", "canonical_key_updates")),
         "Plan claims source compilation or theorem/key credit")
    need(plan.get("original_compiler_hash") is None and plan.get("original_fullStd") is None
         and plan.get("original_context_equivalence") == "UNVERIFIED",
         "Original unknown runtime fields must stay unknown")
    runtime_evidence = json.loads((packet / "ORIGINAL_RUNTIME_EVIDENCE.json").read_text())
    need(runtime_evidence.get("original_compiler_binary_sha256") is None
         and runtime_evidence.get("original_full_std_inventory") is None
         and runtime_evidence.get("current_runtime_binary_equality_inferred") is False,
         "Original runtime provenance was strengthened")
    need(pins["runtime"]["inventory"]["sha256"] ==
         "7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"
         and plan["current_runtime_inventory_sha256"] == pins["runtime"]["inventory"]["sha256"],
         "Current complete runtime inventory differs")
    manifest = json.loads((packet / "INPUTS35.json").read_text())
    original = json.loads((packet / "ORIGINAL_PHYSICAL35.json").read_text())
    need(manifest.get("schema") == "p196-r64-r92-original35-manifest-v1"
         and manifest.get("status") == "ORIGINAL_CUSTODY_CURRENT_CONTEXT_PENDING"
         and manifest.get("imports") == original.get("records"),
         "Exact original35 custody records differ")
    indexed = {r["module"]: r for r in manifest["imports"]}
    need(len(manifest["imports"]) == 35 and set(indexed) == set(MODULES),
         "Original35 input set differs")
    current = json.loads((packet / "CURRENT212_INPUT_BINDINGS.json").read_text())
    need(current.get("count") == 212 and len(current.get("imports", [])) == 212,
         "Original current212 metadata differs")
    ci = {r["module"]: r for r in current["imports"]}
    need(len(ci) == 212 and digest(packet / "CURRENT212_INPUT_BINDINGS.json") ==
         plan["current212_file_sha256"], "Current212 complete identity differs")
    boundary = []
    completed = set()
    for name in MODULES:
        r = indexed[name]
        need(re.fullmatch(r"P196(?:\.[A-Za-z_][A-Za-z0-9_]*)+", name) is not None,
             "Unsafe module name")
        for dep in r["imports"]:
            if dep.startswith("P196."):
                need(dep in completed, "Nonclosed/nontopological original35 graph")
            else:
                need(dep in ("Init", "Std", "Lean") or dep.startswith(("Init.", "Std.", "Lean.")),
                     "Unbound standard namespace")
        completed.add(name)
        need(r.get("new_acceptance") is False and r.get("new_ledger_membership") is False,
             "Historical original input relabelled")
        if r["current212_present"]:
            c = ci.get(name)
            need(c is not None and c["source"]["sha256"] == r["source_sha256"]
                 and c["object"]["sha256"] == r["object"]["sha256"]
                 and c["object"]["bytes"] == r["object"]["bytes"]
                 and c["imports"] == r["imports"], "Current boundary differs: " + name)
            boundary.append(name)
        else:
            need(name not in ci, "A pending object is already in the current212 set")
    need(len(boundary) == 11 and
         [(n, indexed[n]["object"]["sha256"]) for n in MODULES
          if not indexed[n]["current212_present"]] == list(TARGETS),
         "Exactly11 unchanged boundary inputs and24 targets required")
    archive = plan["original_archive"]
    need(archive == pins["original_archive"] and archive["id"] == 17807318139
         and archive["bytes"] == 35220883
         and archive["sha256"] == "0a703480e0a3326db74a280ed80350b461f113af792927c1037608ba4bf7917f",
         "Original artifact identity differs")
    return load_helper(packet, "runtime_helpers"), load_helper(packet, "restore_imports"), manifest, frozen

def restore_original35(packet, pins, manifest, import_root, evidence_root, frozen, helper):
    archive = Path(os.environ["P196_R64_R92_ORIGINAL_ARCHIVE"]).resolve(strict=True)
    expected = pins["original_archive"]
    if not regular(archive) or archive.stat().st_size != expected["bytes"] or digest(archive) != expected["sha256"]:
        raise RuntimeError("Original R92 ZIP identity mismatch")
    frozen[str(archive)] = expected["sha256"]
    import_root.mkdir(parents=True, exist_ok=False)
    evidence_root.mkdir(parents=True, exist_ok=False)
    source_dir = evidence_root / "sources"
    source_dir.mkdir()
    snapshot, graph, intake, links = {}, {}, [], {}
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        if len(names) != 695 or len(names) != len(set(names)):
            raise RuntimeError("Original ZIP member inventory differs")
        def original_bytes(spec):
            name = spec["path"]
            if not isinstance(name, str) or name.startswith("/") or ".." in Path(name).parts:
                raise RuntimeError("Noncanonical original member")
            zi = z.getinfo(name)
            if zi.is_dir() or zi.file_size != spec["bytes"]:
                raise RuntimeError("Original member size/type mismatch: " + name)
            data = z.read(name)
            if len(data) != spec["bytes"] or hashlib.sha256(data).hexdigest() != spec["sha256"]:
                raise RuntimeError("Original member digest mismatch: " + name)
            return data
        indexed = {r["module"]: r for r in manifest["imports"]}
        for name in MODULES:
            row = indexed[name]
            source_records = row["source_records"]
            if not source_records:
                raise RuntimeError("No original source body")
            source_bodies = [original_bytes(s) for s in source_records]
            body = source_bodies[0]
            if any(b != body for b in source_bodies) or hashlib.sha256(body).hexdigest() != row["source_sha256"]:
                raise RuntimeError("Original source aliases disagree: " + name)
            if helper.imports(body.decode("utf-8")) != row["imports"]:
                raise RuntimeError("Actual original import header differs: " + name)
            src = source_dir / helper.module_path(name, ".lean")
            src.parent.mkdir(parents=True, exist_ok=True)
            src.write_bytes(body)
            os.chmod(src, 0o644)
            frozen[str(src)] = row["source_sha256"]
            relative = helper.module_path(name, ".olean").as_posix()
            obj = import_root / relative
            obj.parent.mkdir(parents=True, exist_ok=True)
            obj.write_bytes(original_bytes(row["object"]))
            os.chmod(obj, 0o644)
            snapshot[relative] = row["object"]["sha256"]
            links[relative] = {"target": str(obj), "object_sha256": row["object"]["sha256"]}
            graph[name] = [d for d in row["imports"] if helper.project(d)]
            if row["trace"] is not None:
                trace = evidence_root / "original_traces" / helper.module_path(name, ".trace")
                trace.parent.mkdir(parents=True, exist_ok=True)
                trace.write_bytes(original_bytes(row["trace"]))
                frozen[str(trace)] = row["trace"]["sha256"]
            intake.append({"module": name, "source_sha256": row["source_sha256"],
                           "object_sha256": row["object"]["sha256"], "imports": row["imports"],
                           "original_acceptance_kind": row["original_acceptance_kind"],
                           "original_provider_replay_key": row["original_provider_replay_key"],
                           "current212_present": row["current212_present"],
                           "new_theorem_credit": False, "new_ledger_membership": False})
    receipt = {"schema": "p196-r64-r92-original35-restoration-v1",
               "status": "EXACT_BYTES_RESTORED_CONTEXT_STILL_PENDING",
               "original_archive": expected, "modules": intake,
               "context_modules": 35, "pending_replay_modules": 24,
               "source_or_object_mutation": False, "canonical_key_updates": 0}
    intake_path = evidence_root / "intake.json"
    intake_path.write_text(json.dumps(receipt, indent=2) + "\n")
    frozen[str(intake_path)] = digest(intake_path)
    return snapshot, links, graph, receipt

def main():
    if len(sys.argv) != 3:
        raise RuntimeError("Usage: run_context.py PACKET NEW_WORK_DIRECTORY")
    packet = Path(sys.argv[1]).resolve(strict=True)
    pins = json.loads((packet / "gate_pins.json").read_text())
    if pins.get("enabled") is not True:
        print(json.dumps({"status": "disabled", "native_processes_started": 0}), flush=True)
        return 2
    helper, restorer, manifest, frozen = prepare(packet, pins)
    work = Path(sys.argv[2]).absolute()
    import_root = Path(os.environ["P196_R64_R92_IMPORT_ROOT"]).absolute()
    if (work.resolve() != work or import_root.resolve() != import_root or work == import_root
        or work in import_root.parents or import_root in work.parents
        or packet == work or packet in work.parents or work in packet.parents
        or packet == import_root or packet in import_root.parents or import_root in packet.parents):
        raise RuntimeError("Compatibility objects require a separate canonical physical root")
    work.mkdir(parents=True, exist_ok=False)
    source_root, object_root, output = work / "lean", work / "objects", work / "evidence"
    for path in (source_root, object_root, output):
        path.mkdir()
    record = {"schema": "p196-r64-r92-context-replay-receipt-v1", "status": "running",
        "source_commit": os.environ.get("GITHUB_SHA"), "gate_pins_sha256": digest(packet / "gate_pins.json"),
        "native_processes_started": 0, "native_launch_attempts": 0, "stages": [],
        "old_source_compilations": 0, "new_theorem_credit": 0, "canonical_key_updates": 0,
        "original_archive": pins["original_archive"], "original_compiler_binary_sha256": None,
        "original_full_std_inventory": None, "original_unknown_runtime_fields_preserved": True,
        "current_boundary_modules": 11, "completed_original_context_targets": 0,
        "pending_original_context_targets": 24}
    links, runtime_context, snapshot = None, None, None
    def save():
        (output / "run.json").write_text(json.dumps(record, indent=2) + "\n")
    def check():
        state = helper.check_state(object_root, links, {}, frozen)
        state["runtime"] = helper.verify_runtime_inventory(*runtime_context)
        if restorer.verify_unchanged(import_root, snapshot) is not True:
            raise RuntimeError("Restored-object guard did not return exact success")
        state["restored_objects"] = {"status": "passed", "object_count": len(snapshot)}
        state["guard_scope"] = "Original35 byte identity; helper accepted_import_count is not a current-context acceptance claim."
        if state["runtime"]["status"] != "passed":
            state["status"] = "failed"
        record["latest_postcheck"] = state
        save()
        if state["status"] != "passed":
            raise RuntimeError("Compatibility source/object/link/runtime identity changed")
        return state
    save()
    try:
        evidence_root = output / "imports"
        snapshot, links, graph, intake = restore_original35(
            packet, pins, manifest, import_root, evidence_root, frozen, helper)
        expected_snapshot = {r["module"].replace(".", "/") + ".olean": r["object"]["sha256"]
                             for r in manifest["imports"]}
        if snapshot != expected_snapshot:
            raise RuntimeError("Restored context differs from exact original35")
        restorer.freeze_imports(import_root)
        affected = [n for n, _ in TARGETS]
        record["selected_object_hashes"] = snapshot
        record["selected_source_hashes"] = {r["module"]: r["source_sha256"] for r in intake["modules"]}
        record["source_graph"], record["intake_sha256"] = graph, digest(evidence_root / "intake.json")
        record["selected_object_links"], record["affected_consumers"] = links, affected
        record["original_acceptance_provenance"] = intake["modules"]
        helper.install_links(object_root, links)
        runtime_root = Path(os.environ["P196_R64_R92_RUNTIME_ROOT"]).resolve(strict=True)
        sysroot = Path(os.environ["LEAN_SYSROOT"]).resolve(strict=True)
        checker = Path(os.environ["P196_R64_R92_CHECKER"]).resolve(strict=True)
        if (sysroot != runtime_root / "toolchain" or checker != runtime_root / "checker/.lake/build/bin/lean4checker"):
            raise RuntimeError("Compiler/checker must belong to the complete pinned runtime")
        if runtime_root == work or runtime_root in work.parents or work in runtime_root.parents:
            raise RuntimeError("Runtime must remain physically separate")
        runtime = pins["runtime"]
        for path, expected in ((sysroot / "bin/lean", runtime["compiler_sha256"]),
            (sysroot / "lib/lean/libleanshared.so", runtime["libleanshared_sha256"]),
            (checker, runtime["checker_binary_sha256"])):
            if not regular(path) or digest(path) != expected:
                raise RuntimeError("Pinned runtime executable/library mismatch")
            frozen[str(path)] = expected
        runtime_context = helper.prepare_runtime_inventory(packet, runtime, runtime_root, output)
        env = dict(os.environ, LEAN_PATH=str(import_root), LEAN_NUM_THREADS="1")
        record["lean_path"], record["runtime"] = str(import_root), runtime
        record["before_native"] = check()
        for index, (module, expected) in enumerate(TARGETS, 1):
            check()
            log = output / (str(index).zfill(2) + "-compatibility-replay.log")
            row = {"module": module, "command": [str(checker), module], "cwd": str(source_root),
                   "log": log.name, "status": "running", "object_sha256_before": expected}
            record["stages"].append(row)
            record["native_launch_attempts"] += 1
            save()
            started = time.monotonic()
            try:
                with log.open("wb") as stream:
                    proc = subprocess.Popen(row["command"], cwd=source_root, env=env, stdout=stream,
                                            stderr=subprocess.STDOUT, preexec_fn=helper.limits)
                    record["native_processes_started"] += 1
                    save()
                    try:
                        row["returncode"] = proc.wait(timeout=helper.WALL_SECONDS)
                    except subprocess.TimeoutExpired:
                        os.killpg(proc.pid, signal.SIGKILL)
                        proc.wait()
                        row["returncode"], row["timeout"] = 124, True
            except OSError as exc:
                row["returncode"], row["launch_error"] = None, str(exc)
            row["seconds"], row["log_sha256"] = time.monotonic() - started, digest(log)
            row["object_sha256_after"] = digest(import_root / helper.module_path(module, ".olean"))
            row["status"] = "passed" if row["returncode"] == 0 else "failed"
            row["postcheck"] = check()
            save()
            print(json.dumps(row), flush=True)
            if row["returncode"] != 0 or row["object_sha256_after"] != expected:
                raise RuntimeError("Actual compatibility replay failed: " + module)
            record["completed_original_context_targets"] += 1
            record["pending_original_context_targets"] = 24 - record["completed_original_context_targets"]
            save()
        if (record["native_processes_started"] != 24 or record["native_launch_attempts"] != 24
            or len(record["stages"]) != 24
            or record["completed_original_context_targets"] != 24
            or record["pending_original_context_targets"] != 0):
            raise RuntimeError("Unexpected native execution count")
        record["final_postcheck"] = check()
        record["status"] = "passed"
        record["context_compatibility"] = {"status": "accepted_original24_in_current_context",
            "selected_objects": snapshot, "affected_consumers": [n for n, _ in TARGETS],
            "original_keys_relabelled": False,
            "scope": "Exactly24 original objects replayed under the pinned current full runtime and unchanged11-object boundary; all35 original source/object identities remain exact.",
            "current_runtime_inventory_sha256": pins["runtime"]["inventory"]["sha256"],
            "original_runtime_fields_remain_unknown": True, "new_theorem_credit": 0,
            "old_source_compilations": 0, "canonical_key_updates": 0}
        save()
        return 0
    except Exception as exc:
        record["status"], record["failure"] = "failed", str(exc)
        if links is not None:
            try:
                record["failure_postcheck"] = helper.check_state(object_root, links, {}, frozen)
                if runtime_context is not None:
                    record["failure_runtime_postcheck"] = helper.verify_runtime_inventory(*runtime_context)
            except Exception as extra:
                record["failure_guard_error"] = str(extra)
        save()
        raise

if __name__ == "__main__":
    sys.exit(main())

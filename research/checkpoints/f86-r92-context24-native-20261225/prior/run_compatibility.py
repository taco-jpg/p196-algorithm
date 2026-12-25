#!/usr/bin/env python3
"""Exactly two official SAME-object compatibility replays; no source builds."""
import importlib.util
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import time

SCHEMA = "p196-r71-head3-context-compatibility-gate-v1"
TARGETS = (
 ("P196.Direct196Nongrowth.IncomingNineEighteen", "63bbc8a21eef858f5f55dcc017794912eeafc7a0142be25876551f3b6659417c"),
 ("P196.Actual196NongrowthAdjacency.OneNineGrowthHead", "e07fcfc2668d1ea63c10ff50355871d0376c4ab918d6c72babf8175f86d89efc"),
)
VARIANTS = {
 "P196.Agent1PeriodicEighteenReturn.RunAncestry": "172e717a0ebb6af04ff14634b727a95867a9973236606f6b6bdc4ea2ff291cf2",
 "P196.Drafts.Agent106RunBirths.OverflowBirths": "af4493ef576ed0a40ab7bad99da4bb8a0353cf2009cc2d873252512c5a05007a",
}
MODULES = (
 "P196.Foundations.LychrelDigitSums",
 "P196.Agent1PeriodicEighteenReturn.RunAncestry",
 "P196.Drafts.Agent106RunBirths.ModuleAttempt01",
 "P196.Drafts.Agent106RunBirths.OverflowBirths",
 "P196.Direct196Nongrowth.IncomingNineEighteen",
 "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction",
 "P196.Actual196NongrowthAdjacency.OneNineGrowthHead",
)
FILES = {"run_compatibility.py", "run_gate.py", "restore_imports.py", "compatibility_inputs.json",
         "compatibility-plan.json", "consumer_runtime_hydrate.py", "runtime_manifest.json", "scope_review.json"}

def digest(path):
    import hashlib
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def regular(path):
    return path.is_file() and not path.is_symlink() and path.resolve(strict=True) == path

def load_helper(packet, name):
    spec = importlib.util.spec_from_file_location("r71_" + name, packet / (name + ".py"))
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module

def prepare(packet, pins):
    if pins.get("schema") != SCHEMA or pins.get("purpose") != "same_object_compatibility_replay_only":
        raise RuntimeError("Exact compatibility schema/purpose mismatch")
    if set(pins.get("files", {})) != FILES:
        raise RuntimeError("Exact compatibility file set differs")
    frozen = {str(packet / "gate_pins.json"): digest(packet / "gate_pins.json")}
    for name, expected in pins["files"].items():
        path = packet / name
        if not regular(path) or digest(path) != expected:
            raise RuntimeError("Frozen compatibility input mismatch: " + name)
        frozen[str(path)] = expected
    if Path(__file__).resolve() != packet / "run_compatibility.py":
        raise RuntimeError("Compatibility controller is outside frozen packet")
    if pins.get("native_scope") != {"official_replay_modules": [n for n, _ in TARGETS],
        "new_source_compilations": 0, "new_theorem_credit": 0, "native_process_limit": 2}:
        raise RuntimeError("Bounded two-consumer native scope differs")
    if tuple(pins.get("expected_modules", ())) != MODULES:
        raise RuntimeError("Exact seven-module context differs")
    plan = json.loads((packet / "compatibility-plan.json").read_text())
    if (plan.get("schema") != "p196-r71-head3-context-compatibility-plan-v1"
        or plan.get("status") != "PREPARED_NOT_EXECUTED" or plan.get("compatibility_result") is not None
        or plan.get("head_closure_module_count") != 7 or plan.get("new_global_three_nine_scope_unchanged") is not True):
        raise RuntimeError("Original reviewed compatibility plan differs")
    selected = {r["module"]: r["chosen_object_sha256"] for r in plan["chosen_variants"]}
    consumers = [(r["module"], r["object"]["sha256"]) for r in plan["affected_reused_consumers"]]
    if selected != VARIANTS or consumers != list(TARGETS):
        raise RuntimeError("Selected variants or affected consumer objects differ")
    manifest = json.loads((packet / "compatibility_inputs.json").read_text())
    if (manifest.get("schema") != "p196-r71-head3-compatibility-provider-manifest-v1"
        or manifest.get("enabled") is not True or manifest.get("status") != "PREPARED_NOT_ACCEPTED"
        or manifest.get("original_context_compatibility") != "UNVERIFIED"
        or manifest.get("compatibility_receipt") is not None):
        raise RuntimeError("Compatibility input restoration disabled or already relabelled")
    indexed = {r["module"]: r for r in manifest["imports"]}
    if len(manifest["imports"]) != 7 or set(indexed) != set(MODULES):
        raise RuntimeError("Input manifest seven-module set differs")
    for module, expected in dict(TARGETS + tuple(VARIANTS.items())).items():
        if indexed[module]["object"]["sha256"] != expected:
            raise RuntimeError("Original selected object changed: " + module)
    if pins.get("original_strong_context_sha256") != plan["strong_entry_context_preserved"]["closure_sha256"]:
        raise RuntimeError("Original StrongEntry185 context binding differs")
    return load_helper(packet, "run_gate"), load_helper(packet, "restore_imports"), manifest, frozen

def main():
    if len(sys.argv) != 3:
        raise RuntimeError("Usage: run_compatibility.py PACKET NEW_WORK_DIRECTORY")
    packet = Path(sys.argv[1]).resolve(strict=True)
    pins = json.loads((packet / "gate_pins.json").read_text())
    if pins.get("enabled") is not True:
        print(json.dumps({"status": "disabled", "native_processes_started": 0}), flush=True)
        return 2
    helper, restorer, manifest, frozen = prepare(packet, pins)
    work = Path(sys.argv[2]).absolute()
    import_root = Path(os.environ["P196_R71_IMPORT_ROOT"]).absolute()
    cache_root = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True) / "r71-compatibility-cache"
    if (work.resolve() != work or import_root.resolve() != import_root or work == import_root
        or work in import_root.parents or import_root in work.parents):
        raise RuntimeError("Compatibility objects require a separate canonical physical root")
    work.mkdir(parents=True, exist_ok=False)
    source_root, object_root, output = work / "lean", work / "objects", work / "evidence"
    for path in (source_root, object_root, output):
        path.mkdir()
    record = {"schema": "p196-r71-two-consumer-context-receipt-v1", "status": "running",
        "source_commit": os.environ.get("GITHUB_SHA"), "gate_pins_sha256": digest(packet / "gate_pins.json"),
        "native_processes_started": 0, "native_launch_attempts": 0, "stages": [],
        "old_source_compilations": 0, "new_theorem_credit": 0, "canonical_key_updates": 0,
        "global_three_nine_accepted": False, "original_strong_context_sha256": pins["original_strong_context_sha256"]}
    links, runtime_context, snapshot = None, None, None
    def save():
        (output / "run.json").write_text(json.dumps(record, indent=2) + "\n")
    def check():
        state = helper.check_state(object_root, links, {}, frozen)
        state["runtime"] = helper.verify_runtime_inventory(*runtime_context)
        if restorer.verify_unchanged(import_root, snapshot) is not True:
            raise RuntimeError("Restored-object guard did not return exact success")
        state["restored_objects"] = {"status": "passed", "object_count": len(snapshot)}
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
        snapshot = restorer.restore_compatibility_inputs(packet, cache_root, import_root, evidence_root)
        links, graph, intake = helper.bind_compatibility_inputs(import_root, evidence_root, snapshot, MODULES, frozen)
        expected_snapshot = {r["module"].replace(".", "/") + ".olean": r["object"]["sha256"]
                             for r in manifest["imports"]}
        if snapshot != expected_snapshot:
            raise RuntimeError("Actual context differs from reviewed seven objects")
        affected = []
        for module in MODULES:
            if module not in VARIANTS and any(n in VARIANTS or n in affected for n in graph[module]):
                affected.append(module)
        if affected != [n for n, _ in TARGETS]:
            raise RuntimeError("Recomputed affected consumer cone differs")
        record["selected_object_hashes"] = snapshot
        record["selected_source_hashes"] = {r["module"]: r["source_sha256"] for r in intake["modules"]}
        record["source_graph"], record["intake_sha256"] = graph, digest(evidence_root / "intake.json")
        record["selected_object_links"], record["affected_consumers"] = links, affected
        helper.install_links(object_root, links)
        runtime_root = Path(os.environ["P196_R71_RUNTIME_ROOT"]).resolve(strict=True) / "runtime"
        sysroot = Path(os.environ["LEAN_SYSROOT"]).resolve(strict=True)
        checker = Path(os.environ["P196_R71_CHECKER"]).resolve(strict=True)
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
        if record["native_processes_started"] != 2 or record["native_launch_attempts"] != 2:
            raise RuntimeError("Unexpected native execution count")
        record["final_postcheck"] = check()
        record["status"] = "passed"
        record["context_compatibility"] = {"status": "accepted_same_object_context",
            "selected_objects": snapshot, "affected_consumers": [n for n, _ in TARGETS],
            "original_keys_relabelled": False,
            "scope": "Exactly selected seven-module context; StrongEntry185 variants unchanged."}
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

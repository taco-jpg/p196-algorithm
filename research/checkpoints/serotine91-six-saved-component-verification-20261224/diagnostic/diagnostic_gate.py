#!/usr/bin/env python3
"""One source-preserving diagnostic compile. This driver grants no proof acceptance."""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import sys

sys.dont_write_bytecode = True
BRANCH = "research/serotine91-six-saved-component-verify-20261224"
MODULE = "P196.Direct196Nongrowth.NeighborSixSavedComponent"
HEADER = "set_option maxHeartbeats 0\n"

def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    obj = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj

def checked_file(path, pin):
    if path.is_symlink() or not path.is_file():
        raise ValueError("Unsafe or missing frozen file: " + str(path))
    if path.stat().st_size != pin["bytes"] or digest(path) != pin["sha256"]:
        raise ValueError("Frozen file identity differs: " + str(path))

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packet", type=Path, required=True)
    parser.add_argument("--expected-control", required=True)
    parser.add_argument("--config", type=Path, required=True)
    parser.add_argument("--expected-diagnostic", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    packet, config_path, output = args.packet.resolve(), args.config.resolve(), args.output.resolve()
    if digest(config_path) != args.expected_diagnostic:
        raise ValueError("Diagnostic configuration differs")
    config = json.loads(config_path.read_text())
    if config["schema"] != "p196-r91-six-component-diagnostic-v1":
        raise ValueError("Diagnostic schema differs")
    if config["scope"] != {"new_compiler_invocations": 1, "new_replays": 0,
                           "new_imported_audits": 0, "old_native_calls": 0,
                           "accepted_endpoints": [], "proof_acceptance_credit": 0}:
        raise ValueError("Only one nonaccepting diagnostic compile is permitted")
    root = config_path.parent.parent
    for name, pin in config["controllers"].items():
        checked_file(root / name, pin)
    checked_file(root / config["source_after"]["path"], config["source_after"])
    if os.environ.get("GITHUB_ACTIONS") != "true" or os.environ.get("GITHUB_REF_NAME") != BRANCH:
        raise ValueError("Only the assigned isolated hosted branch may execute")
    if output.exists():
        raise ValueError("Each diagnostic attempt needs a fresh directory")
    output.mkdir(parents=True, mode=0o700)
    h = load("r91_component_diagnostic_stage_helper", packet / "successor_gate.py")
    policy = load("r91_component_diagnostic_source_policy", packet / "lean_source.py")
    record = None
    try:
        # Reuse the entire unchanged, previously reviewed preparation-only gate.
        gate = load("r91_component_original_preflight", packet / "component_gate.py")
        old_argv = sys.argv
        sys.argv = [str(packet / "component_gate.py"), "--packet", str(packet),
                    "--expected-control", args.expected_control,
                    "--output", str(output / "validated"), "--prepare-only"]
        try:
            h.require(gate.main() == 0, "Original preflight failed")
        finally:
            sys.argv = old_argv
        control = json.loads((packet / "control.json").read_text())
        h.require(control["modules"][0]["module"] == MODULE, "Wrong first module")
        work = output / "validated/work"
        source = work / (MODULE.replace(".", "/") + ".lean")
        obj = source.with_suffix(".olean")
        original = source.read_bytes()
        checked_file(source, config["source_before"])
        diagnostic = (root / config["source_after"]["path"]).read_bytes()
        h.validate_source(diagnostic, policy, ["P196.Agent104P620Witness.PrefixInverse", "P196.Agent104P620Witness.PrefixCertificate"])
        text = diagnostic.decode()
        options = config["instrumentation"]["options"]
        # Erasure alone cannot detect a marker inserted inside an expression.
        original_text = original.decode()
        declarations = list(re.finditer(
            r"^(?:private )?(?:def|theorem) ([A-Za-z_][A-Za-z_0-9]*)",
            original_text, re.MULTILINE))
        markers = config["instrumentation"]["markers"]
        h.require(len(declarations) == len(markers) == 10, "Declaration-marker count differs")
        pieces, cursor = [], 0
        for index, (declaration, marker) in enumerate(zip(declarations, markers)):
            name = declaration.group(1)
            label = "R91_COMPONENT_BEFORE:" + str(index).zfill(3) + ":" + name
            marker_text = '#check "' + label + '"\n\n'
            h.require(marker["name"] == name and marker["label"] == label
                      and marker["text"] == marker_text, "Marker name/order differs")
            position = declaration.start()
            opening = original_text.rfind("/-", 0, position)
            closing = original_text.rfind("-/", 0, position)
            if (opening >= 0 and original_text.startswith("/--", opening)
                    and closing > opening and not original_text[closing + 2:position].strip()):
                position = opening
            h.require(position >= cursor and
                      (position == 0 or original_text[position - 1] == "\n"),
                      "Marker does not start at an ordered top-level command boundary")
            pieces.append(original_text[cursor:position])
            pieces.append(marker_text)
            cursor = position
        pieces.append(original_text[cursor:])
        expected = "".join(pieces).replace(HEADER, HEADER + "\n" + options, 1)
        expected += '\n#check "R91_COMPONENT_END"\n'
        h.require(expected.encode() == diagnostic,
                  "Diagnostic is not the exact command-boundary instrumentation")
        h.require(text.count(HEADER + "\n" + options) == 1, "Diagnostic option block differs")
        restored = text.replace(HEADER + "\n" + options, HEADER, 1)
        for marker in config["instrumentation"]["markers"]:
            h.require(restored.count(marker["text"]) == 1, "Diagnostic marker differs")
            restored = restored.replace(marker["text"], "", 1)
        ending = '\n#check "R91_COMPONENT_END"\n'
        h.require(restored.endswith(ending), "Final diagnostic marker missing")
        restored = restored[:-len(ending)]
        h.require(restored.encode() == original, "Instrumentation changed original mathematical bytes")
        h.require(config["invariants"]["limits"] == h.LIMITS, "Resource limits differ")
        h.require(not obj.exists(), "A diagnostic target object already exists")
        (output / "original-source.lean").write_bytes(original)
        source.write_bytes(diagnostic)
        checked_file(source, config["source_after"])
        audit = output / "ImportedAudit.lean"
        audit.write_bytes((packet / control["modules"][0]["audit_path"]).read_bytes())
        evidence = output / "evidence"
        evidence.mkdir()
        reuse = {"original_dependencies": control["dependencies"],
                 "dependency_compilations": 0, "dependency_replays": 0,
                 "source_instrumentation_only": True, "proof_acceptance_credit": 0}
        h.save(evidence / "dependency-reuse.json", reuse)
        h.save(output / "control.json", control)
        h.save(output / "diagnostic.json", config)
        snapshots = {str(packet / "control.json"): args.expected_control,
                     str(config_path): args.expected_diagnostic,
                     str(source): config["source_after"]["sha256"],
                     str(audit): digest(audit),
                     str(evidence / "dependency-reuse.json"): digest(evidence / "dependency-reuse.json")}
        for rel, pin in control["files"].items():
            snapshots[str(packet / rel)] = pin["sha256"]
            if rel.startswith("work/") and (output / "validated" / rel) != source:
                snapshots[str(output / "validated" / rel)] = pin["sha256"]
        for name, pin in config["controllers"].items():
            snapshots[str(root / name)] = pin["sha256"]
        rt = Path("/workspace/scratch/ffba608bf883/native_runtime")
        args.compiler = rt / "runtime/toolchain/bin/lean"
        args.checker = rt / "runtime/checker/.lake/build/bin/lean4checker"
        args.runtime_receipt = rt / "export_evidence/export_receipt.json"
        h.validate_runtime(args, control)
        stdbuf = shutil.which("stdbuf")
        h.require(stdbuf is not None, "GNU stdbuf is required for persistent diagnostic output")
        stdbuf = str(Path(stdbuf).resolve())
        h.require(not os.environ.get("LD_PRELOAD"), "Unexpected preexisting preload")
        # This utility changes C stream buffering only. Its bytes are retained as provenance.
        wrapper = {"path": stdbuf, "sha256": digest(stdbuf),
                   "bytes": Path(stdbuf).stat().st_size, "arguments": ["-o0", "-e0"],
                   "mechanism": "GNU coreutils setvbuf _IONBF, then execvp the pinned compiler",
                   "proof_acceptance_credit": 0}
        candidates = [Path("/usr/libexec/coreutils/libstdbuf.so"),
                      Path("/usr/lib/x86_64-linux-gnu/coreutils/libstdbuf.so"),
                      Path("/usr/lib/coreutils/libstdbuf.so")]
        wrapper["available_libstdbuf_files"] = [
            {"path": str(p), "bytes": p.stat().st_size, "sha256": digest(p)}
            for p in candidates if p.is_file()]
        h.require(wrapper["available_libstdbuf_files"], "No identifiable GNU stdbuf preload library")
        h.save(output / "stdio-wrapper.json", wrapper)
        env = dict(os.environ, PATH=str(args.compiler.parent) + os.pathsep + os.environ.get("PATH", ""),
                   LEAN_PATH=str(work), LEAN_NUM_THREADS="1")
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
        args.output = output
        command = [stdbuf, "-o0", "-e0", str(args.compiler),
                   "-DwarningAsError=true", "-j1", "-o", str(obj), str(source)]
        try:
            record = h.run_stage("diagnostic_compile", command, work, args, env,
                                 source, obj, audit, snapshots)
        except Exception:
            if (evidence / "diagnostic_compile.json").is_file():
                record = json.loads((evidence / "diagnostic_compile.json").read_text())
            raise
        finally:
            if record is not None:
                log = (evidence / "diagnostic_compile.log").read_text(errors="replace")
                markers = re.findall(r"R91_COMPONENT_BEFORE:(\d{3}):([A-Za-z_0-9]+)", log)
                summary = {"status": "DIAGNOSTIC_COMPILE_PASSED_NO_ACCEPTANCE"
                           if record["status"] == "PASS" else "DIAGNOSTIC_COMPILE_FAILED_NO_ACCEPTANCE",
                           "source_commit": os.environ.get("GITHUB_SHA"),
                           "workflow_run": os.environ.get("GITHUB_RUN_ID"),
                           "original_source_sha256": config["source_before"]["sha256"],
                           "diagnostic_source_sha256": config["source_after"]["sha256"],
                           "record": record, "markers": markers,
                           "last_observed_marker": markers[-1] if markers else None,
                           "end_marker_observed": "R91_COMPONENT_END" in log,
                           "native_processes": h.NATIVE_PROCESSES,
                           "old_native_calls": 0, "new_replays": 0, "new_imported_audits": 0,
                           "accepted_modules": [], "accepted_endpoints": [],
                           "proof_acceptance_credit": 0,
                           "scope": "Diagnostic output only; no theorem or object acceptance"}
                h.require(h.NATIVE_PROCESSES == 1, "Diagnostic process count differs")
                h.save(output / "result.json", summary)
                print(json.dumps({k: summary[k] for k in
                      ["status", "last_observed_marker", "end_marker_observed",
                       "native_processes", "proof_acceptance_credit"]}))
        return 0
    except Exception as error:
        if not (output / "result.json").is_file():
            h.save(output / "result.json", {
                "status": "DIAGNOSTIC_PREPARATION_FAILED_NO_ACCEPTANCE", "error": repr(error),
                "source_commit": os.environ.get("GITHUB_SHA"), "workflow_run": os.environ.get("GITHUB_RUN_ID"),
                "native_processes": h.NATIVE_PROCESSES, "accepted_modules": [],
                "accepted_endpoints": [], "proof_acceptance_credit": 0})
        print("Diagnostic outcome retained: " + repr(error), file=sys.stderr)
        return 1

if __name__ == "__main__":
    raise SystemExit(main())

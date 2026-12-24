#!/usr/bin/env python3
"""Package one actually validated native candidate for the existing Lean gate.

No solver, arithmetic trajectory, Lean invocation, or theorem template is run
without an actual CANDIDATE_EXACT_CHECK_PASSED terminal. The unchanged exporter
creates the only Lean source. This script does not publish or merge the packet.
"""
from __future__ import annotations
import argparse
import ast
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile

EXPORTER_SHA = "42e484edf6dcf2d6345e4aec3c24aeafbd2f9bd2e7d90745ff92c8d5b243802d"
GATE_SHA = "a2e8127d5dffaea673c4364df9fcb02a6a641f3a871da479d099c41740cc4bed"
GATE_SOURCE_COMMIT = "41df88515639f3ce8e5b6cc07602ce235885f15f"
GATE_REGISTRY_BLOB = "628875ef05d8568d65316a8c2532b70c565a80d0"
GATE_PROJECT = "Actual196BooleanCertificate"
GATE_MODULE = "P196.FoldedDFAMonitor.Actual196Certificate"
GATE_ENDPOINT = "Agent104.DFASafety.checkBooleanCertificate196_sound"
TABLE_MODULE = "P196.Agent107FoldedTransducer.Agent107TransducerTablesData"
MONITOR_MODULE = "P196.Drafts.Misc.Agent104DFABadMonitor"
CHECKER_MODULE = "P196.Drafts.Agent1Agent104MonitorVerification.Agent107DFAChecker"
TABLE_BLOB = "a6a89976186fb34f7082d3cf6e5549f718216f6e"
STANDARD_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
OUTCOME = "CANDIDATE_EXACT_CHECK_PASSED"

SOURCE_UNION_GUARD_PATH = "dfa196_search/source_union_gate.py"
SOURCE_UNION_GUARD_SHA = "b47f8d2f9c165de9958e45b27947c5e4c1099198d254e5728e7c7e7577e33726"
SOURCE_UNION_PIN = {
    "status": "CANONICAL_PASS",
    "project": "NativeClosureFactoring",
    "source_commit": "2ad2c8b410ea7ea0a1948ad1230347da7089112c",
    "verification_script_sha256": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
    "source_sha256": {
        "P196.FoldedDFAMonitor.NativeEncodingCompleteness.FactoredNativeClosure": "3f8acff1b7fd3563f848f9f115cd2a24f38c2f24aae1adae0ef1b41ef65bbf02",
        "P196.FoldedDFAMonitor.NativeEncodingCompleteness.OutputFirstNativeClosure": "5d8e6d206d3e83e940aac68554bbbec296c364e2a4678830f6c301483c318687",
        "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeClosureFactorTable": "dbba2da966570b085b4e029a71e1caf5daf5d0eb7f2154ee31702e69ba1bbea7",
        "P196.FoldedDFAMonitor.NativeEncodingCompleteness.SourceUnionNativeClosure": "e747447613ea7e16d10c2dfd61c489e4c27d4bfd90792613be2e90a6b2bcb3bd",
        "P196.FoldedDFAMonitor.NativeEncodingCompleteness.SourceUnionFactorTable": "45a63dedaeef0b10efb62cf6df505cafbe16724845e014261612f8b425c1cf1d"
    },
    "encoder_sha256": "6ef2e1453d4e4bbc6eb651d506782861c9e46bbe0017608ec832cc17f47b8ea9",
    "primary_report": {
        "path": "dfa196_search/source_union_lean_gate.json",
        "bytes": 808526,
        "sha256": "ebf278d043ec46d3600922adecdcb6023be58ec4f66afeb1f6da14a63ba1d7ea"
    },
    "semantic_audit": {
        "path": "dfa196_search/source_union_semantic_logged_summary.json",
        "bytes": 775,
        "sha256": "b6c1e988391e37daa83e06d211501bab28cf09185f459c2cfa6cc7a0a490d9e2",
        "kind": "EXACT_JSON_LINE_FROM_PASSED_JOB_LOG",
        "run_id": 51621386073,
        "job_id": 159557820350
    }
}
SOURCE_UNION_EVIDENCE_PATHS = {
    SOURCE_UNION_PIN[key]["path"] for key in ("primary_report", "semantic_audit")
}


INCOMING_PROFILE_GUARD_PATH = "dfa196_search/incoming_profile_gate.py"
INCOMING_PROFILE_GUARD_SHA = "533c507b09a77159169e78e754e50bc3e4ece616f09c430f6c57a860fd2f6ed4"
INCOMING_PROFILE_ENCODER_PATH = "dfa196_search/incoming_profile_adapter.py"
INCOMING_PROFILE_ENCODER_SHA = "0407e5e0a8458385f7749b93b2d844f3f5a4b48c04dc663af56c40eb021c85c0"
INCOMING_PROFILE_PROOF_DIRECTORY = "dfa196_search/incoming_profile_proof/"
INCOMING_PROFILE_IDENTITY_FILE = "incoming_profile_gate_identity.json"
INCOMING_PROFILE_REPRESENTATION = "shared-native-incoming-profile-source-sets-before-output"
INCOMING_PROFILE_REPRESENTATIVES = (
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 2, 3, 4, 5, 6, 7, 8,
    9, 10, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 24, 25,
    26, 27, 28, 29, 30, 31, 32,
)
INCOMING_PROFILE_FINISH_RETENTION = {
    "original_sources": 45, "short_rows": 46, "long_rows": 205, "long_targets": 19,
}


def need(ok, message):
    if not ok:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def file_digest(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as f:
        for part in iter(lambda: f.read(1024 * 1024), b""):
            h.update(part)
    return h.hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def write_new(path, raw):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as f:
        f.write(raw)


def write_json(path, value):
    write_new(path, (json.dumps(value, indent=2, sort_keys=True) + "\n").encode())


def safe_path(root, relative):
    need(type(relative) is str and relative and not Path(relative).is_absolute(),
         "An evidence path must be relative.")
    path = (root / relative).resolve()
    need(path.is_relative_to(root.resolve()), "An evidence path escapes its source root.")
    need(path.is_file(), "Missing evidence file: " + relative)
    return path


def load_pinned(name, path, expected):
    need(file_digest(path) == expected, "Pinned Python source changed: " + str(path))
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def require_candidate_terminal(terminal):
    need(type(terminal) is dict and terminal.get("outcome") == OUTCOME,
         "Intake requires an actual CANDIDATE_EXACT_CHECK_PASSED terminal.")
    need(terminal.get("lean_theorem") is False,
         "Native evidence must not claim an existing Lean theorem.")
    need(type(terminal.get("iteration")) is int and terminal["iteration"] >= 0,
         "Invalid candidate iteration.")


def canonical_gate(repo):
    report_path = repo / "reports/research/Actual196BooleanCertificate/verification.json"
    report_raw = report_path.read_bytes()
    need(digest(report_raw) == GATE_SHA, "The prior canonical soundness receipt changed.")
    report = json.loads(report_raw)
    need(report["status"] == "passed" and not report["errors"], "Soundness gate did not pass.")
    need(report["source_commit"] == GATE_SOURCE_COMMIT, "Soundness source commit differs.")
    need(all(p["status"] == "passed" for p in report["phases"].values()),
         "An original soundness gate phase was incomplete.")
    replay = report["phases"]["kernel_replay"]
    need((replay["module_count"], replay["requested_replay_count"],
          replay["accepted_unchanged_count"], replay["incomplete_count"]) == (6, 6, 0, 0),
         "Original fresh replay coverage differs.")
    need(report["phases"]["axioms"]["endpoint_entries_checked"] == 21,
         "Original endpoint count differs.")
    registry_path = repo / "lean/registry.d/Actual196BooleanCertificate.json"
    registry_raw = registry_path.read_bytes()
    need(blob(registry_raw) == GATE_REGISTRY_BLOB, "Original project registry changed.")
    project = json.loads(registry_raw)[GATE_PROJECT]
    audit = report["endpoint_audits"][GATE_PROJECT]
    need(set(project["modules"]) == set(report["requested_build_modules"]),
         "Original module coverage differs.")
    need(len(audit["requested"]) == 21 and set(audit["requested"]) == set(project["endpoints"])
         and set(audit["observed_axioms"]) == set(project["endpoints"]),
         "Original endpoint coverage differs.")
    need(GATE_ENDPOINT in audit["observed_axioms"]
         and all(set(a) <= STANDARD_AXIOMS for a in audit["observed_axioms"].values()),
         "Soundness endpoint or axiom policy differs.")
    need((repo / "lean/lean-toolchain").read_text().strip() == report["toolchain"]
         == "leanprover/lean4:v4.19.0", "The canonical Lean toolchain changed.")
    support = repo / "tools/lean_source.py"
    parser = load_pinned("p196_candidate_canonical_source_parser", support,
                        report["verification_support_sha256"]["lean_source.py"])
    todo = [GATE_MODULE, TABLE_MODULE]
    closure = {}
    while todo:
        module = todo.pop()
        if not module.startswith("P196.") or module in closure:
            continue
        path = repo / "lean" / (module.replace(".", "/") + ".lean")
        raw = path.read_bytes()
        need(digest(raw) == report["source_modules_sha256"].get(module),
             "Canonical soundness dependency changed: " + module)
        closure[module] = (path, raw)
        todo.extend(parser.imports(parser.strip(raw.decode())))
    for required in (GATE_MODULE, TABLE_MODULE, MONITOR_MODULE, CHECKER_MODULE):
        need(required in closure, "Expected canonical dependency is absent: " + required)
    need(blob(closure[TABLE_MODULE][1]) == TABLE_BLOB, "Canonical table identity differs.")
    return report, report_path, registry_path, support, closure


def pin_source_union_evidence(work, cfg, pins):
    """Bind the structured source group through its unchanged accepted guard."""
    sources = cfg["sources"]
    present = "source_union_lean_gate" in sources
    need(present == ("source_union_gate" in cfg),
         "Source-union proof summary and complete binding must both be present.")
    if not present:
        return
    need(canonical(cfg["source_union_gate"]) == canonical(SOURCE_UNION_PIN),
         "Source-union proof binding differs from the accepted five-source gate.")
    expected_guard = {"path": SOURCE_UNION_GUARD_PATH,
                      "sha256": SOURCE_UNION_GUARD_SHA}
    need(sources.get("source_union_gate_guard") == expected_guard,
         "Source-union guard is absent or differs from its reviewed source pin.")
    guard_path = safe_path(work, SOURCE_UNION_GUARD_PATH)
    need(pins.get(guard_path) == SOURCE_UNION_GUARD_SHA,
         "The original source loop did not verify the source-union guard.")
    guard = load_pinned("p196_candidate_source_union_gate", guard_path,
                        SOURCE_UNION_GUARD_SHA)
    summary = guard.check_gate(work, SOURCE_UNION_PIN)
    need(canonical(sources["source_union_lean_gate"]) == canonical(summary),
         "Structured source-union summary differs from its actual accepted report.")
    for name in ("primary_report", "semantic_audit"):
        row = SOURCE_UNION_PIN[name]
        path = safe_path(work, row["path"])
        raw = path.read_bytes()
        need(len(raw) == row["bytes"] and digest(raw) == row["sha256"],
             "Source-union evidence changed during binding.")
        pins[path] = row["sha256"]



def pin_incoming_profile_evidence(work, rd, cfg, pins):
    """Bind the distinct First38 route to the actual complete original proof chain."""
    need(type(cfg.get("states")) is int and cfg["states"] == 38
         and type(cfg.get("base")) is int and cfg["base"] == 10
         and type(cfg.get("seed")) is int and cfg["seed"] == 196,
         "This adapter requires the distinct original-seed First38 candidate.")
    need(cfg.get("global_safety_monitor") is True
         and cfg.get("full_original_closure") is True
         and cfg.get("four_case_constraints") is False
         and cfg.get("closure_representation") == INCOMING_PROFILE_REPRESENTATION,
         "The original global safety, full closure or profile representation differs.")
    sources = cfg["sources"]
    need("incoming_profile_lean_gate" in sources and "incoming_profile_gate" in cfg,
         "The complete incoming-profile binding and checked summary are required.")
    pin = cfg["incoming_profile_gate"]
    need(type(pin) is dict
         and canonical(pin.get("source_union_gate")) == canonical(SOURCE_UNION_PIN),
         "The inherited five-module/35-endpoint proof binding differs.")
    expected_guard = {"path": INCOMING_PROFILE_GUARD_PATH,
                      "sha256": INCOMING_PROFILE_GUARD_SHA}
    need(sources.get("incoming_profile_gate_guard") == expected_guard,
         "The incoming-profile guard differs from its reviewed source.")
    guard_path = safe_path(work, INCOMING_PROFILE_GUARD_PATH)
    encoder_path = safe_path(work, INCOMING_PROFILE_ENCODER_PATH)
    need(pins.get(guard_path) == INCOMING_PROFILE_GUARD_SHA
         and pins.get(encoder_path) == INCOMING_PROFILE_ENCODER_SHA,
         "The ordinary native source loop must bind the exact guard and encoder.")
    syntax = ast.parse(encoder_path.read_bytes(), filename=str(encoder_path))
    definitions = [node.value for node in syntax.body
                   if isinstance(node, ast.Assign) and len(node.targets) == 1
                   and isinstance(node.targets[0], ast.Name)
                   and node.targets[0].id == "REPRESENTATIVES"]
    need(len(definitions) == 1
         and ast.literal_eval(definitions[0]) == INCOMING_PROFILE_REPRESENTATIVES,
         "The exact 45-source to 27-profile representative map differs.")
    guard = load_pinned("p196_candidate_incoming_profile_gate", guard_path,
                        INCOMING_PROFILE_GUARD_SHA)
    summary = guard.check_gate(work, pin)
    need(summary.get("status") ==
         "PASS_BOUND_INCOMING_PROFILE_NORMALIZATION_AND_FINITE_TABLE"
         and type(summary.get("modules")) is int and summary["modules"] == 9
         and type(summary.get("endpoints")) is int and summary["endpoints"] == 62
         and summary.get("encoder_sha256") == INCOMING_PROFILE_ENCODER_SHA,
         "The actual nine-module/62-endpoint proof chain is incomplete.")
    need(canonical(pin.get("full_finish_retention")) ==
         canonical(INCOMING_PROFILE_FINISH_RETENTION)
         and canonical(summary.get("full_finish_retention")) ==
         canonical(INCOMING_PROFILE_FINISH_RETENTION),
         "All original 45 native finish sources must remain covered.")
    need(canonical(sources["incoming_profile_lean_gate"]) == canonical(summary),
         "The native source summary differs from the actual accepted proof evidence.")
    copied = guard.check_run_gate(rd, pin)
    need(canonical(copied) == canonical(summary),
         "The run's immutable proof evidence differs from the actual complete gate.")
    for entry in guard._entries(pin):
        path = safe_path(work, entry["path"])
        raw = path.read_bytes()
        need(type(entry["bytes"]) is int and len(raw) == entry["bytes"]
             and digest(raw) == entry["sha256"],
             "Incoming-profile evidence changed during intake binding.")
        need(path not in pins or pins[path] == entry["sha256"],
             "An incoming-profile proof file conflicts with a native input pin.")
        pins[path] = entry["sha256"]
    return {
        "schema": "p196-first38-candidate-profile-provenance-v1",
        "status": "PASS_BOUND_PROFILE_PROVENANCE",
        "states": 38, "base": 10, "seed": 196,
        "native_transducer_states": 45, "native_profile_states": 27,
        "representatives": list(INCOMING_PROFILE_REPRESENTATIVES),
        "full_finish_retention": dict(INCOMING_PROFILE_FINISH_RETENTION),
        "proof_pin_sha256": digest(canonical(pin)),
        "proof_identity": summary,
        "original_exporter_sha256": EXPORTER_SHA,
        "original_soundness_endpoint": GATE_ENDPOINT,
        "original_candidate_checks_retained": True,
        "profile_specific_candidate_checker": False,
        "Lean_invocations": 0,
    }

def pin_native_sources(work, cfg, checker, expected_checker, run):
    need(re.fullmatch(r"[0-9a-f]{64}", expected_checker) is not None,
         "The reviewed record-checker SHA256 is required.")
    need(file_digest(checker) == expected_checker == run["records_checker_sha256"],
         "The constructor record checker differs from its reviewed/run pins.")
    pins = {}
    checker_found = False
    for name, row in cfg["sources"].items():
        if name == "independent_checker":
            for entry in row["files"]:
                p = safe_path(work / "dfa196_search", entry["path"])
                need(blob(p.read_bytes()) == entry["git_blob"],
                     "Original independent checker source changed.")
                pins[p] = file_digest(p)
        elif name == "source_union_lean_gate":
            need(type(row) is dict, "Structured source-union summary must be an object.")
            # Verified below, after every ordinary path/hash source has passed.
        elif name == "incoming_profile_lean_gate":
            need(type(row) is dict, "Structured incoming-profile summary must be an object.")
            # Bound by the pinned complete guard before any candidate export.
        else:
            p = safe_path(work, row["path"])
            need(file_digest(p) == row["sha256"], "Native source/input pin differs: " + name)
            pins[p] = row["sha256"]
            if p == checker:
                checker_found = True
    need(checker_found, "Record checker is absent from the immutable native source map.")
    pin_source_union_evidence(work, cfg, pins)
    return pins


def preserve_file(stage, relative, source):
    raw = Path(source).read_bytes()
    write_new(stage / relative, raw)
    return {"path": str(relative), "bytes": len(raw), "sha256": digest(raw)}


def prepare(args):
    need(__debug__, "Intake must run without Python optimization.")
    work = args.workspace.resolve()
    repo = args.canonical_root.resolve()
    rd = args.run_dir.resolve()
    out = args.output_dir.resolve()
    need(not out.exists(), "Output already exists; reuse its evidence instead of rerunning intake.")
    terminal_raw = (rd / "terminal.json").read_bytes()
    terminal = json.loads(terminal_raw)
    require_candidate_terminal(terminal)  # Reject UNKNOWN/UNSAT before any query scan or export.
    iteration = terminal["iteration"]
    native_names = ["run.json", "config.json", "terminal.json", "checkpoint.json",
                    "query_commits/" + f"{iteration:06d}.json",
                    "validation/" + f"{iteration:06d}.json",
                    "candidates/" + f"{iteration:06d}.json",
                    INCOMING_PROFILE_IDENTITY_FILE]
    native_snapshot = {name: (rd / name).read_bytes() for name in native_names}
    need(native_snapshot["terminal.json"] == terminal_raw, "Terminal changed during intake.")
    candidate_before = native_snapshot["candidates/" + f"{iteration:06d}.json"]
    candidate_hash_before = digest(candidate_before)
    need(candidate_hash_before == terminal["candidate_sha256"], "Initial candidate hash differs.")
    existing_module = repo / "lean/P196/FoldedDFAMonitor/Candidates" / ("Candidate" + candidate_hash_before[:16] + ".lean")
    need(not existing_module.exists(), "This candidate already has a canonical module; reuse its evidence.")
    cfg_raw = native_snapshot["config.json"]
    cfg = json.loads(cfg_raw)
    run_raw = native_snapshot["run.json"]
    run = json.loads(run_raw)
    need(run.get("outcome") == OUTCOME and run.get("phase") == "FINISHED"
         and run.get("exit_code") == 0 and not run.get("stop_reason"),
         "The native candidate attempt did not finish successfully.")
    need(run["config_sha256"] == digest(canonical(cfg)),
         "Native run/config identity differs.")
    checker = args.record_checker.resolve()
    native_pins = pin_native_sources(work, cfg, checker, args.record_checker_sha256, run)
    incoming_profile = pin_incoming_profile_evidence(work, rd, cfg, native_pins)
    report, report_path, registry_path, support, closure = canonical_gate(repo)
    exporter = args.exporter.resolve()
    need(file_digest(exporter) == EXPORTER_SHA, "The reviewed exporter source changed.")
    exporter_root = exporter.parents[2]
    local_monitor = exporter_root / "research/lean" / (MONITOR_MODULE.replace(".", "/") + ".lean")
    local_checker = exporter_root / "research/lean" / (CHECKER_MODULE.replace(".", "/") + ".lean")
    local_monitor_raw = local_monitor.read_bytes()
    canonical_monitor_raw = closure[MONITOR_MODULE][1]
    need(digest(local_monitor_raw) == "2982c8898142e1a19716c2107d818194c6d5716aba28516f9df26405de86ee0d",
         "Exporter monitor snapshot changed.")
    def without_imports(raw):
        return b"\n".join(line for line in raw.split(b"\n") if not line.startswith(b"import "))
    need(without_imports(local_monitor_raw) == without_imports(canonical_monitor_raw),
         "Local and canonical monitor declarations are not byte-identical.")
    need(local_checker.read_bytes() == closure[CHECKER_MODULE][1],
         "Local and canonical Boolean checker source differ.")
    need(exporter_root == work, "Exporter root does not match the reviewed workspace.")
    sys.path.insert(0, str(checker.parent))
    records = load_pinned("p196_candidate_native_record_checker", checker,
                          args.record_checker_sha256)
    checked = records.checked_terminal(rd, cfg)
    need(not any(name.startswith(("pysat", "pysolvers", "z3")) for name in sys.modules),
         "The candidate record audit imported a solver module.")
    need(checked == terminal, "Original checked terminal differs from the frozen input.")
    candidate, candidate_raw = records.read_candidate(
        rd, cfg, terminal["iteration"], terminal["query_sha256"])
    need(candidate_raw == candidate_before and digest(candidate_raw) == terminal["candidate_sha256"],
         "The selected candidate bytes differ from the terminal/snapshot.")
    for name, raw in native_snapshot.items():
        need((rd / name).read_bytes() == raw, "Native record changed during its audit: " + name)
    candidate_hash = digest(candidate_raw)
    short = candidate_hash[:16]
    module = "P196.FoldedDFAMonitor.Candidates.Candidate" + short
    namespace = "Agent104.DFASafety.Candidate" + short
    project_id = "Actual196Candidate" + short
    module_relative = Path("lean") / (module.replace(".", "/") + ".lean")
    need(not (repo / module_relative).exists(),
         "This candidate module already exists; reuse its published verification.")
    endpoints = [namespace + ".checked", namespace + ".decimal196"]
    base = subprocess.run(["git", "-C", str(repo), "rev-parse", "HEAD"],
                          check=True, capture_output=True, text=True).stdout.strip()
    need(re.fullmatch(r"[0-9a-f]{40}", base) is not None, "Canonical checkout has no exact commit.")
    out.parent.mkdir(parents=True, exist_ok=True)
    stage = Path(tempfile.mkdtemp(prefix=out.name + ".partial.", dir=out.parent))
    try:
        evidence = stage / "evidence"
        for name, raw in native_snapshot.items():
            write_new(stage / "evidence/native" / name, raw)
        need((evidence / "native/terminal.json").read_bytes() == terminal_raw
             and (evidence / "native/config.json").read_bytes() == cfg_raw
             and (evidence / "native/run.json").read_bytes() == run_raw
             and (evidence / "native/candidates" / f"{terminal['iteration']:06d}.json").read_bytes() == candidate_raw,
             "Native evidence changed during intake.")
        preserve_file(stage, "evidence/exporter/export_boolean_lean.py", exporter)
        preserve_file(stage, "evidence/exporter/local_monitor.lean.txt", local_monitor)
        preserve_file(stage, "evidence/canonical_soundness/verification.json", report_path)
        preserve_file(stage, "evidence/canonical_soundness/registry.json", registry_path)
        preserve_file(stage, "evidence/canonical_soundness/lean_source.py", support)
        preserve_file(stage, "evidence/intake/prepare_actual_candidate.py", Path(__file__))
        write_json(stage / "evidence/incoming_profile_route.json", incoming_profile)
        for source, expected in native_pins.items():
            need(file_digest(source) == expected, "A native input changed during record audit.")
            if (source.suffix == ".py" or
                    source.relative_to(work).as_posix() in SOURCE_UNION_EVIDENCE_PATHS or
                    source.relative_to(work).as_posix().startswith(INCOMING_PROFILE_PROOF_DIRECTORY)):
                preserve_file(stage, Path("evidence/native_sources") / source.relative_to(work), source)
        for module_name, (_, raw) in closure.items():
            write_new(evidence / "canonical_sources" / (module_name.replace(".", "/") + ".lean"), raw)
        model_path = evidence / "native/candidates" / f"{terminal['iteration']:06d}.json"
        export_dir = stage / "export"
        command = [sys.executable, "-B", str(exporter), "--model", str(model_path),
                   "--table", str(closure[TABLE_MODULE][0]), "--output-dir", str(export_dir)]
        result = subprocess.run(command, check=False, capture_output=True, timeout=600)
        write_new(evidence / "exporter/stdout.log", result.stdout)
        write_new(evidence / "exporter/stderr.log", result.stderr)
        need(result.returncode == 0, "The existing exporter rejected or failed on the actual candidate.")
        certificate = json.loads((export_dir / "certificate.json").read_bytes())
        need(certificate["all_checks_pass"] is True
             and all(value is True for value in certificate["checks"].values())
             and certificate["model_sha256"] == candidate_hash
             and certificate["exporter_sha256"] == EXPORTER_SHA
             and certificate["total_pair_states"] == cfg["states"],
             "Exporter output identity or finite checks differ.")
        candidate_lean = (export_dir / "Candidate.lean").read_bytes()
        text = candidate_lean.decode()
        need(re.findall(r"^import (.+)$", text, re.M) == [GATE_MODULE]
             and re.findall(r"^#print axioms (.+)$", text, re.M) == ["checked", "decimal196"]
             and "namespace " + namespace + "\n" in text
             and "checkBooleanCertificate196_sound machine raw rb checked" in text,
             "Exporter changed the canonical one-module/two-endpoint interface.")
        write_new(stage / "deploy" / module_relative, candidate_lean)
        entry = {
            "id": project_id,
            "title": "Actual196 finite Boolean certificate " + short,
            "scope": "One actual native candidate, rechecked by the original finite Boolean checker. "
                     "The checked and decimal196 declarations remain uncompiled until the unchanged "
                     "canonical build, official kernel replay, and both axiom audits pass. "
                     "The native verdict is not trusted as a Lean proof.",
            "roots": [module], "modules": [module], "endpoints": endpoints,
            "endpoint_modules": {name: module for name in endpoints},
        }
        write_json(stage / "deploy/lean/registry.d" / (project_id + ".json"), {project_id: entry})
        gate = {
            "status": "PENDING_NO_LEAN_INVOCATION",
            "project": project_id, "modules": [module], "endpoints": endpoints,
            "base_commit": base,
            "command": ["python3", "tools/verify.py", "--changed", base, "--report-json",
                        "reports/research/" + project_id + "/verification.json"],
            "required": {"fresh_module_replays": 1, "accepted_unchanged_modules": 0,
                         "incomplete_modules": 0, "endpoint_entries": 2,
                         "allowed_axioms": sorted(STANDARD_AXIOMS)},
            "original_soundness_endpoint": GATE_ENDPOINT,
            "original_soundness_report_sha256": GATE_SHA,
            "existing_verifier_sha256": file_digest(repo / "tools/verify.py"),
            "toolchain": report["toolchain"],
        }
        write_json(stage / "gate_spec.json", gate)
        for path, expected in native_pins.items():
            need(file_digest(path) == expected, "A native source changed during export.")
        need(file_digest(exporter) == EXPORTER_SHA, "Exporter changed during execution.")
        for module_name, (path, raw) in closure.items():
            need(path.read_bytes() == raw, "Canonical dependency changed during export: " + module_name)
        for name, raw in native_snapshot.items():
            need((rd / name).read_bytes() == raw, "Native record changed during export: " + name)
        need(canonical(pin_incoming_profile_evidence(work, rd, cfg, native_pins)) ==
             canonical(incoming_profile), "Profile proof evidence changed during export.")
        readme = (
            "# Actual candidate intake\n\n"
            "Native candidate SHA256: " + candidate_hash + "\n\n"
            "The unchanged exporter produced the single source in deploy/lean and its registry. "
            "No Lean command has run. The source remains uncompiled; the native verdict is not a proof.\n\n"
            "Copy only deploy/ into an isolated canonical checkout. Preserve the existing verifier, "
            "toolchain, and replay ledger. gate_spec.json records the exact one-module/two-endpoint "
            "gate and base commit. Do not publish a conjecture resolution until that gate passes.\n\n"
            "evidence/ preserves the actual model and original checks, exact exporter, canonical "
            "soundness receipt, and dependency sources. The separately retained native artifact "
            "contains the full query. manifest.json hashes every input and output in this packet.\n"
        )
        write_new(stage / "README.md", readme.encode())
        files = {}
        for path in sorted(stage.rglob("*")):
            if path.is_file():
                files[str(path.relative_to(stage))] = {"bytes": path.stat().st_size,
                                                       "sha256": file_digest(path)}
        manifest = {
            "schema": "p196-actual-candidate-lean-intake-v1",
            "status": "ACTUAL_CANDIDATE_EXPORTED_LEAN_PENDING",
            "candidate_file_sha256": candidate_hash, "model_sha256": terminal["model_sha256"],
            "query_sha256": terminal["query_sha256"], "config_sha256": terminal["config_sha256"],
            "native_outcome": OUTCOME, "total_pair_states": cfg["states"],
            "record_checker_sha256": args.record_checker_sha256,
            "exporter_sha256": EXPORTER_SHA, "canonical_base_commit": base,
            "canonical_soundness_source_commit": GATE_SOURCE_COMMIT,
            "canonical_soundness_report_sha256": GATE_SHA,
            "module": module, "endpoints": endpoints, "files": files,
            "native_source_pins": {str(p.relative_to(work)): h for p, h in native_pins.items()},
            "incoming_profile_provenance": incoming_profile,
            "canonical_dependency_sha256": {m: digest(raw) for m, (_, raw) in closure.items()},
            "native_monitor_import_difference": "Only imports differ; declaration bytes were compared exactly.",
            "solver_calls": 0, "new_trajectories": 0, "lean_invocations": 0,
            "lean_verified": False, "p196_resolution_claimed": False,
            "archive_scope": "Contains candidate, finite certificate, exact new Lean source, registry, "
                             "native identity/check records, exporter, and original soundness sources/receipt. "
                             "The full native query remains in its separately preserved constructor artifact.",
        }
        write_json(stage / "manifest.json", manifest)
        archive = stage / ("Actual196_Candidate_" + short + ".zip")
        archived = [p for p in sorted(stage.rglob("*")) if p.is_file()]
        with zipfile.ZipFile(archive, "x", compression=zipfile.ZIP_DEFLATED, compresslevel=6) as z:
            for path in archived:
                info = zipfile.ZipInfo(str(path.relative_to(stage)), date_time=(1980, 1, 1, 0, 0, 0))
                info.compress_type = zipfile.ZIP_DEFLATED
                info.external_attr = 0o100444 << 16
                z.writestr(info, path.read_bytes())
        with zipfile.ZipFile(archive) as z:
            need(z.testzip() is None and len(z.infolist()) == len(archived),
                 "Immutable package CRC/count verification failed.")
            for path in archived:
                need(z.read(str(path.relative_to(stage))) == path.read_bytes(),
                     "Immutable package readback differs.")
        receipt = {"status": "PASS_IMMUTABLE_INTAKE_PACKAGE_LEAN_PENDING",
                   "archive": archive.name, "archive_bytes": archive.stat().st_size,
                   "archive_sha256": file_digest(archive), "manifest_sha256": file_digest(stage / "manifest.json"),
                   "module": module, "endpoints": endpoints, "solver_calls": 0,
                   "lean_invocations": 0, "lean_verified": False}
        write_json(stage / "package_receipt.json", receipt)
        for path in stage.rglob("*"):
            if path.is_file():
                path.chmod(0o444)
        os.rename(stage, out)
        print(json.dumps(dict(receipt, output_directory=str(out)), indent=2))
    except Exception as error:
        write_json(stage / "INTAKE_FAILED.json", {"status": "FAILED_NO_LEAN_CLAIM",
                    "error": str(error), "lean_verified": False, "partial_directory": str(stage)})
        raise


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--workspace", type=Path, default=Path("/workspace/scratch/41adaf5a294f"))
    ap.add_argument("--run-dir", type=Path, required=True)
    ap.add_argument("--record-checker", type=Path, required=True)
    ap.add_argument("--record-checker-sha256", required=True)
    ap.add_argument("--exporter", type=Path, required=True)
    ap.add_argument("--canonical-root", type=Path, required=True)
    ap.add_argument("--output-dir", type=Path, required=True)
    prepare(ap.parse_args())


if __name__ == "__main__":
    main()

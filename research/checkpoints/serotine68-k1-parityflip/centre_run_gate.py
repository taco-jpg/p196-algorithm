#!/usr/bin/env python3
"""Finite canonical gate for the two fixed K1 coefficient-centre modules."""
from __future__ import annotations

import argparse
import importlib.util
import json
import os
from pathlib import Path
import re
import signal
import sys

BASE = "8ae6e20ff03cb9703c8dd09dce3e61a7a4b04f85"
CHECKPOINT = "research/checkpoints/serotine68-k1-parityflip"
RESUME_SHA = "e96a68761b476a9c12f9431150bc5a6f402b58cd60fecd424bf0265b06a2b371"
AUDIT_COMMIT = "e8b5df59b8a7e6fdfcd260fb3d32a75babd343b2"
AUDIT_RUN = 51659679439
AUDIT_RUN_SHA = "4f0ced470ce9ea38ead4781b3deeef5c832b47b374fc9c2c70c40c39b22008b4"
AUDIT_LOG_SHA = "16b7a5f9ada4ee79993bef1b219da05ca5c3201951b845fb794702be96f38942"
REGISTRY_SHA = "668d974b5606d60cebddd6db98535e3cf0425bbda3817605720edfe1d27ee548"
VERIFY_SHA = "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
SUPPORT_SHA = "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"
NEW = ["P196.K1Finite.ParityFlipRows", "P196.K1Finite.CentreDisplacement"]
SOURCE_SHA = {
    NEW[0]: "fd197360afb0bb084bd2a17171d3d5befdcba56561951739d26aa3079b311d1e",
    NEW[1]: "d4589e524fb52ddec5a9a591967b49a27d64bed5228438e06943730707cf25d9",
}
AUDITS = {
    NEW[0]: ("AuditRows.lean", "69a5586a7e984df9107ef69f1f6080ddf712abb5073bb3c2db5fd88329ad2e31"),
    NEW[1]: ("AuditCentreDisplacement.lean", "2e3f948a428e89f43268bed51213d2a69ef2a1fc222be0b43561df16b69071d5"),
}
ENDPOINTS = {
    NEW[0]: ["K1Twist." + name for name in (
        "cntC_zero_iff_common_prefix", "cntC_zero_iff_left_prefix", "double_drop_getD_eq_mod",
        "mis_zero_iff_pointwise", "oddComplement_iff_pointwise", "row_length_of_shape",
        "rec0_pointwise_oddComplement_all_d_iff", "rec1_pointwise_oddComplement_all_d_iff",
        "rec2_no_pointwise_oddComplement_all_d", "p12m9_no_pointwise_oddComplement_all_d")],
    NEW[1]: ["K1Twist." + name for name in (
        "centre_displacement_eq", "even_centre_shift", "mis_zero_iff_oddComplement_of_even_excluded",
        "pointwise_centre_iff_oddComplement", "rec0_centre_complement_all_d_iff",
        "rec1_centre_complement_all_d_iff", "rec2_no_centre_complement_all_d",
        "p12m9_no_centre_complement_all_d", "rec0_centre_two_stage_lower_bound",
        "rec1_centre_two_stage_lower_bound")],
}
STAGES = ["01_rules", "02_dependency_freshness", "03_build_new", "04_canonical",
          "05_rows_types", "06_centre_types"]


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def controls(repo):
    import hashlib
    path = repo / CHECKPOINT / "resume_audit.py"
    require(path.is_file() and not path.is_symlink()
            and hashlib.sha256(path.read_bytes()).hexdigest() == RESUME_SHA,
            "Frozen dependency-recovery helper changed")
    spec = importlib.util.spec_from_file_location("serotine68_frozen_resume", path)
    resume = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(resume)
    return resume.load_helper(repo), resume


def sources(repo, gate):
    return {m: gate.sha(gate.checked_read(gate.module_path(repo, m, ".lean")))
            for m in [*gate.MODULES, *NEW]}


def snapshot(repo, modules, gate):
    result = {}
    for module in modules:
        result[module] = {}
        for suffix in (".olean", ".trace"):
            path = gate.module_path(repo, module, suffix)
            if path.is_file():
                data = gate.checked_read(path)
                result[module][suffix] = {"sha256": gate.sha(data), "bytes": len(data)}
    return result


def key(repo, module, gate):
    obj, trace = (gate.module_path(repo, module, ext) for ext in (".olean", ".trace"))
    if not obj.is_file() or not trace.is_file():
        return None
    return gate.sha(gate.TOOLCHAIN.encode() + gate.checked_read(obj) + gate.checked_read(trace))


def axiom_output(data, expected, gate):
    text = data.decode(errors="replace").replace("\n ", " ")
    matches = list(gate.AX.finditer(text))
    got = {m.group(1): [x.strip() for x in (m.group(2) or "").split(",") if x.strip()]
           for m in matches}
    require(len(matches) == len(expected) and set(got) == set(expected)
            and all(set(value) <= gate.ALLOWED for value in got.values()),
            "Missing, duplicate, unexpected or unapproved imported endpoint")
    return got


def preflight(repo, receipt, gate):
    require(gate.git_bytes(repo, "rev-parse", BASE + "^{commit}").decode().strip() == BASE,
            "Exact first accepted source baseline is unavailable")
    receipt["source_commit"] = gate.git_bytes(repo, "rev-parse", "HEAD").decode().strip()
    protected = ["tools/verify.py", "tools/lean_source.py", "lean/lean-toolchain",
                 "lean/lakefile.toml", "lean/registry.json", ".github/workflows/verify.yml",
                 "lean/registry.d/K1ParityFlip.json"]
    for relative in protected:
        require(gate.checked_read(repo / relative) == gate.git_bytes(repo, "show", BASE + ":" + relative),
                "Accepted canonical input changed: " + relative)
    for relative in ("lean/lakefile.lean", "lean/lake-manifest.json"):
        listed = gate.git_bytes(repo, "ls-tree", "--name-only", BASE, "--", relative).strip()
        require((repo / relative).is_file() == bool(listed), "Optional canonical input changed")
        if listed:
            require(gate.checked_read(repo / relative) == gate.git_bytes(repo, "show", BASE + ":" + relative),
                    "Optional canonical input content changed")
    require(gate.sha(gate.checked_read(repo / "tools/verify.py")) == VERIFY_SHA
            and gate.sha(gate.checked_read(repo / "tools/lean_source.py")) == SUPPORT_SHA,
            "Canonical verifier/support differs from the actual original receipt")
    require((repo / "lean/lean-toolchain").read_text().strip() == gate.TOOLCHAIN, "Wrong Lean toolchain")
    for path, expected in (("lean/P196", {"lean/" + m.replace(".", "/") + ".lean" for m in NEW}),
                           ("lean/registry.d", {"lean/registry.d/K1CentreAlignment.json"})):
        changed = set(gate.git_bytes(repo, "diff", "--name-only", "--no-renames", BASE, "--", path).decode().splitlines())
        untracked = set(gate.git_bytes(repo, "ls-files", "--others", "--exclude-standard", "--", path).decode().splitlines())
        require(changed | untracked == expected, "Unexpected active changed-input scope: " + path)
    receipt["source_sha256"] = sources(repo, gate)
    require(all(receipt["source_sha256"][m] == SOURCE_SHA[m] for m in NEW), "Reviewed new source changed")
    raw = gate.checked_read(repo / "lean/registry.d/K1CentreAlignment.json")
    require(gate.sha(raw) == REGISTRY_SHA, "Reviewed twenty-endpoint registry changed")
    project = json.loads(raw)["K1CentreAlignment"]
    require(project == {"modules": NEW, "roots": NEW,
                        "endpoints": [e for m in NEW for e in ENDPOINTS[m]]}, "Wrong canonical scope")
    sys.path.insert(0, str(repo / "tools"))
    import lean_source
    # The canonical reverse-import closure must not select an unrelated existing module.
    for path in (repo / "lean/P196").rglob("*.lean"):
        module = str(path.relative_to(repo / "lean"))[:-5].replace("/", ".")
        if module not in NEW:
            require(not (set(lean_source.imports(gate.checked_read(path).decode())) & set(NEW)),
                    "Existing importer would widen the canonical new-module scope: " + module)
    for module, (name, pin) in AUDITS.items():
        raw = gate.checked_read(repo / CHECKPOINT / name)
        require(gate.sha(raw) == pin, "Reviewed explicit type contract changed: " + name)
        stripped = lean_source.strip(raw.decode())
        require(not list(lean_source.banned_matches(stripped)) and not list(lean_source.meta_matches(stripped)),
                "Forbidden imported-audit construct")
        require(list(lean_source.imports(stripped)) == [module], "Unexpected explicit-audit import")
        require(re.findall(r"^\s*#print\s+axioms\s+(\S+)", stripped, re.M) == ENDPOINTS[module]
                and len(re.findall(r"^\s*example\b", stripped, re.M)) == 10,
                "Each explicit audit must retain its exact ten contracts")
        source = lean_source.strip(gate.checked_read(gate.module_path(repo, module, ".lean")).decode())
        require(re.findall(r"^\s*#print\s+axioms\s+(\S+)", source, re.M) == ENDPOINTS[module],
                "New module endpoint list differs")
    receipt["audit_sha256"] = {name: pin for name, pin in AUDITS.values()}
    receipt["registry_fragment_sha256"] = REGISTRY_SHA


def intake_core(repo, output, receipt, gate, resume):
    destination = output / "dependencies"
    destination.mkdir()
    parts = repo / CHECKPOINT / "attempts/ci51658630343/PARTS.json"
    artifact = resume.assemble_parts(repo, parts, destination, gate, receipt)
    members, previous, canonical = resume.read_artifact(artifact, destination, gate)
    resume.restore_accepted(repo, members, previous, canonical, gate, receipt)
    audit_path = repo / CHECKPOINT / "attempts/ci51659679439"
    raw = gate.checked_read(audit_path / "run.json")
    log = gate.checked_read(audit_path / "logs/04_imported_types_resume.log")
    require(gate.sha(raw) == AUDIT_RUN_SHA and gate.sha(log) == AUDIT_LOG_SHA,
            "Actual successful dependency audit receipt/log changed or missing")
    accepted = json.loads(raw)
    require(accepted["status"] == "passed" and accepted["source_commit"] == AUDIT_COMMIT
            and accepted["original_run"] == resume.ORIGINAL_RUN and accepted["original_commit"] == BASE
            and accepted["original_artifact_sha256"] == resume.ARTIFACT_SHA
            and accepted["original_canonical_report_sha256"] == resume.CANONICAL_SHA,
            "Dependency acceptance does not compose with original canonical evidence")
    require(accepted["new_module_builds"] == 0 and accepted["new_official_replays"] == 0,
            "Unexpected dependency-resume proof scope")
    stage = accepted["stages"]["04_imported_types_resume"]
    require(set(accepted["stages"]) == {"04_imported_types_resume"}
            and stage["status"] == "passed" and stage["returncode"] == 0
            and not stage["wall_timeout"] and not stage["interrupted"]
            and stage["log_sha256"] == AUDIT_LOG_SHA and stage["log_bytes"] == len(log),
            "Dependency strict imported audit did not pass")
    require(axiom_output(log, gate.ENDPOINTS, gate) == accepted["imported_type_axioms"],
            "Dependency audit output differs from its receipt")
    require(accepted["objects_before_resumed_audit"] == accepted["objects_at_end"]
            == previous["objects_after_canonical"] == gate.object_snapshot(repo),
            "Dependency audit did not use the actually replayed four objects")
    require(accepted["source_sha256"] == previous["source_sha256"] == gate.source_hashes(repo),
            "Dependency source acceptance differs")
    require(gate.sha(gate.checked_read(repo / CHECKPOINT / "Audit.lean")) == resume.AUDIT_SHA
            == accepted["audit_sha256"], "Original accepted explicit contracts changed")
    (destination / "accepted-audit-run.json").write_bytes(raw)
    (destination / "accepted-audit.log").write_bytes(log)
    receipt["dependency_acceptance"] = {
        "canonical_run": resume.ORIGINAL_RUN, "canonical_report_sha256": resume.CANONICAL_SHA,
        "imported_audit_run": AUDIT_RUN, "imported_audit_commit": AUDIT_COMMIT,
        "imported_audit_receipt_sha256": AUDIT_RUN_SHA, "imported_audit_log_sha256": AUDIT_LOG_SHA,
        "accepted_module_keys": canonical["phases"]["kernel_replay"]["accepted_module_keys"],
    }
    receipt["accepted_core_objects"] = gate.object_snapshot(repo)
    receipt["accepted_core_sources"] = gate.source_hashes(repo)


def unchanged_core(repo, receipt, gate):
    require(gate.object_snapshot(repo) == receipt["accepted_core_objects"]
            and gate.source_hashes(repo) == receipt["accepted_core_sources"],
            "An already accepted dependency object, trace or source changed")
    ledger = json.loads(gate.checked_read(repo / "lean/.lake/kernel-replay-ok.json"))
    require(all(ledger.get(m) == value for m, value in
                receipt["dependency_acceptance"]["accepted_module_keys"].items()),
            "An original accepted dependency ledger entry changed")


def report_contract(report, gate):
    require(report["mode"] == "changed" and report["base"] == BASE
            and report["compiler_version"] == gate.COMPILER_VERSION
            and report["toolchain"] == gate.TOOLCHAIN
            and report["verification_script_sha256"] == VERIFY_SHA
            and report["verification_support_sha256"] == {"lean_source.py": SUPPORT_SHA}
            and set(report["allowed_axioms"]) == gate.ALLOWED,
            "Canonical verification contract differs")
    require(set(report["requested_build_modules"]) == set(NEW)
            and report["requested_audit_projects"] == ["K1CentreAlignment"],
            "Canonical target scope widened beyond two new roots")
    require(report["phases"]["rules"]["status"] == "passed"
            and report["phases"]["build"]["status"] == "passed", "Canonical source/build gate did not pass")
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == 2 and replay["batch_size"] == 1
            and set(replay["accepted_module_keys"]) <= set(NEW), "Unexpected canonical replay scope")


def prepare_new_cache(repo, output, receipt, gate):
    """Reuse only keys present in an actual prior canonical report and exact objects."""
    ledger_path = repo / "lean/.lake/kernel-replay-ok.json"
    ledger = json.loads(gate.checked_read(ledger_path, 8 << 20))
    valid, reason = {}, "No previous centre-gate acceptance evidence"
    cache = repo / "lean/.lake/serotine68-centre-progress"
    try:
        manifest = json.loads(gate.checked_read(cache / "manifest.json", 2 << 20))
        for name, pin in manifest["files"].items():
            require(name in {"canonical.json", "canonical.log", "run.json"}, "Unexpected cache receipt member")
            data = gate.checked_read(cache / name, 16 << 20)
            require(gate.sha(data) == pin["sha256"] and len(data) == pin["bytes"], "Cached receipt binding differs")
        require(set(manifest["files"]) == {"canonical.json", "canonical.log", "run.json"}, "Missing cache receipt")
        old = json.loads(gate.checked_read(cache / "run.json", 16 << 20))
        report = json.loads(gate.checked_read(cache / "canonical.json", 16 << 20))
        report_contract(report, gate)
        require(report["source_commit"] == old["source_commit"]
                and old["checker_source_commit"] == gate.CHECKER_COMMIT
                and old["accepted_core_objects"] == receipt["accepted_core_objects"]
                and old["stages"]["03_build_new"]["status"] == "passed",
                "Prior cache lacks the exact strict-build/checker/dependency bindings")
        require(gate.sha(gate.checked_read(cache / "canonical.log"))
                == old["stages"]["04_canonical"]["log_sha256"], "Prior canonical log differs")
        for module, accepted in report["phases"]["kernel_replay"]["accepted_module_keys"].items():
            if (report["source_modules_sha256"].get(module) == SOURCE_SHA[module]
                    and old["source_sha256"].get(module) == SOURCE_SHA[module]
                    and old["objects_at_end"].get(module) == snapshot(repo, [module], gate)[module]
                    and key(repo, module, gate) == accepted == ledger.get(module)):
                valid[module] = accepted
        reason = "Only same-source, same-object keys from the retained actual canonical receipt are reusable"
        prior = output / "previous-centre-cache"
        prior.mkdir()
        for name in ["manifest.json", *manifest["files"]]:
            (prior / name).write_bytes(gate.checked_read(cache / name, 16 << 20))
    except (OSError, ValueError, KeyError, TypeError, RuntimeError) as exc:
        valid = {}
        reason = type(exc).__name__ + ": " + str(exc)
    removed = [m for m in NEW if m in ledger and m not in valid]
    for module in removed:
        del ledger[module]
    if removed:
        gate.dump(ledger_path, ledger)
    receipt["new_cache_intake"] = {"accepted_module_keys": valid, "removed_unbound_keys": removed,
                                   "evidence": reason}


def checker_identity(repo, receipt, gate):
    checker = repo / "lean/.lake/lean4checker"
    require(gate.git_bytes(checker, "rev-parse", "HEAD").decode().strip() == gate.CHECKER_COMMIT,
            "Official checker source commit differs")
    require(not gate.git_bytes(checker, "status", "--porcelain", "--untracked-files=no").strip(),
            "Official checker tracked sources changed")
    receipt["checker_source_commit"] = gate.CHECKER_COMMIT
    binary = checker / ".lake/build/bin/lean4checker"
    if binary.is_file():
        receipt["checker_binary_sha256"] = gate.sha(gate.checked_read(binary, 256 << 20))


def validate_canonical(repo, output, receipt, gate):
    report = json.loads(gate.checked_read(output / "canonical.json", 16 << 20))
    report_contract(report, gate)
    require(report["source_commit"] == receipt["source_commit"], "Canonical source commit differs")
    require(all(report["source_modules_sha256"][m] == h for m, h in receipt["source_sha256"].items()),
            "Canonical source hash bindings changed")
    checker_identity(repo, receipt, gate)
    unchanged_core(repo, receipt, gate)
    receipt["objects_after_canonical"] = snapshot(repo, [*gate.MODULES, *NEW], gate)
    require(receipt["objects_after_canonical"] == receipt["objects_after_build"],
            "Canonical verification did not retain the exact strict-build objects")
    ledger = json.loads(gate.checked_read(repo / "lean/.lake/kernel-replay-ok.json"))
    accepted = report["phases"]["kernel_replay"]["accepted_module_keys"]
    for module, value in accepted.items():
        require(value == key(repo, module, gate) == ledger.get(module), "Canonical SAME-object replay binding differs")
    receipt["new_official_acceptances"] = dict(accepted)
    require(report["status"] == "passed" and not report["errors"], "Canonical report did not fully pass")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        require(report["phases"][phase]["status"] == "passed" and not report["phases"][phase].get("errors"),
                "Canonical phase failed: " + phase)
    require(set(accepted) == set(NEW) and report["phases"]["kernel_replay"]["incomplete_count"] == 0,
            "Incomplete canonical acceptance")
    require(report["phases"]["axioms"]["endpoint_entries_checked"] == 20
            and set(report["endpoint_audits"]) == {"K1CentreAlignment"}, "Wrong canonical endpoint count/group")
    observed = report["endpoint_audits"]["K1CentreAlignment"]
    expected = {e for m in NEW for e in ENDPOINTS[m]}
    require(set(observed["requested"]) == expected and set(observed["observed_axioms"]) == expected
            and all(set(value) <= gate.ALLOWED for value in observed["observed_axioms"].values()),
            "Canonical twenty-endpoint axiom contract differs")


def preserve(repo, output, receipt, gate):
    candidates = set()
    for module in [*gate.MODULES, *NEW]:
        candidates.add(gate.module_path(repo, module, ".lean"))
        stem = module.replace(".", "/")
        for directory in ("lean/.lake/build/lib/lean", "lean/.lake/build/ir"):
            base = repo / directory / stem
            if base.parent.is_dir():
                candidates.update(base.parent.glob(base.name + ".*"))
    candidates.update(repo / CHECKPOINT / name for name in ["Audit.lean", *[x[0] for x in AUDITS.values()]])
    candidates.update(repo / name for name in ["lean/registry.d/K1ParityFlip.json", "lean/registry.d/K1CentreAlignment.json",
                                              "lean/lean-toolchain", "lean/.lake/kernel-replay-ok.json"])
    retained = {}
    for path in sorted(candidates):
        if not path.is_file() or path.is_symlink():
            continue
        raw = gate.checked_read(path)
        relative = str(path.relative_to(repo))
        destination = output / "selected/files" / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(raw)
        retained[relative] = {"sha256": gate.sha(raw), "bytes": len(raw),
                              "artifact_path": str(destination.relative_to(output))}
    receipt["retained_files"] = retained
    receipt["objects_at_end"] = snapshot(repo, [*gate.MODULES, *NEW], gate)


def cache_acceptances(repo, output, receipt, gate):
    """Keep actual partial canonical acceptance so a failed Centre never erases accepted Rows."""
    if not receipt.get("new_official_acceptances"):
        return
    require(receipt["checker_source_commit"] == gate.CHECKER_COMMIT, "Unbound checker acceptance")
    cache = repo / "lean/.lake/serotine68-centre-progress"
    cache.mkdir(parents=True, exist_ok=True)
    manifest = {"source_commit": receipt["source_commit"], "files": {},
                "accepted_module_keys": receipt["new_official_acceptances"]}
    for name, original in (("canonical.json", output / "canonical.json"),
                           ("canonical.log", output / "logs/04_canonical.log"),
                           ("run.json", output / "run.json")):
        data = gate.checked_read(original, 16 << 20)
        (cache / name).write_bytes(data)
        manifest["files"][name] = {"sha256": gate.sha(data), "bytes": len(data)}
    gate.dump(cache / "manifest.json", manifest)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    repo, output = args.repo.resolve(), args.output.absolute()
    require(not output.exists(), "Use a fresh centre-gate evidence directory")
    output.mkdir(parents=True)
    (output / "logs").mkdir()
    gate, resume = controls(repo)
    receipt = {"status": "incomplete", "started_at": gate.utc(), "base": BASE,
               "new_modules": NEW, "accepted_imports": gate.MODULES, "endpoints": ENDPOINTS,
               "stages": {name: {"status": "not-started"} for name in STAGES},
               "limits": {"wall_seconds_per_stage": gate.LIMIT, "address_space_bytes": gate.AS_LIMIT,
                          "cpu_count": 1, "lean_threads": 1}, "new_official_acceptances": {}}
    env = dict(os.environ, LEAN_NUM_THREADS="1", KERNEL_REPLAY_JOBS="1",
               KERNEL_REPLAY_BATCH_SIZE="1", KERNEL_REPLAY_BUDGET_MIN="19")
    for name in ("LEAN_PATH", "LEAN_SYSROOT", "LEAN4CHECKER", "KERNEL_REPLAY_CHUNK_SIZE"):
        env.pop(name, None)
    def interrupted(signum, frame):
        raise KeyboardInterrupt(f"Received signal {signum}")
    signal.signal(signal.SIGTERM, interrupted)
    signal.signal(signal.SIGINT, interrupted)
    failures = []
    try:
        gate.dump(output / "run.json", receipt)
        preflight(repo, receipt, gate)
        intake_core(repo, output, receipt, gate, resume)
        prepare_new_cache(repo, output, receipt, gate)
        gate.run_stage("01_rules", [sys.executable, "tools/verify.py", "--rules-only", "--report-json", str(output / "rules.json")],
                       repo, env, output, receipt)
        # Official Lake4.19 --no-build exits3 before running a compiler if any dependency is stale.
        # In particular, real .c files must exist; missing facets are never fabricated.
        gate.run_stage("02_dependency_freshness", ["lake", "--no-build", "build", *gate.MODULES],
                       repo / "lean", env, output, receipt)
        unchanged_core(repo, receipt, gate)
        gate.run_stage("03_build_new", ["lake", "--wfail", "build", *NEW], repo / "lean", env, output, receipt)
        unchanged_core(repo, receipt, gate)
        receipt["objects_after_build"] = snapshot(repo, [*gate.MODULES, *NEW], gate)
        gate.dump(output / "run.json", receipt)
        try:
            gate.run_stage("04_canonical", [sys.executable, "tools/verify.py", "--changed", BASE,
                                            "--report-json", str(output / "canonical.json")], repo, env, output, receipt)
        except RuntimeError as exc:
            failures.append(str(exc))
        try:
            validate_canonical(repo, output, receipt, gate)
        except (OSError, ValueError, KeyError, TypeError, RuntimeError) as exc:
            failures.append(type(exc).__name__ + ": " + str(exc))
        for module, stage in zip(NEW, ("05_rows_types", "06_centre_types")):
            accepted = receipt["new_official_acceptances"].get(module)
            if not accepted or key(repo, module, gate) != accepted:
                receipt["stages"][stage] = {"status": "not-run", "reason": "No current actual canonical acceptance for this module"}
                failures.append("Missing actual replay acceptance: " + module)
                continue
            before = snapshot(repo, [*gate.MODULES, *NEW], gate)
            audit = repo / CHECKPOINT / AUDITS[module][0]
            try:
                gate.run_stage(stage, ["lake", "env", "lean", "-DwarningAsError=true", str(audit)],
                               repo / "lean", env, output, receipt)
                got = axiom_output(gate.checked_read(output / "logs" / (stage + ".log")), ENDPOINTS[module], gate)
                require(snapshot(repo, [*gate.MODULES, *NEW], gate) == before,
                        "Imported audit changed accepted objects")
                receipt.setdefault("imported_type_axioms", {})[module] = got
            except RuntimeError as exc:
                failures.append(str(exc))
        unchanged_core(repo, receipt, gate)
        require(sources(repo, gate) == receipt["source_sha256"], "Source changed during finite gate")
        require(all(gate.sha(gate.checked_read(repo / CHECKPOINT / name)) == pin for name, pin in AUDITS.values()),
                "Explicit type contracts changed during gate")
        require(not failures and set(receipt.get("imported_type_axioms", {})) == set(NEW),
                "Finite gate remains incomplete: " + "; ".join(failures))
        receipt["status"] = "passed"
    except BaseException as exc:
        failures.append(type(exc).__name__ + ": " + str(exc))
        receipt["status"] = "failed"
    finally:
        try:
            preserve(repo, output, receipt, gate)
        except BaseException as exc:
            failures.append("Preservation: " + type(exc).__name__ + ": " + str(exc))
            receipt["status"] = "failed"
        receipt.update(errors=failures, finished_at=gate.utc())
        gate.dump(output / "run.json", receipt)
        try:
            cache_acceptances(repo, output, receipt, gate)
        except BaseException as exc:
            receipt["status"] = "failed"
            failures.append("Acceptance cache: " + type(exc).__name__ + ": " + str(exc))
            gate.dump(output / "run.json", receipt)
        print(json.dumps({"status": receipt["status"], "evidence": str(output), "errors": failures}))
    return 0 if receipt["status"] == "passed" else 1


if __name__ == "__main__":
    raise SystemExit(main())

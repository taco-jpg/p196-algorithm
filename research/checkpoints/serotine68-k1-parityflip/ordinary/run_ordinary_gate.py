#!/usr/bin/env python3
"""Finite ordinary-return gate. Activation and native execution belong to root68.

Only OrdinaryCentreReturns can receive a new canonical acceptance. Its import
closure has six accepted dependencies; a separate baseline set protects all52
accepted sources, keys and seven product facets. There is no old build/replay
or lattice-census reconstruction path.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import signal
import sys

BASE = "952375de0b3cda0161d4e798df36956a0e921729"
CHECKPOINT = "research/checkpoints/serotine68-k1-parityflip"
ORDINARY = CHECKPOINT + "/ordinary"
ACCEPTED = CHECKPOINT + "/glides/accepted"
PROJECT = "K1OrdinaryCentreReturns"
ACCEPTED_RUN_ID = 51671308734
ACCEPTED_CACHE = "serotine68-glides-952375de0b3cda0161d4e798df36956a0e921729-51671308734-1"
ACCEPTED_RUN_SHA = "c0501637ce2f7cce4fdba5b4736813d6ad659e0237e2a6e234c876f2406dca43"
ACCEPTED_CANONICAL_SHA = "219688d53df2b17eb4988b3486c5f1825a03f82ccd654b1a794e61352e209e5d"
HELPER_SHA = "e6e08d105cdba4de54ee568013a282907296bddfd4beb8957789e7bf46dc5d2a"
CENTRE_HELPER_SHA = "2ef40f66fbc1eb7647a1b89c8ab2085386ab498d6c74563dd0da798f8c76b38e"
VERIFY_SHA = "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
SUPPORT_SHA = "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"
MANIFEST_SHA = "e0c2c47ba3b38c321eed6fd6eb7425e50d0404f3c2896011856cf95a3fa29c39"
CLOSURE_MANIFEST_SHA = "e7c8c241f1326d91e1a920b99410df7615bb3f5d946fd67840c2d8c3f1b7ee11"
BASELINE_MANIFEST_SHA = "a25ec06ef09aa0f761970c1a69804c89524b8349d888a36165bd044291e3f003"
REGISTRY_SHA = "c9c85c7094588c77485e7d3bdd4b7957c96edd316fe72a2d2eadb4e0a23c505b"
WORKFLOW_SHA = "7d993bda580dc950afbe7110b47c6fe9eaa5d2941e48c1ba73f89c5b3092ffa6"
PRIOR_CONTROLLER_SHA = "3463487e7932c42d9b39155c6faaf2c558026f941111239d715bc158a6a76472"
CHECKER_BINARY_SHA = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
MODULE = "P196.K1Finite.OrdinaryCentreReturns"
NEW = [MODULE]
SELECTED = [MODULE]
SOURCE_SHA = {MODULE: "ceda1653c1854f6fadad6de0d92699b7452d70634def81fb38e2c8e0a56ad186"}
ENDPOINTS = {MODULE: ["K1Twist." + n for n in (
    "ordRet_scan_iff", "ordMis_zero_iff_pointwise",
    "rec0_ordinary_centre_return_iff", "rec1_ordinary_centre_return_iff",
    "rec2_ordinary_centre_return_iff", "p12m9_ordinary_centre_return_iff",
    "rec0_pointwise_ordinary_centre_return_iff", "rec1_pointwise_ordinary_centre_return_iff",
    "rec2_pointwise_ordinary_centre_return_iff", "p12m9_pointwise_ordinary_centre_return_iff")]}
AUDITS = {MODULE: ("AuditOrdinaryCentreReturns.lean",
    "bcced4acc2126888fd85fe7b5f0893f7e561e1fe8c166ccf380d4302200a35b4", 10, ENDPOINTS[MODULE])}
FACETS = (".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace", ".c", ".c.hash")
PROGRESS = "lean/.lake/serotine68-ordinary-progress"
STAGES = ["00_runtime", "01_rules", "02_protected_freshness", "02a_retained_new_freshness",
          "03_build_new", "04_source_strict", "05_canonical", "06_imported_types"]
CACHE_FILES = {"canonical.json": "canonical.json", "canonical.log": "logs/05_canonical.log",
               "run.json": "run.json", "build.log": "logs/03_build_new.log",
               "source-strict.log": "logs/04_source_strict.log"}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)



def sha(data):
    return hashlib.sha256(data).hexdigest()



def load_frozen(path, pin, name):
    require(path.is_file() and not path.is_symlink() and sha(path.read_bytes()) == pin,
            "Frozen helper changed: " + str(path))
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module



def controls(repo):
    gate = load_frozen(repo / CHECKPOINT / "run_gate.py", HELPER_SHA, "ordinary_original_controls")
    centre = load_frozen(repo / CHECKPOINT / "centre_run_gate.py", CENTRE_HELPER_SHA, "ordinary_centre_controls")
    require(gate.LIMIT == 1200 and gate.AS_LIMIT == 8 * 1024**3, "Native limits differ")
    return gate, centre



def read_json(path, gate, pin=None, maximum=16 << 20):
    raw = gate.checked_read(path, maximum)
    require(pin is None or sha(raw) == pin, "Pinned JSON differs: " + str(path))
    return json.loads(raw)



def facet_path(repo, module, suffix):
    folder = "lean/.lake/build/ir" if suffix in (".c", ".c.hash") else "lean/.lake/build/lib/lean"
    return repo / folder / (module.replace(".", "/") + suffix)



def facets(repo, modules, gate):
    result = {}
    for module in modules:
        result[module] = {}
        for suffix in FACETS:
            path = facet_path(repo, module, suffix)
            if path.is_file():
                raw = gate.checked_read(path)
                result[module][suffix] = {"sha256": sha(raw), "bytes": len(raw)}
    return result



def unchanged(before, after):
    require(set(before) == set(after), "Facet module set changed")
    for module, pins in before.items():
        require(pins == after[module], "Protected actual facets changed: " + module)



def source_manifest(repo, gate):
    data = read_json(repo / ORDINARY / "gate_source_manifest.json", gate, MANIFEST_SHA)
    baseline = read_json(repo / ORDINARY / "baseline_source_manifest.json", gate, BASELINE_MANIFEST_SHA)
    closure = read_json(repo / ORDINARY / "source_manifest.json", gate, CLOSURE_MANIFEST_SHA)
    order = data["topological_order"]
    rows = {row["module"]: row for row in data["modules"]}
    old_rows = {row["module"]: row for row in baseline["modules"]}
    closure_rows = {row["module"]: row for row in closure["modules"]}
    require(data["roots"] == NEW and data["p196_count"] == len(order) == len(rows) == 53
            and set(order) == set(rows) and set(rows) == set(old_rows) | {MODULE},
            "Wrong53-source union of one new root and protected52")
    require(data["protected_baseline_count"] == baseline["p196_count"] == len(old_rows) == 52
            and data["protected_baseline_modules"] == baseline["topological_order"]
            and all(rows[m] == row for m, row in old_rows.items()), "Baseline52 source pins changed")
    require(closure["new_modules"] == NEW and closure["native_commands"] == 0
            and len(closure_rows) == len(closure["modules"]) == 7,
            "Wrong separately reviewed7-module source closure")
    visited = set()
    for module in order:
        row = rows[module]
        require(row["path"] == "lean/" + module.replace(".", "/") + ".lean", "Wrong source path")
        require({m for m in row["imports"] if m.startswith("P196.")} <= visited,
                "Source imports are not closed and topological: " + module)
        visited.add(module)
    actual, active = [], set()
    def visit(module):
        require(module in rows and module not in active, "Missing or cyclic source dependency")
        if module in actual:
            return
        active.add(module)
        for dependency in rows[module]["imports"]:
            if dependency.startswith("P196."):
                visit(dependency)
        active.remove(module)
        actual.append(module)
    visit(MODULE)
    require(actual == data["actual_import_closure"] and len(actual) == 7
            and set(actual) == set(closure_rows), "Actual import closure differs from reviewed7")
    for module, row in closure_rows.items():
        require(row["repository_path"] == rows[module]["path"] and row["bytes"] == rows[module]["bytes"]
                and row["sha256"] == rows[module]["sha256"]
                and row["p196_imports"] == [m for m in rows[module]["imports"] if m.startswith("P196.")],
                "Reviewed closure row differs: " + module)
    return order, rows


def source_hashes(repo, rows, gate):
    result = {}
    for module, pin in rows.items():
        raw = gate.checked_read(repo / pin["path"])
        require(len(raw) == pin["bytes"] and sha(raw) == pin["sha256"], "Source pin differs: " + module)
        result[module] = sha(raw)
    return result



def preflight(repo, receipt, gate):
    require(gate.git_bytes(repo, "rev-parse", BASE + "^{commit}").decode().strip() == BASE,
            "Exact accepted952375 baseline is unavailable")
    receipt["source_commit"] = gate.git_bytes(repo, "rev-parse", "HEAD").decode().strip()
    protected_inputs = ["tools/verify.py", "tools/lean_source.py", "lean/lean-toolchain",
        "lean/lakefile.toml", "lean/registry.json", ".github/workflows/verify.yml",
        "lean/registry.d/K1ParityFlip.json", "lean/registry.d/K1CentreAlignment.json",
        "lean/registry.d/K1SteadyComplement.json", "lean/registry.d/K1IndependentComplementGlides.json"]
    for relative in protected_inputs:
        require(gate.checked_read(repo / relative) == gate.git_bytes(repo, "show", BASE + ":" + relative),
                "Accepted canonical input changed: " + relative)
    for relative in ("lean/lakefile.lean", "lean/lake-manifest.json"):
        listed = gate.git_bytes(repo, "ls-tree", "--name-only", BASE, "--", relative).strip()
        require((repo / relative).is_file() == bool(listed), "Optional canonical input changed")
        if listed:
            require(gate.checked_read(repo / relative) == gate.git_bytes(repo, "show", BASE + ":" + relative),
                    "Optional canonical input content changed")
    require(sha(gate.checked_read(repo / "tools/verify.py")) == VERIFY_SHA
            and sha(gate.checked_read(repo / "tools/lean_source.py")) == SUPPORT_SHA
            and (repo / "lean/lean-toolchain").read_text().strip() == gate.TOOLCHAIN,
            "Canonical verifier, support or toolchain differs")
    for relative in (ORDINARY + "/ordinary_workflow.yml", ".github/workflows/research-serotine68-parityflip.yml"):
        require(sha(gate.checked_read(repo / relative)) == WORKFLOW_SHA, "Reviewed finite workflow differs")
    for directory, expected in (("lean/P196", {"lean/" + m.replace(".", "/") + ".lean" for m in NEW}),
                                ("lean/registry.d", {"lean/registry.d/" + PROJECT + ".json"})):
        changed = set(gate.git_bytes(repo, "diff", "--name-only", "--no-renames", BASE, "--", directory).decode().splitlines())
        untracked = set(gate.git_bytes(repo, "ls-files", "--others", "--exclude-standard", "--", directory).decode().splitlines())
        require(changed | untracked == expected, "Unexpected changed-input scope: " + directory)
    order, rows = source_manifest(repo, gate)
    receipt["source_sha256"] = source_hashes(repo, rows, gate)
    require(all(receipt["source_sha256"][m] == SOURCE_SHA[m] for m in NEW), "New source changed")
    receipt["protected_baseline_order"] = [m for m in order if m not in NEW]
    closure = read_json(repo / ORDINARY / "gate_source_manifest.json", gate, MANIFEST_SHA)
    receipt["actual_import_closure"] = closure["actual_import_closure"]
    registry = read_json(repo / ("lean/registry.d/" + PROJECT + ".json"), gate, REGISTRY_SHA)
    require(registry == {PROJECT: {"modules": [MODULE], "roots": [MODULE],
                                   "endpoints": ENDPOINTS[MODULE]}}, "Wrong ordinary10 registry contract")
    require(gate.checked_read(repo / ORDINARY / (PROJECT + ".json")) ==
            gate.checked_read(repo / ("lean/registry.d/" + PROJECT + ".json")), "Registry checkpoint alias differs")
    sys.path.insert(0, str(repo / "tools"))
    import lean_source
    for module, row in rows.items():
        require(list(lean_source.imports(gate.checked_read(repo / row["path"]).decode())) == row["imports"],
                "Direct imports changed: " + module)
    for path in (repo / "lean/P196").rglob("*.lean"):
        module = str(path.relative_to(repo / "lean"))[:-5].replace("/", ".")
        if module not in NEW:
            require(not (set(lean_source.imports(gate.checked_read(path).decode())) & set(NEW)),
                    "Unchanged reverse importer widens canonical scope: " + module)
    for module, (name, pin, examples, printed) in AUDITS.items():
        raw = gate.checked_read(repo / ORDINARY / name)
        require(sha(raw) == pin, "Explicit imported contract changed: " + name)
        stripped = lean_source.strip(raw.decode())
        require(not list(lean_source.banned_matches(stripped)) and not list(lean_source.meta_matches(stripped)),
                "Forbidden imported-audit construct")
        require(list(lean_source.imports(stripped)) == [module]
                and re.findall(r"^\s*#print\s+axioms\s+(\S+)", stripped, re.M) == printed
                and len(re.findall(r"^\s*example\b", stripped, re.M)) == examples,
                "Explicit imported contract accounting changed")
        source = lean_source.strip(gate.checked_read(repo / rows[module]["path"]).decode())
        require(re.findall(r"^\s*#print\s+axioms\s+(\S+)", source, re.M) == ENDPOINTS[module],
                "Source endpoint list changed")
    receipt["audit_sha256"] = {a[0]: a[1] for a in AUDITS.values()}
    receipt["registry_fragment_sha256"] = REGISTRY_SHA
    receipt["controller_sha256"] = sha(gate.checked_read(repo / ORDINARY / "run_ordinary_gate.py"))
    return order, rows



def baseline_receipts(repo, rows, gate):
    old = read_json(repo / ACCEPTED / "run.json", gate, ACCEPTED_RUN_SHA)
    report = read_json(repo / ACCEPTED / "canonical.json", gate, ACCEPTED_CANONICAL_SHA)
    require(old["status"] == report["status"] == "passed" and not old["errors"] and not report["errors"]
            and old["source_commit"] == report["source_commit"] == BASE
            and old["controller_sha256"] == PRIOR_CONTROLLER_SHA,
            "Pinned glides acceptance is not actual952375 success")
    require(old["checker_source_commit"] == gate.CHECKER_COMMIT
            and old["checker_binary_sha256"] == CHECKER_BINARY_SHA
            and report["compiler_version"] == gate.COMPILER_VERSION
            and report["toolchain"] == gate.TOOLCHAIN
            and report["verification_script_sha256"] == VERIFY_SHA
            and report["verification_support_sha256"] == {"lean_source.py": SUPPORT_SHA}
            and set(report["allowed_axioms"]) == gate.ALLOWED, "Pinned acceptance runtime/checker differs")
    prior_new = {"P196.K1Finite.StoredComplementCarries", "P196.K1Finite.IndependentComplementGlides"}
    prior_selected = prior_new | {"P196.K1Finite.PeriodicComplementCarries"}
    require(set(old["source_sha256"]) == set(rows) - {MODULE}
            and len(old["all_dependency_keys"]) == 50
            and set(old["new_official_acceptances"]) == prior_new, "Pinned actual52 provenance is incomplete")
    expected_stages = {"00_runtime", "01_rules", "02_protected_freshness", "02a_retained_new_freshness",
        "03_build_changed", "04_stored_strict", "05_glides_strict", "06_canonical",
        "07_stored_types", "08_glides_types"}
    require(set(old["stages"]) == expected_stages, "Pinned prior stage set differs")
    for name, stage in old["stages"].items():
        if name == "02a_retained_new_freshness" and stage["status"] == "not-needed":
            require(not old["new_cache_intake"]["accepted_module_keys"], "Unexpected skipped prior freshness")
        else:
            require(stage["status"] == "passed" and stage["returncode"] == 0
                    and not stage["wall_timeout"] and not stage["interrupted"], "Pinned prior stage failed")
    replay = report["phases"]["kernel_replay"]
    require(set(report["requested_build_modules"]) == prior_selected
            and set(report["requested_audit_projects"]) == {"K1IndependentComplementGlides", "K1SteadyComplement"}
            and report["phases"]["axioms"]["endpoint_entries_checked"] == 26
            and set(replay["accepted_module_keys"]) == prior_selected
            and all(replay["accepted_module_keys"][m] == k for m, k in old["new_official_acceptances"].items())
            and replay["accepted_module_keys"]["P196.K1Finite.PeriodicComplementCarries"] ==
                old["all_dependency_keys"]["P196.K1Finite.PeriodicComplementCarries"]
            and replay["incomplete_count"] == 0, "Pinned canonical26 acceptance differs")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        require(report["phases"][phase]["status"] == "passed" and not report["phases"][phase].get("errors"),
                "Pinned canonical phase failed")
    protected = dict(old["all_dependency_keys"])
    require(not (set(protected) & set(old["new_official_acceptances"])), "Prior protected and new sets overlap")
    protected.update(old["new_official_acceptances"])
    require(set(protected) == set(rows) - {MODULE} and len(protected) == 52, "Wrong protected52 set")
    for module, key in protected.items():
        require(re.fullmatch(r"[0-9a-f]{64}", key)
                and old["source_sha256"][module] == report["source_modules_sha256"].get(module) == rows[module]["sha256"],
                "Protected source or accepted key differs from actual acceptance: " + module)
        for field in ("facets_after_build", "facets_after_canonical", "facets_at_end"):
            require(set(old[field][module]) == set(FACETS)
                    and old[field][module] == old["facets_at_end"][module], "Pinned seven-facet binding differs")
    return old, report, protected


def intake_protected(repo, output, receipt, rows, gate, centre):
    selected_cache = os.environ.get("P196_ORDINARY_CACHE_KEY", "")
    require(selected_cache == ACCEPTED_CACHE or
            re.fullmatch(r"serotine68-ordinary-[0-9a-f]{40}-[0-9]+-[0-9]+", selected_cache),
            "No actual accepted glides cache or later ordinary cache was restored")
    old, report, protected = baseline_receipts(repo, rows, gate)
    current = facets(repo, protected, gate)
    expected = {m: old["facets_at_end"][m] for m in protected}
    unchanged(expected, current)
    require(all(centre.key(repo, m, gate) == key for m, key in protected.items()),
            "Protected actual object/trace acceptance key differs; stop for exact product recovery")
    centre.checker_identity(repo, receipt, gate)
    require(receipt.get("checker_binary_sha256") == CHECKER_BINARY_SHA,
            "Actual cached official checker binary is missing or changed")
    ledger_path = repo / "lean/.lake/kernel-replay-ok.json"
    ledger = read_json(ledger_path, gate)
    require(isinstance(ledger, dict), "Malformed acceptance ledger")
    restored = {m: k for m, k in protected.items() if ledger.get(m) != k}
    # This is provenance-backed ledger restoration only; all actual products
    # and their exact accepted keys have already matched the pinned run.
    ledger.update(protected)
    gate.dump(ledger_path, ledger)
    receipt["all_dependency_keys"] = protected
    receipt["all_dependency_facets"] = expected
    receipt["dependency_intake"] = {
        "status": "EXACT_ACCEPTED52_PROTECTED_NO_NATIVE_RECONSTRUCTION", "cache_key": selected_cache,
        "accepted_commit": BASE, "accepted_run_id": ACCEPTED_RUN_ID,
        "run_sha256": ACCEPTED_RUN_SHA, "canonical_sha256": ACCEPTED_CANONICAL_SHA,
        "restored_ledger_entries_from_pinned_actual_acceptance": restored,
        "protected_count": 52, "actual_import_dependency_count": 6, "reconstructed_modules": [], "fresh_replayed_dependencies": [],
    }
    destination = output / "baseline-acceptance"
    destination.mkdir()
    for name in ("run.json", "canonical.json"):
        (destination / name).write_bytes(gate.checked_read(repo / ACCEPTED / name, 16 << 20))



def guard_protected(repo, receipt, gate, centre):
    protected = receipt["all_dependency_keys"]
    unchanged(receipt["all_dependency_facets"], facets(repo, protected, gate))
    ledger = read_json(repo / "lean/.lake/kernel-replay-ok.json", gate)
    require(all(centre.key(repo, m, gate) == k == ledger.get(m) for m, k in protected.items()),
            "Protected accepted dependency key changed")
    prior = receipt.get("new_cache_intake", {}).get("accepted_module_keys", {})
    if prior:
        unchanged(receipt["new_cache_intake"]["accepted_facets"], facets(repo, prior, gate))
        require(all(centre.key(repo, m, gate) == k == ledger.get(m) for m, k in prior.items()),
                "A retained actual new-module acceptance changed")



def report_contract(report, gate, prior_count):
    require(report["mode"] == "changed" and report["base"] == BASE
            and report["compiler_version"] == gate.COMPILER_VERSION and report["toolchain"] == gate.TOOLCHAIN
            and report["verification_script_sha256"] == VERIFY_SHA
            and report["verification_support_sha256"] == {"lean_source.py": SUPPORT_SHA}
            and set(report["allowed_axioms"]) == gate.ALLOWED, "Canonical contract differs")
    require(report["requested_build_modules"] == SELECTED
            and report["requested_audit_projects"] == [PROJECT]
            and report["phases"]["rules"]["status"] == "passed"
            and report["phases"]["build"]["status"] == "passed", "Canonical selected1 scope/build differs")
    replay = report["phases"]["kernel_replay"]
    require(prior_count in (0, 1) and replay["module_count"] == 1 and replay["batch_size"] == 1
            and replay["accepted_unchanged_count"] == prior_count
            and replay["requested_replay_count"] == 1 - prior_count
            and set(replay["accepted_module_keys"]) <= {MODULE},
            "Canonical replay widened scope or failed to reuse actual prior ordinary acceptance")


def prepare_new_cache(repo, output, receipt, gate, centre):
    ledger_path = repo / "lean/.lake/kernel-replay-ok.json"
    ledger = read_json(ledger_path, gate)
    cache = repo / PROGRESS
    valid, reason = {}, "No prior actual ordinary canonical acceptance"
    try:
        manifest = read_json(cache / "manifest.json", gate)
        require(set(manifest["files"]) == set(CACHE_FILES), "Wrong cached actual evidence files")
        for name, pin in manifest["files"].items():
            raw = gate.checked_read(cache / name, 16 << 20)
            require(len(raw) == pin["bytes"] and sha(raw) == pin["sha256"], "Cached actual evidence changed")
        old = read_json(cache / "run.json", gate)
        report = read_json(cache / "canonical.json", gate)
        report_contract(report, gate, len(old["new_cache_intake"]["accepted_module_keys"]))
        require(old["base"] == BASE and report["source_commit"] == old["source_commit"]
                and old["checker_source_commit"] == gate.CHECKER_COMMIT
                and old["checker_binary_sha256"] == CHECKER_BINARY_SHA
                and old["all_dependency_keys"] == receipt["all_dependency_keys"]
                and old["all_dependency_facets"] == receipt["all_dependency_facets"],
                "Cached prior acceptance lacks matching source/checker/dependency provenance")
        for stage, filename in (("03_build_new", "build.log"), ("04_source_strict", "source-strict.log")):
            row = old["stages"][stage]
            require(row["status"] == "passed" and row["returncode"] == 0
                    and not row["wall_timeout"] and not row["interrupted"]
                    and sha(gate.checked_read(cache / filename, 16 << 20)) == row["log_sha256"],
                    "Cached new acceptance lacks actual strict-build logs")
        require(sha(gate.checked_read(cache / "canonical.log", 16 << 20)) == old["stages"]["05_canonical"]["log_sha256"],
                "Cached canonical execution log differs")
        canonical_new = {m: k for m, k in report["phases"]["kernel_replay"]["accepted_module_keys"].items() if m in NEW}
        require(manifest["accepted_module_keys"] == old["new_official_acceptances"] == canonical_new,
                "Cached accepted-key receipt differs from the actual canonical report")
        for module, key in canonical_new.items():
            if (report["source_modules_sha256"].get(module) == old["source_sha256"].get(module) == SOURCE_SHA[module]
                    and centre.key(repo, module, gate) == key
                    and old["facets_after_build"][module] == old["facets_at_end"][module] == facets(repo, [module], gate)[module]
                    and set(old["facets_at_end"][module]) == set(FACETS)):
                valid[module] = key
        prior = output / "prior-canonical-evidence"
        prior.mkdir()
        for name in ["manifest.json", *CACHE_FILES]:
            (prior / name).write_bytes(gate.checked_read(cache / name, 16 << 20))
        reason = "Exact current-source/current-object actual prior canonical acceptances only"
    except (OSError, ValueError, KeyError, TypeError, RuntimeError) as exc:
        valid = {}
        reason = type(exc).__name__ + ": " + str(exc)
    unbound = [m for m in NEW if m in ledger and m not in valid and ledger[m] == centre.key(repo, m, gate)]
    require(not unbound, "Current new-module acceptance keys need their preserved actual receipts; do not replay: " + str(unbound))
    removed = {m: ledger[m] for m in NEW if m in ledger and m not in valid}
    for module in NEW:
        ledger.pop(module, None)
    ledger.update(valid)
    gate.dump(ledger_path, ledger)
    receipt["new_cache_intake"] = {
        "accepted_module_keys": valid, "accepted_facets": facets(repo, valid, gate),
        "removed_stale_keys": removed, "evidence": reason,
    }



def validate_canonical(repo, output, receipt, gate, centre):
    report = read_json(output / "canonical.json", gate)
    report_contract(report, gate, len(receipt["new_cache_intake"]["accepted_module_keys"]))
    require(report["source_commit"] == receipt["source_commit"]
            and all(report["source_modules_sha256"].get(m) == h for m, h in receipt["source_sha256"].items()),
            "Canonical source binding differs")
    centre.checker_identity(repo, receipt, gate)
    require(receipt.get("checker_binary_sha256") == CHECKER_BINARY_SHA, "Canonical official checker differs")
    guard_protected(repo, receipt, gate, centre)
    after = facets(repo, receipt["source_sha256"], gate)
    unchanged(receipt["facets_after_build"], after)
    receipt["facets_after_canonical"] = after
    ledger = read_json(repo / "lean/.lake/kernel-replay-ok.json", gate)
    accepted = report["phases"]["kernel_replay"]["accepted_module_keys"]
    for module, key in accepted.items():
        require(centre.key(repo, module, gate) == key == ledger.get(module), "Canonical same-object key differs")
    # Preserve an actual completed new replay if a later axiom or imported
    # type audit fails. Exact prior products remain reusable on the retry.
    receipt["new_official_acceptances"] = {m: k for m, k in accepted.items() if m in NEW}
    require(report["status"] == "passed" and not report["errors"], "Canonical report remains incomplete")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        require(report["phases"][phase]["status"] == "passed" and not report["phases"][phase].get("errors"),
                "Canonical phase failed: " + phase)
    require(set(accepted) == set(SELECTED) and report["phases"]["kernel_replay"]["incomplete_count"] == 0,
            "Incomplete selected-module canonical acceptance")
    require(report["phases"]["axioms"]["endpoint_entries_checked"] == 10
            and set(report["endpoint_audits"]) == {PROJECT}, "Wrong canonical10 axiom scope")
    observed = report["endpoint_audits"][PROJECT]
    expected = ENDPOINTS[MODULE]
    require(set(observed["requested"]) == set(expected) and set(observed["observed_axioms"]) == set(expected)
            and all(set(value) <= gate.ALLOWED for value in observed["observed_axioms"].values()),
            "Canonical endpoint axiom contract differs")


def preserve(repo, output, receipt, gate):
    candidates = set()
    for module in receipt.get("source_sha256", {}):
        candidates.add(repo / "lean" / (module.replace(".", "/") + ".lean"))
        candidates.update(facet_path(repo, module, suffix) for suffix in FACETS)
    for name in ("run_ordinary_gate.py", "source_manifest.json", "gate_source_manifest.json",
                 "baseline_source_manifest.json", "input_pins.json", "ordinary_workflow.yml",
                 "K1OrdinaryCentreReturns.json", "source_review.json", "README.md",
                 *[a[0] for a in AUDITS.values()]):
        candidates.add(repo / ORDINARY / name)
    for relative in ("tools/verify.py", "tools/lean_source.py", ".github/workflows/verify.yml",
                     ".github/workflows/research-serotine68-parityflip.yml", "lean/lean-toolchain",
                     "lean/lakefile.toml", "lean/.lake/kernel-replay-ok.json",
                     "lean/registry.d/" + PROJECT + ".json", CHECKPOINT + "/run_gate.py",
                     CHECKPOINT + "/centre_run_gate.py", ACCEPTED + "/run.json", ACCEPTED + "/canonical.json"):
        candidates.add(repo / relative)
    prior = repo / PROGRESS
    if prior.is_dir():
        candidates.update(p for p in prior.rglob("*") if p.is_file())
    retained = {}
    for path in sorted(candidates):
        if not path.is_file() or path.is_symlink():
            continue
        raw = gate.checked_read(path)
        relative = str(path.relative_to(repo))
        alias = relative.replace("/.lake/", "/lake/")
        destination = output / "selected/files" / alias
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(raw)
        retained[relative] = {"bytes": len(raw), "sha256": sha(raw), "artifact_path": str(destination.relative_to(output))}
    receipt["retained_files"] = retained
    receipt["facets_at_end"] = facets(repo, receipt.get("source_sha256", {}), gate)



def cache_acceptances(repo, output, receipt, gate):
    if not receipt.get("new_official_acceptances"):
        return
    require(receipt["checker_source_commit"] == gate.CHECKER_COMMIT
            and receipt["checker_binary_sha256"] == CHECKER_BINARY_SHA, "Unbound new acceptance cache")
    cache = repo / PROGRESS
    cache.mkdir(parents=True, exist_ok=True)
    manifest = {"accepted_module_keys": receipt["new_official_acceptances"], "files": {}}
    for name, relative in CACHE_FILES.items():
        raw = gate.checked_read(output / relative, 16 << 20)
        temporary = cache / (name + ".pending")
        temporary.write_bytes(raw)
        os.replace(temporary, cache / name)
        manifest["files"][name] = {"sha256": sha(raw), "bytes": len(raw)}
    gate.dump(cache / "manifest.json", manifest)



def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    repo, output = args.repo.resolve(), args.output.absolute()
    gate, centre = controls(repo)
    def interrupted(signum, frame):
        raise KeyboardInterrupt(f"Received signal {signum}")
    signal.signal(signal.SIGTERM, interrupted)
    signal.signal(signal.SIGINT, interrupted)
    require(not output.exists(), "Use a fresh ordinary-gate evidence directory")
    output.mkdir(parents=True)
    (output / "logs").mkdir()
    receipt = {
        "status": "incomplete", "started_at": gate.utc(), "base": BASE,
        "new_modules": NEW, "canonical_selected_modules": SELECTED,
        "new_endpoints": ENDPOINTS[MODULE], "new_concrete_classifiers": 8, "new_generic_interfaces": 2,
        "protected_baseline_count": 52, "actual_import_dependency_count": 6,
        "imported_type_contract_count": 10, "canonical_endpoint_entry_count": 10,
        "stages": {name: {"status": "not-started"} for name in STAGES},
        "limits": {"wall_seconds_per_stage": gate.LIMIT, "address_space_bytes": gate.AS_LIMIT,
                   "cpu_count": 1, "lean_threads": 1}, "new_official_acceptances": {},
    }
    env = dict(os.environ, LEAN_NUM_THREADS="1", KERNEL_REPLAY_JOBS="1",
               KERNEL_REPLAY_BATCH_SIZE="1", KERNEL_REPLAY_BUDGET_MIN="19")
    for name in ("LEAN_PATH", "LEAN_SYSROOT", "LEAN4CHECKER", "KERNEL_REPLAY_CHUNK_SIZE"):
        env.pop(name, None)
    failures = []
    rows = {}
    try:
        gate.dump(output / "run.json", receipt)
        order, rows = preflight(repo, receipt, gate)
        intake_protected(repo, output, receipt, rows, gate, centre)
        prepare_new_cache(repo, output, receipt, gate, centre)
        guard_protected(repo, receipt, gate, centre)
        gate.dump(output / "run.json", receipt)
        gate.run_stage("00_runtime", ["lean", "--version"], repo / "lean", env, output, receipt)
        require(gate.checked_read(output / "logs/00_runtime.log").decode().strip() == gate.COMPILER_VERSION,
                "Actual compiler version differs")
        gate.run_stage("01_rules", [sys.executable, "tools/verify.py", "--rules-only", "--report-json", str(output / "rules.json")],
                       repo, env, output, receipt)
        protected = [m for m in order if m not in NEW]
        gate.run_stage("02_protected_freshness", ["lake", "--no-build", "build", *protected],
                       repo / "lean", env, output, receipt)
        guard_protected(repo, receipt, gate, centre)
        prior = receipt["new_cache_intake"]["accepted_module_keys"]
        if prior:
            gate.run_stage("02a_retained_new_freshness", ["lake", "--no-build", "build", *[m for m in NEW if m in prior]],
                           repo / "lean", env, output, receipt)
            guard_protected(repo, receipt, gate, centre)
        else:
            receipt["stages"]["02a_retained_new_freshness"] = {"status": "not-needed", "reason": "No prior current new acceptance"}
        gate.run_stage("03_build_new", ["lake", "build", *NEW], repo / "lean", env, output, receipt)
        guard_protected(repo, receipt, gate, centre)
        receipt["facets_after_build"] = facets(repo, order, gate)
        require(all(set(pins) == set(FACETS) for pins in receipt["facets_after_build"].values()),
                "New build lacks complete actual seven-facet products")
        for module, stage in ((MODULE, "04_source_strict"),):
            before = facets(repo, order, gate)
            gate.run_stage(stage, ["lake", "env", "lean", "-j1", "-s65536", "-DautoImplicit=false",
                                  "-DElab.async=false", "-DwarningAsError=true", "-R", ".",
                                  module.replace(".", "/") + ".lean"],
                           repo / "lean", env, output, receipt)
            unchanged(before, facets(repo, order, gate))
            guard_protected(repo, receipt, gate, centre)
        require(source_hashes(repo, rows, gate) == receipt["source_sha256"], "Source changed during strict elaboration")
        centre.checker_identity(repo, receipt, gate)
        require(receipt.get("checker_binary_sha256") == CHECKER_BINARY_SHA, "Prepared official checker changed")
        env["LEAN4CHECKER"] = str(repo / "lean/.lake/lean4checker/.lake/build/bin/lean4checker")
        gate.dump(output / "ledger_before_canonical.json", read_json(repo / "lean/.lake/kernel-replay-ok.json", gate))
        gate.dump(output / "run.json", receipt)
        try:
            gate.run_stage("05_canonical", [sys.executable, "tools/verify.py", "--changed", BASE,
                                            "--report-json", str(output / "canonical.json")], repo, env, output, receipt)
        except RuntimeError as exc:
            failures.append(str(exc))
        gate.dump(output / "ledger_after_canonical.json", read_json(repo / "lean/.lake/kernel-replay-ok.json", gate))
        try:
            validate_canonical(repo, output, receipt, gate, centre)
        except (OSError, ValueError, KeyError, TypeError, RuntimeError) as exc:
            failures.append(type(exc).__name__ + ": " + str(exc))
        for module, stage in ((MODULE, "06_imported_types"),):
            accepted = receipt["new_official_acceptances"].get(module)
            if not accepted or centre.key(repo, module, gate) != accepted:
                receipt["stages"][stage] = {"status": "not-run", "reason": "No current actual canonical acceptance"}
                failures.append("Missing actual canonical acceptance: " + module)
                continue
            before = facets(repo, order, gate)
            try:
                gate.run_stage(stage, ["lake", "env", "lean", "-DwarningAsError=true", str(repo / ORDINARY / AUDITS[module][0])],
                               repo / "lean", env, output, receipt)
                observed = centre.axiom_output(gate.checked_read(output / "logs" / (stage + ".log")), AUDITS[module][3], gate)
                unchanged(before, facets(repo, order, gate))
                guard_protected(repo, receipt, gate, centre)
                receipt.setdefault("imported_type_axioms", {})[module] = observed
            except RuntimeError as exc:
                failures.append(str(exc))
        guard_protected(repo, receipt, gate, centre)
        require(source_hashes(repo, rows, gate) == receipt["source_sha256"]
                and all(sha(gate.checked_read(repo / ORDINARY / a[0])) == a[1] for a in AUDITS.values()),
                "Source or explicit imported contract changed during gate")
        require(not failures and set(receipt.get("imported_type_axioms", {})) == set(NEW),
                "Finite ordinary gate remains incomplete: " + "; ".join(failures))
        receipt["status"] = "passed"
    except BaseException as exc:
        failures.append(type(exc).__name__ + ": " + str(exc))
        receipt["status"] = "failed"
    finally:
        if (output / "canonical.json").is_file() and not receipt.get("new_official_acceptances"):
            try:
                validate_canonical(repo, output, receipt, gate, centre)
            except (OSError, ValueError, KeyError, TypeError, RuntimeError):
                pass
        if receipt.get("all_dependency_keys"):
            try:
                guard_protected(repo, receipt, gate, centre)
            except BaseException as exc:
                failures.append("Protected preservation: " + type(exc).__name__ + ": " + str(exc))
                receipt["status"] = "failed"
                receipt["new_official_acceptances"] = {}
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
            failures.append("Acceptance cache: " + type(exc).__name__ + ": " + str(exc))
            receipt["status"] = "failed"
            gate.dump(output / "run.json", receipt)
        print(json.dumps({"status": receipt["status"], "evidence": str(output), "errors": failures}))
    return 0 if receipt["status"] == "passed" else 1



if __name__ == "__main__":
    raise SystemExit(main())

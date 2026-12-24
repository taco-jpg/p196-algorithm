#!/usr/bin/env python3
"""Fresh aggregate proofs over strictly imported finite-leaf receipts.
The finite Gate.verify source is unchanged; historical receipts stay historical.
No kernel replay ledger is read, installed, or synthesized.
"""
from __future__ import annotations
import argparse
import importlib.util
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
from intake import (require, digest, strict_json, unchanged_package,
                    validate_preparation, validate_module_receipt, unique_imports,
                    require_same_snapshot, validate_artifact_metadata, validate_extracted_zip)
from download import discover, artifact_requests, GitHub

def load_foundation(config):
    path = ROOT / config["finite"]["driver_path"]
    require(digest(path) == config["finite"]["driver_sha256"], "Finite Gate source changed")
    spec = importlib.util.spec_from_file_location("x07_original_finite_gate", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def load_finite_plan(config, foundation):
    path = ROOT / config["finite"]["plan_path"]
    require(digest(path) == config["finite"]["plan_sha256"], "Frozen finite plan changed")
    plan = strict_json(path)
    foundation.validate_plan(plan)
    require(plan["toolchain"] == "leanprover/lean4:v4.19.0", "Wrong finite toolchain")
    require(config["finite"]["source_commit"] == "73399d4df9baa37f933f2bf4f3289ab1ee5103aa",
            "Unexpected reviewed finite source")
    return plan

def validate_inherited_configuration(aggregate, finite):
    for path, expected in finite["protected_git_blobs"].items():
        require(aggregate.get("protected_git_blobs", {}).get(path) == expected,
                "Inherited protected Git input omitted or changed: " + path)
    require(set(finite["absent_trusted_paths"]).issubset(
                aggregate.get("absent_trusted_paths", [])),
            "Inherited absent trusted configuration check was omitted")

def make_gate_class(foundation):
    class AggregateGate(foundation.Gate):
        def __init__(self, args, config, finite_plan):
            self.args = args
            self.args.shard = 0
            self.config = config
            self.finite_plan = finite_plan
            self.manifest_path = Path(args.manifest).resolve()
            # Configure the original Gate's plan digest; its source is not edited.
            foundation.PLAN_PATH = self.manifest_path
            self.plan = dict(config["aggregate"])
            self.plan["common_modules"] = finite_plan["common_modules"] + finite_plan["leaves"]
            self.leaves = [dict(row) for row in self.plan["modules"]]
            require(len(self.leaves) >= 4, "Aggregate modules are not fully configured")
            required = {"P196.X07AdaptiveZeros.FrontTriplePotential",
                        "P196.X07AdaptiveZeros.FrontTripleReturn",
                        "P196.X07AdaptiveZeros.CoupledRankCertificate"}
            require(required.issubset(row["module"] for row in self.leaves), "Missing aggregate")
            require(self.plan.get("consumer_module") in [row["module"] for row in self.leaves],
                    "Final consumer is missing")
            require(re.fullmatch(r"[0-9a-f]{40}", args.source_commit or "") is not None,
                    "Exact aggregate source commit is required externally")
            for row in self.leaves:
                require(re.fullmatch(r"[0-9a-f]{64}", row.get("source_sha256") or "") is not None,
                        "Unpinned aggregate source: " + row["module"])
                require(row["path"] == (Path("lean") / foundation.module_rel(row["module"])).as_posix()
                        and row.get("endpoints"), "Bad aggregate registration")
                row["origin_commit"] = args.source_commit
                row["origin_path"] = row["path"]
                row["git_blob"] = subprocess.run(
                    ["git", "hash-object", "--", row["path"]], cwd=ROOT,
                    text=True, capture_output=True, check=True).stdout.strip()
            self.plan["leaves"] = self.leaves
            for key in ("official_checker", "allowed_axioms", "toolchain"):
                require(self.plan[key] == finite_plan[key], "Changed trusted " + key)
            validate_inherited_configuration(self.plan, finite_plan)
            for path in ("tools/verify.py", "tools/lean_source.py", "lean/lean-toolchain",
                         "lean/lakefile.toml", "lean/lake-manifest.json"):
                require(self.plan["protected_sha256"].get(path)
                        == finite_plan["protected_sha256"][path], "Changed trusted source: " + path)
            require(self.plan["protected_sha256"].get(config["finite"]["driver_path"])
                    == config["finite"]["driver_sha256"], "Original Gate is not protected")
            self.limits = {key: self.plan["limits"][key] for key in
                           ("address_space_bytes", "cpu_seconds", "wall_seconds")}
            for key, value in self.limits.items():
                require(0 < value <= finite_plan["limits"][key], "Invalid resource limit")
            self.plan["dependency_artifact"] = {
                key: config["base"][key] for key in ("run_id", "run_attempt", "source_commit")}
            self.all_entries = {row["module"]: row
                                for row in self.plan["common_modules"] + self.leaves}
            require(len(self.all_entries) == 63 + len(self.leaves), "Repeated selected module")
            endpoints = [e for row in self.leaves for e in row["endpoints"]]
            require(len(set(endpoints)) == len(endpoints), "Repeated aggregate endpoint")
            self.directory = Path(args.out).resolve() / "aggregate"
            self.directory.mkdir(parents=True, exist_ok=True)
            self.context_path = self.directory / "prepare/receipt.json"
            spec = importlib.util.spec_from_file_location(
                "x07_unchanged_source_scanner", ROOT / "tools/lean_source.py")
            require(digest(ROOT / "tools/lean_source.py")
                    == finite_plan["protected_sha256"]["tools/lean_source.py"], "Source scanner changed")
            self.scanner = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(self.scanner)
            self.prepare_record = strict_json(self.context_path) if self.context_path.is_file() else None
            self.imported = self.prepare_record.get("imported_dependencies", {}) if self.prepare_record else {}

        def aggregate_directory(self, module):
            index = next(i for i, row in enumerate(self.leaves) if row["module"] == module)
            return self.directory / ("module-" + str(index))

        def raw_snapshot(self, module, overrides=None):
            overrides = overrides or {}
            records = []
            for dependency in self.closure([module]):
                row = {"module": dependency,
                       "source_sha256": digest(foundation.LEAN / foundation.module_rel(dependency)),
                       "imports": self.dependencies(dependency)}
                if dependency != module:
                    if dependency in overrides:
                        obj = Path(overrides[dependency]["object_path"])
                        trace = None
                    else:
                        obj = foundation.LEAN / ".lake/build/lib/lean" / foundation.module_rel(dependency, ".olean")
                        trace = obj.with_suffix(".trace")
                    require(obj.is_file(), "Missing exact dependency object: " + dependency)
                    row["olean_sha256"] = digest(obj)
                    row["trace_sha256"] = digest(trace) if trace and trace.is_file() else None
                records.append(row)
            return records

        def validate_fresh_dependency(self, module):
            current = {"source_commit": self.prepare_record["source_commit"],
                       "plan_sha256": digest(self.manifest_path)}
            return validate_module_receipt(self.aggregate_directory(module),
                self.context_path.parent, self.prepare_record, self.all_entries[module],
                current, self.plan, foundation, 0)

        def snapshot(self, module):
            records = self.raw_snapshot(module)
            for row in records:
                dependency = row["module"]
                if dependency == module:
                    continue
                if dependency in self.imported:
                    record = self.imported[dependency]
                    unchanged_package(record["package"], record["package_manifest"])
                    require(record["source_sha256"] == row["source_sha256"]
                            and record["olean_sha256"] == row["olean_sha256"]
                            and row["trace_sha256"] is None,
                            "Imported object/source changed: " + dependency)
                elif dependency in self.all_entries:
                    record = self.validate_fresh_dependency(dependency)
                    require(record["source_sha256"] == row["source_sha256"]
                            and record["olean_sha256"] == row["olean_sha256"]
                            and row["trace_sha256"] is None,
                            "Fresh aggregate dependency changed: " + dependency)
                else:
                    recovered = self.prepare_record["dependency_recovery"]["recovered"].get(dependency)
                    require(recovered is not None and recovered["source_sha256"] == row["source_sha256"]
                            and recovered["olean_sha256"] == row["olean_sha256"]
                            and recovered["trace_sha256"] == row["trace_sha256"],
                            "Accepted-base dependency changed: " + dependency)
            return records

        def import_finite(self, inventory):
            finite, plan = self.config["finite"], self.finite_plan
            require(inventory.get("status") == "downloaded_not_mathematically_validated",
                    "Artifact discovery was not complete")
            run = inventory.get("finite_run", {})
            require(run.get("head_sha") == finite["source_commit"]
                    and str(run.get("id")) == str(finite["run_id"])
                    and str(run.get("run_attempt")) == str(finite["run_attempt"])
                    and run.get("status") == "completed" and run.get("conclusion") == "success"
                    and run.get("path") == finite["workflow_path"], "Wrong finite-run inventory")
            artifacts = inventory["artifacts"]
            names = [row["name"] for row in artifacts]
            expected = artifact_requests(self.config, plan)
            require(len(set(names)) == len(names), "Duplicate artifact in inventory")
            expected_names = {row["name"] for row in expected} | {self.config["base"]["artifact_name"]}
            require(set(names) == expected_names, "Incomplete or extra artifact inventory")
            by_name = {row["name"]: row for row in artifacts}
            api = GitHub(self.config["repository"], os.environ.get("GITHUB_TOKEN", ""))
            current_run = api.json(f'/actions/runs/{finite["run_id"]}')
            for key in ("id", "head_sha", "run_attempt", "status", "conclusion", "path"):
                require(current_run.get(key) == run.get(key), "Finite-run provenance changed")
            remote_rows = {row["id"]: row for row in api.artifacts(finite["run_id"])}
            selected = {}
            for request in expected:
                row = by_name[request["name"]]
                for key, value in request.items():
                    require(row.get(key) == value, "Artifact assignment changed")
                expected_meta = {"run_id": finite["run_id"], "source_commit": finite["source_commit"],
                                 "name": request["name"]}
                expected_digest = validate_artifact_metadata(row["metadata"], expected_meta)
                remote = remote_rows.get(row["metadata"]["id"])
                require(remote is not None, "Artifact identity is not in the authenticated run")
                for key in ("id", "name", "size_in_bytes", "digest", "workflow_run", "expired"):
                    require(remote.get(key) == row["metadata"].get(key),
                            "Artifact metadata differs from authenticated GitHub response")
                require(row["zip_sha256"] == expected_digest
                        and digest(row["archive"]) == expected_digest
                        and Path(row["archive"]).stat().st_size == row["metadata"]["size_in_bytes"],
                        "Original artifact ZIP changed")
                validate_extracted_zip(row["archive"], row["directory"])
                selected[request["name"]] = row
            preparations, evidence = {}, []
            prefix = f'x07-finite-{finite["run_id"]}-{finite["run_attempt"]}'
            for shard in range(8):
                package = selected[f"{prefix}-s{shard}-prepare"]["directory"]
                preparations[shard] = (package, validate_preparation(package, finite, plan))
                for slot, entry in enumerate(plan["common_modules"]):
                    leaf = selected[f"{prefix}-s{shard}-common{slot}"]["directory"]
                    evidence.append(validate_module_receipt(leaf, package, preparations[shard][1],
                                    entry, finite, plan, foundation, shard))
            for entry in plan["leaves"]:
                shard = entry["shard"]
                package, preparation = preparations[shard]
                leaf = selected[f'{prefix}-s{shard}-leaf{entry["slot"]}']["directory"]
                evidence.append(validate_module_receipt(leaf, package, preparation,
                                entry, finite, plan, foundation, shard))
            require(len(evidence) == 77, "Not all shard receipt copies were validated")
            imported = unique_imports(evidence, [row["module"] for row in plan["common_modules"] + plan["leaves"]])
            # Validate every historical before/after snapshot against the planned exact
            # object map before any selected dependency object is installed.
            for record in evidence:
                require_same_snapshot(record["snapshot"], self.raw_snapshot(record["module"], imported))
            for module, record in imported.items():
                target = foundation.LEAN / ".lake/build/lib/lean" / foundation.module_rel(module, ".olean")
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(record["object_path"], target)
                for extension in (".trace", ".ilean"):
                    stale = target.with_suffix(extension)
                    if stale.exists():
                        stale.unlink()
            for record in evidence:
                require_same_snapshot(record["snapshot"], self.raw_snapshot(record["module"]))
            return imported, {
                "status": "passed", "unique_modules": 63, "leaf_modules": 61,
                "common_receipts_checked": 16, "leaf_receipts_checked": 61,
                "historical_source_commit": finite["source_commit"],
                "historical_run_id": finite["run_id"],
                "artifacts": artifacts, "imported_dependencies": imported,
                "all_receipt_copies": evidence,
                "fresh_leaf_replays_in_aggregate_job": 0, "ledger_written": False}

        def prepare(self):
            output = self.context_path.parent
            output.mkdir(parents=True, exist_ok=True)
            record = {"schema": 1, "status": "incomplete", "shard": 0,
                      "started_at_utc": foundation.now(), "plan_sha256": digest(self.manifest_path),
                      "aggregate_driver_sha256": digest(Path(__file__)),
                      "foundation_driver_sha256": self.config["finite"]["driver_sha256"],
                      "run_id": os.environ.get("GITHUB_RUN_ID"),
                      "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
                      "ledger_policy": "No replay ledger is read, installed, or synthesized"}
            foundation.write_json(self.context_path, record)
            try:
                record["protected_inputs"] = self.protected_inputs()
                _, commit = self.require(["git", "rev-parse", "HEAD"], output / "commit", ROOT)
                require(commit == self.args.source_commit, "Aggregate HEAD differs from external pin")
                record["source_commit"] = commit
                for entry in self.all_entries.values():
                    committed = subprocess.run(["git", "show", commit + ":" + entry["path"]],
                        cwd=ROOT, capture_output=True, check=True).stdout
                    import hashlib
                    require(hashlib.sha256(committed).hexdigest() == entry["source_sha256"],
                            "Selected source is not the committed pinned source")
                _, compiler = self.require(["lake", "env", "lean", "--version"], output / "compiler")
                require(re.search(r"\bversion 4\.19\.0(?:\b|,)", compiler) is not None,
                        "Wrong aggregate compiler version")
                record["compiler_version"] = compiler
                _, prefix = self.require(["lake", "env", "lean", "--print-prefix"], output / "prefix")
                record["compiler_executable_sha256"] = digest(Path(prefix) / "bin/lean")
                rules_path = output / "rules.json"
                self.require(["python3", "-B", "tools/verify.py", "--rules-only",
                              "--report-json", str(rules_path)], output / "rules_process", ROOT)
                rules = strict_json(rules_path)
                require(rules.get("status") == "passed" and rules.get("mode") == "rules-only"
                        and rules.get("phases", {}).get("rules", {}).get("status") == "passed",
                        "Unchanged official source rules failed")
                record["rules_report_sha256"] = digest(rules_path)
                inventory_path = Path(self.args.inventory).resolve()
                inventory = strict_json(inventory_path)
                record["inventory_sha256"] = digest(inventory_path)
                base = self.config["base"]
                matches = [row for row in inventory["artifacts"] if row["kind"] == "base"]
                require(len(matches) == 1, "Missing or repeated accepted-base artifact")
                incoming = matches[0]
                expected = {"id": base["artifact_id"], "name": base["artifact_name"],
                            "run_id": base["run_id"], "source_commit": base["source_commit"],
                            "zip_sha256": base["zip_sha256"]}
                validate_artifact_metadata(incoming["metadata"], expected)
                require(incoming["zip_sha256"] == base["zip_sha256"]
                        and digest(incoming["archive"]) == base["zip_sha256"],
                        "Accepted-base ZIP differs from reviewed pin")
                validate_extracted_zip(incoming["archive"], incoming["directory"])
                if base.get("verification_sha256"):
                    require(digest(Path(incoming["directory"]) / "verification.json")
                            == base["verification_sha256"], "Wrong accepted-base original report")
                record["dependency_recovery"] = self.restore(
                    incoming["directory"], output / "base_recovery")
                require(record["dependency_recovery"]["status"] == "complete",
                        "Accepted base lacks exact required objects; no broad rebuild is permitted")
                imported, intake_report = self.import_finite(inventory)
                self.imported = imported
                record["imported_dependencies"] = imported
                foundation.write_json(output / "finite_intake.json", intake_report)
                record["finite_intake_sha256"] = digest(output / "finite_intake.json")
                record["checker"] = self.bootstrap_checker(output / "checker")
                record["status"] = "ready"
                record["imported_leaf_replays_performed"] = 0
                record["ledger_written"] = False
            except Exception as error:
                record["status"] = "failed"
                record["error"] = repr(error)
            record["completed_at_utc"] = foundation.now()
            foundation.write_json(self.context_path, record)
            self.prepare_record = record
            return 0 if record["status"] == "ready" else 1

        def finish(self):
            result = {"schema": 1, "status": "incomplete", "fresh_modules": [],
                      "historical_leaf_count": 61, "historical_common_count": 2,
                      "ledger_written": False, "imported_leaf_replays_performed": 0}
            try:
                require(self.prepare_record and self.prepare_record.get("status") == "ready",
                        "No fully validated intake")
                require(digest(self.context_path.parent / "finite_intake.json")
                        == self.prepare_record["finite_intake_sha256"], "Intake report changed")
                intake = strict_json(self.context_path.parent / "finite_intake.json")
                for row in intake["all_receipt_copies"]:
                    unchanged_package(row["package"], row["package_manifest"])
                    require_same_snapshot(row["snapshot"], self.raw_snapshot(row["module"]))
                for entry in self.leaves:
                    record = self.validate_fresh_dependency(entry["module"])
                    require_same_snapshot(record["snapshot"], self.snapshot(entry["module"]))
                    result["fresh_modules"].append({
                        "module": entry["module"], "source_sha256": record["source_sha256"],
                        "olean_sha256": record["olean_sha256"],
                        "receipt_sha256": record["receipt_sha256"],
                        "endpoints": entry["endpoints"], "fresh_replay_in_this_job": True})
                require(self.protected_inputs() == self.prepare_record["protected_inputs"],
                        "Protected inputs changed after preparation")
                result["status"] = "passed"
                result["historical_intake_sha256"] = self.prepare_record["finite_intake_sha256"]
                result["scope"] = "Exact fresh aggregate endpoints over the validated historical proof objects"
            except Exception as error:
                result["status"] = "failed"
                result["error"] = repr(error)
            result["completed_at_utc"] = foundation.now()
            foundation.write_json(self.directory / "summary.json", result)
            return 0 if result["status"] == "passed" else 1

    return AggregateGate

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("discover", "prepare", "verify", "finish"))
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--inventory", type=Path)
    parser.add_argument("--source-commit")
    parser.add_argument("--slot", type=int)
    args = parser.parse_args()
    config = strict_json(args.manifest)
    foundation = load_foundation(config)
    finite_plan = load_finite_plan(config, foundation)
    if args.action == "discover":
        return discover(config, finite_plan, args.out / "discovery", foundation.write_json)
    try:
        gate = make_gate_class(foundation)(args, config, finite_plan)
        if args.action == "prepare":
            require(args.inventory is not None, "Exact inventory is required")
            return gate.prepare()
        if args.action == "verify":
            require(args.slot is not None and 0 <= args.slot < len(gate.leaves),
                    "Unknown aggregate slot")
            entry = gate.leaves[args.slot]
            # No copied or weakened verification code: compile, new official checker
            # process, and exact endpoint audit are the original Gate.verify method.
            return gate.verify(entry, gate.aggregate_directory(entry["module"]))
        return gate.finish()
    except Exception as error:
        foundation.write_json(args.out / "initialization_failure.json",
                              {"status": "blocked", "error": repr(error),
                               "ledger_written": False})
        return 1

if __name__ == "__main__":
    raise SystemExit(main())




#!/usr/bin/env python3
"""Read actual proof receipts and preserve an exact, portable acceptance snapshot.

This program never invokes Lean, a solver, Git, or a network tool. It writes
only within this root's publication directory. Small immutable donor evidence
is copied once; an existing different copy is an error, never overwritten.
"""
from pathlib import Path
from collections import Counter
import argparse
import datetime
import hashlib
import json
import re
import shutil
import sys
import zipfile

PLANS = [
    "generation_internal_split.json",
    "generation_literal.json",
    "generation_external19600_19665.json",
    "generation_permutation.json",
]
PREFIX = "P196.FoldedDFAMonitor.Native22Refutation."
NS = "Agent104.DFASafety.Native22Refutation.RupComposition."
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BASE_PINS = {
    "source_sha256": "e062a5ec1d361e89e5e60400c1520f804860fde52dcc52fe55a9689e43e3fdfe",
    "object_sha256": "1db3fa8f3bf09c7d9b7152d512d8fcb0715e9739083d75ccf93b78e148a6665a",
}
LITERAL_PINS = {
    "source_sha256": "986b7bf1065d4b8abbedefe41975615f6e7b2bdd107b31ec6f1b3cb236c407b2",
    "object_sha256": "ee3c8e0dae0257fffe3bd34c5a39205052af58cf06aa2ced8529d7439df1a9e4",
}
SIGNED_PINS = {
    "source_sha256": "c965d28d4760e8e81a94a60f101231be7b506b4f99e8a99e4c2f050eb0f1c377",
    "object_sha256": "eab462dfd2377f91427934585727cd5377e7ae59be45efbeac108bd4353582d3",
}
SIGNED_ENDPOINTS = [NS + x for x in (
    "eval_signedClause", "eval_signedCNF", "unsat_signedCNF", "eval_clause_perm",
    "unsat_of_clausewise_perm", "unsat_of_mapped_clause_perms",
)]
SIGNED_EVIDENCE_PINS = {
    "compile.json": "2318bc0d74c1b9b04e61d78d62983a0f087c37d638f02a88a46c3150c7993c47",
    "compile.log": "d6baa7572a51f703f9ac0db9e4d022d39242596d76c349bb8950b6cb260f708d",
    "official.json": "23e73370536c79dd041c93d9d7ff55e955511392fca448661be54856afaab370",
    "replay.log": "44044dfb0392fd8db4a5cf60fd0b9392d9ede69294696cb20ead63c6e9121def",
    "audit.log": "24253c8064c7345537f7d3c3d091223873225b2b66b7a68973368eec3fc1f8e7",
    "AxiomAudit.lean": "0fecbe8ef748bc2b17a5cb886ce2f73aea1d15ef1530cdf03c1fba9752ea7f95",
}
CHECKER_PIN = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
COMPILER_PIN = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
MAX_DONOR_BYTES = 16 * 1024**2
IMPORT = re.compile(r"^import ([^\n]+)", re.M)
FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide|run_cmd|run_elab|run_meta|addDecl|implemented_by|unsafe)\b|^\s*axiom\s|#eval", re.M)


class Invalid(Exception):
    pass


def require(condition, message):
    if not condition:
        raise Invalid(message)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def read_json(path):
    return json.loads(Path(path).read_text())


def write_json(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_suffix(path.suffix + ".tmp")
    temp.write_text(json.dumps(value, indent=2) + "\n")
    temp.replace(path)


def imported_names(path):
    return [word for row in IMPORT.findall(Path(path).read_text()) for word in row.split()]


def parse_axioms(output, expected=None):
    result = {}
    for name, words in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output, re.S):
        result[name] = [word.strip() for word in words.split(",") if word.strip()]
    for name in re.findall(r"'([^']+)' does not depend on any axioms", output):
        result[name] = []
    if expected is not None:
        require(set(result) == set(expected), "Printed endpoint set differs from plan")
    require(bool(result), "No axiom inventory was observed")
    require(all(set(xs) <= ALLOWED for xs in result.values()), "Disallowed axiom")
    return result


class Inspector:
    def __init__(self, root):
        self.root = root
        self.pub = root / "publication"
        self.pub.mkdir(parents=True, exist_ok=True)
        self.inventory = {}
        self.donor_copies = []

    def retain(self, path, role):
        path = Path(path)
        relative = str(path.relative_to(self.root))
        row = {"path": relative, "sha256": sha(path), "bytes": path.stat().st_size}
        old = self.inventory.get(relative)
        if old:
            require(old["sha256"] == row["sha256"], "File changed during aggregation: " + relative)
            row["roles"] = sorted(set(old["roles"] + [role]))
        else:
            row["roles"] = [role]
        self.inventory[relative] = row
        return row

    def donor(self, name, filename, original, expected=None):
        target = self.pub / "provenance" / name / filename
        require("CoreData" not in str(target), "CoreData copying is forbidden")
        original = Path(original)
        if target.exists():
            if expected:
                require(sha(target) == expected, "Preserved donor pin mismatch: " + str(target))
        else:
            require(original.is_file(), "Missing donor evidence: " + str(original))
            require(original.stat().st_size <= MAX_DONOR_BYTES, "Oversized donor file")
            if expected:
                require(sha(original) == expected, "Original donor pin mismatch")
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(original, target)
            self.donor_copies.append(str(target.relative_to(self.root)))
        self.retain(target, "immutable_donor_evidence")
        return target

    def module_pair(self, module, pins=None):
        relative = Path(module.replace(".", "/"))
        source = self.root / "lean" / relative.with_suffix(".lean")
        obj = source.with_suffix(".olean")
        donor_names = {"RupComposition", "LiteralRup", "SignedRenaming", "SavedRupBatch19592_19607", "SavedRupRepresentatives19636_19709"}
        name = module.rsplit(".", 1)[-1]
        if not source.exists() and module == PREFIX + name and name in donor_names:
            source = self.pub / "provenance" / name / "source.lean"
            obj = source.with_name("object.olean")
        require(source.is_file(), "Missing source: " + module)
        require(obj.is_file(), "Missing object: " + module)
        pair = {"source_sha256": sha(source), "object_sha256": sha(obj)}
        if pins:
            require(pair == pins, "Current source/object pins differ: " + module)
        self.retain(source, "lean_source")
        self.retain(obj, "lean_object")
        return source, obj, pair

    def closure(self, source):
        result = {}
        def visit(path):
            for module in imported_names(path):
                if not module.startswith("P196.") or module in result:
                    continue
                require("CoreData" not in module, "Unexpected large CoreData import")
                imported, _, pair = self.module_pair(module)
                result[module] = pair
                visit(imported)
        visit(source)
        return result

    def failed_history(self):
        directory = self.root / "logs/SavedRupInternalTransport19854_19880"
        receipt = directory / "compile.json"
        log = directory / "compile.log"
        result = {"module": PREFIX + "SavedRupInternalTransport19854_19880",
                  "included_in_final_target_plan": False, "accepted_theorem_claim": False}
        try:
            r = read_json(receipt)
            require(r["status"] == "FAILED" and r["returncode"] == -9, "Grouped failure history changed")
            require(r.get("object_sha256") is None, "Unexpected grouped object")
            require(sha(log) == r["log_sha256"], "Grouped failure log hash mismatch")
            archive = self.root / "history/grouped_aliases/preserved_sources.zip"
            matched = []
            with zipfile.ZipFile(archive) as z:
                for name in z.namelist():
                    if name.endswith((".lean", ".lean.txt")) and hashlib.sha256(z.read(name)).hexdigest() == r["source_sha256"]:
                        matched.append(name)
            require(bool(matched), "Failed exact source not retained in history archive")
            for path in [receipt, log] + [p for p in archive.parent.iterdir() if p.is_file()]:
                self.retain(path, "preserved_failed_grouped_attempt")
            return {**result, "status": "PRESERVED_SIGNAL_9_WITHOUT_VERDICT", "returncode": -9,
                    "source_sha256": r["source_sha256"], "object_sha256": None,
                    "log_sha256": sha(log), "archive_sha256": sha(archive),
                    "matching_archived_sources": matched,
                    "disposition": "Exact sources preserved; independently gated split modules replace this failed execution."}
        except (Invalid, OSError, ValueError, KeyError, zipfile.BadZipFile) as error:
            return {**result, "status": "HISTORY_INCOMPLETE", "reason": str(error)}

    def stage(self, module, stage, receipt_path, log_path, pins, endpoints,
              closure, strict=True, require_module=True, historical=False):
        receipt_path, log_path = Path(receipt_path), Path(log_path)
        r = read_json(receipt_path)
        require(r.get("status") in ("PASSED", "COMPILER_SUCCESS"), stage + " is not passed")
        require(r.get("returncode") == 0, stage + " did not exit zero")
        if require_module:
            require(r.get("module") == module, "Receipt names another module")
        require(r.get("source_sha256", r.get("lean_sha256")) == pins["source_sha256"], "Source receipt mismatch")
        require(r.get("object_sha256", r.get("olean_sha256")) == pins["object_sha256"], "Object receipt mismatch")
        if "log_sha256" in r:
            require(r["log_sha256"] == sha(log_path), "Log hash mismatch")
        command = r.get("command", [])
        if stage == "compile":
            require(command and Path(command[0]).name == "lean", "Not a Lean compiler command")
            require(command[-1].endswith("/" + module.replace(".", "/") + ".lean"), "Wrong compiler source")
            require("-o" in command, "No explicit compiled object")
            output = command[command.index("-o") + 1]
            require(output.endswith("/" + module.replace(".", "/") + ".olean") or
                    (historical and Path(output).name == "module.olean"), "Wrong compiler output")
        if strict and stage in ("compile", "audit"):
            require("-DwarningAsError=true" in command and "-j1" in command, "Non-strict command")
        version = r.get("lean_version", r.get("runtime", {}).get("lean_version"))
        if strict and version is not None:
            require("4.19.0" in version and "6caaee842e94" in version, "Unexpected Lean version")
        if stage == "replay":
            require(command and Path(command[0]).name == "lean4checker", "Not the official replay command")
            require("--verbose" in command and command[-1] == module, "Wrong replay target")
            require("replaying " + module in log_path.read_text(), "Replay target absent from log")
            checker = r.get("checker_sha256", r.get("runtime", {}).get("checker_binary_sha256"))
            require(checker == CHECKER_PIN, "Unexpected checker binary")
        timeout = r.get("timeout_seconds")
        memory = r.get("address_space_limit_bytes", r.get("virtual_memory_limit_bytes"))
        if not (historical and timeout is None):
            require(isinstance(timeout, (int, float)) and 0 < timeout <= 1200, "Invalid timeout")
        if not (historical and memory is None):
            require(isinstance(memory, int) and 0 < memory <= 8 * 1024**3, "Invalid memory limit")
        recorded = r.get("custom_import_pins")
        if recorded is not None:
            require(recorded == closure, "Recorded custom import closure differs")
            closure_mode = "recorded_exact_closure"
        else:
            legacy = r.get("dependency", r.get("dependency_pins"))
            if closure:
                require(closure == {PREFIX + "RupComposition": BASE_PINS}, "Missing nontrivial import closure evidence")
                if historical and legacy is None:
                    closure_mode = "historical_record; exact_closure_checked_by_later_replay"
                else:
                    require(legacy == {"lean": BASE_PINS["source_sha256"], "olean": BASE_PINS["object_sha256"]},
                            "Missing exact legacy dependency pins")
                    closure_mode = "legacy_exact_base_pins"
            else:
                closure_mode = "no_custom_imports"
        inventory = None
        if stage in ("compile", "audit"):
            inventory = parse_axioms(log_path.read_text(), endpoints)
        self.retain(receipt_path, "verification_receipt")
        self.retain(log_path, "verification_log")
        return {"stage": stage, "status": "PASSED", "receipt": str(receipt_path.relative_to(self.root)),
                "log": str(log_path.relative_to(self.root)), "receipt_sha256": sha(receipt_path),
                "log_sha256": sha(log_path), "source_sha256": pins["source_sha256"],
                "object_sha256": pins["object_sha256"], "closure_binding": closure_mode,
                "historical_compile": historical, "timeout_seconds_recorded": timeout,
                "memory_limit_bytes_recorded": memory,
                "seconds": r.get("seconds", r.get("wall_seconds")), "axioms": inventory}

    def target(self, item):
        module = item["module"]
        base = {"module": module, "saved_actions": item.get("saved_actions", []),
                "kind": item["kind"], "endpoints": item["endpoints"]}
        source = self.root / item["path"]
        directory = self.root / "logs" / module.rsplit(".", 1)[-1]
        try:
            require(source.is_file(), "Missing planned source")
            require(sha(source) == item["source_sha256"], "Source differs from plan")
            require(imported_names(source) == item["imports"], "Source imports differ from plan")
            require(not FORBIDDEN.search(source.read_text()), "Forbidden source construct")
            self.retain(source, "planned_source")
            observed = {}
            for stage in ("compile", "replay", "audit"):
                receipt = directory / (stage + ".json")
                if not receipt.exists():
                    observed[stage] = {"status": "PENDING", "reason": "receipt_missing"}
                else:
                    d = read_json(receipt)
                    observed[stage] = {"status": d.get("status"), "returncode": d.get("returncode")}
            if any(x.get("status") in ("FAILED", "EVIDENCE_FAILED", "TIMEOUT", "INTERRUPTED") for x in observed.values()):
                return {**base, "status": "FAILED", "stage_observations": observed}
            if any(x.get("status") != "PASSED" or x.get("returncode", 0) != 0 for x in observed.values()):
                return {**base, "status": "PENDING", "stage_observations": observed}
            source, obj, pins = self.module_pair(module)
            closure = self.closure(source)
            stages = [self.stage(module, stage, directory / (stage + ".json"),
                      directory / (stage + ".log"), pins, item["endpoints"], closure)
                      for stage in ("compile", "replay", "audit")]
            require(len({s["object_sha256"] for s in stages}) == 1, "Different stage objects")
            audit_source = self.root / "audits" / (source.stem + ".lean")
            expected = "import " + module + "\n" + "\n".join("#print axioms " + e for e in item["endpoints"]) + "\n"
            require(audit_source.read_text() == expected, "Imported audit source mismatch")
            self.retain(audit_source, "imported_audit_source")
            return {**base, "status": "ACCEPTED", **pins, "custom_import_closure": closure,
                    "stages": stages, "axioms": stages[-1]["axioms"]}
        except (Invalid, OSError, ValueError, KeyError) as error:
            return {**base, "status": "INVALID_EVIDENCE", "reason": str(error)}

    def combined_packaging(self, original_modules):
        plan_path = self.root / "data/generation_remaining_combined.json"
        binding_path = self.root / "data/remaining_combined_body_equality.json"
        plan, binding = read_json(plan_path), read_json(binding_path)
        require(len(plan["modules"]) == 1, "Expected one combined execution module")
        combined = plan["modules"][0]
        require(combined["module"] == PREFIX + "SavedRupRemaining19848_19909", "Wrong combined module")
        require(combined["source_sha256"] == "5538ee9d7670c4f2fc85ec1f3c0f33b6162f26a1191e7fc6d089644cb7883edb",
                "Combined source differs from the explicit frozen packaging")
        require(combined["source_bytes"] == 155255, "Combined byte count differs from the reviewed freeze")
        source = self.root / combined["path"]
        raw = source.read_bytes()
        require(sha(source) == combined["source_sha256"] == binding["source_sha256"], "Combined source pin mismatch")
        require(binding["combined_module"] == combined["module"], "Body report names another module")
        require(imported_names(source) == combined["imports"], "Combined imports differ from plan")
        require(len(raw) == combined["source_bytes"] == binding["source_bytes"], "Combined byte count differs")
        require(binding["namespace_body_count"] == 23 and binding["action_count"] == 22 and binding["endpoint_count"] == 83,
                "Combined packaging counts differ")
        require(binding["accepted_targets_included"] == [], "Accepted targets were unexpectedly inlined")
        selected_plans = set(PLANS[1:])
        selected = {}
        for entry in plan["input_plans"]:
            name = Path(entry["path"]).name
            require(name in selected_plans, "Unexpected packaging input plan")
            local = self.root / "data" / name
            require(sha(local) == entry["sha256"], "Packaging input plan changed")
            for item in read_json(local)["modules"]:
                require(item["module"] not in selected, "Repeated packaged source")
                selected[item["module"]] = item
        require({Path(e["path"]).name for e in plan["input_plans"]} == selected_plans,
                "Packaging must replace exactly the three pending source plans")
        require(plan["input_plans"] == binding["input_plans"], "Plan/body-report input bindings differ")
        bodies = binding["body_bindings"]
        require(len(bodies) == 23 and {b["module"] for b in bodies} == set(selected),
                "Exact23 original namespace bodies are not covered")
        previous_end, body_endpoints, body_actions, import_union, records = None, [], [], set(), []
        for row in bodies:
            original = selected[row["module"]]
            original_source = self.root / original["path"]
            original_raw = original_source.read_bytes()
            require(sha(original_source) == original["source_sha256"] == row["source_sha256"],
                    "Original source changed before packaging")
            require(imported_names(original_source) == original["imports"], "Original imports differ")
            match = re.search(rb"^namespace ", original_raw, re.M)
            require(match is not None, "Original namespace body is missing")
            original_body = original_raw[match.start():]
            start, end = row["combined_start_byte"], row["combined_end_byte_exclusive"]
            require(isinstance(start, int) and isinstance(end, int) and 0 <= start < end <= len(raw),
                    "Invalid combined byte interval")
            if previous_end is None:
                header = re.sub(rb"/\-[\s\S]*?\-/", b"", raw[:start])
                header_lines = [line.strip().decode() for line in header.splitlines() if line.strip()]
                require(header_lines == ["import " + module for module in combined["imports"]],
                        "Unexpected non-import code before combined namespaces")
            else:
                require(start >= previous_end and raw[previous_end:start].strip() == b"",
                        "Overlapping or nonempty inter-body material")
            require(raw[start:end] == original_body, "Namespace body is not byte-identical")
            require(len(original_body) == row["body_bytes"], "Body byte count differs")
            require(hashlib.sha256(original_body).hexdigest() == row["body_sha256"], "Body hash differs")
            require(row["saved_actions"] == original["saved_actions"] and row["endpoints"] == original["endpoints"],
                    "Packaged statement/action correspondence differs")
            body_actions.extend(row["saved_actions"])
            body_endpoints.extend(row["endpoints"])
            import_union.update(original["imports"])
            previous_end = end
            self.retain(original_source, "original_uncompiled_source_presentation")
            records.append({"module": original["module"], "source_path": original["path"],
                "source_sha256": original["source_sha256"], "body_sha256": row["body_sha256"],
                "combined_start_byte": start, "combined_end_byte_exclusive": end,
                "saved_actions": row["saved_actions"], "endpoints": row["endpoints"],
                "execution_module": combined["module"], "separate_original_object_not_claimed": True})
        require(raw[previous_end:].strip() == b"", "Unexpected code after combined namespace bodies")
        require(body_endpoints == combined["endpoints"] and len(body_endpoints) == 83,
                "Combined endpoint order differs")
        require(sorted(body_actions) == combined["saved_actions"] and len(body_actions) == 22,
                "Combined saved-action coverage differs")
        require(set(combined["imports"]) == import_union - set(selected),
                "Combined imports do not match union minus inlined modules")
        untouched = [m for m in original_modules if m["module"] not in selected]
        require(len(untouched) == 42, "Packaging changed the accepted42 module boundary")
        execution = untouched + [combined]
        require(len(execution) == 43, "Wrong actual execution-module count")
        require(sorted(sid for m in execution for sid in m["saved_actions"]) == list(range(19848, 19912)),
                "Packaged execution does not cover exact64 actions once")
        require(set(e for m in execution for e in m["endpoints"]) == set(e for m in original_modules for e in m["endpoints"]),
                "Packaging changed the original endpoint inventory")
        for path, role in [(source, "combined_execution_source"), (plan_path, "combined_execution_plan"),
                           (binding_path, "namespace_body_identity_report")]:
            self.retain(path, role)
        return execution, {
            "mode": "combined",
            "status": "EXACT_NAMESPACE_BODY_BINDING_CHECKED",
            "original_source_modules": 65,
            "actual_execution_modules": 43,
            "combined_module": combined["module"],
            "combined_source_sha256": combined["source_sha256"],
            "inlined_original_sources": records,
            "body_binding_report_sha256": sha(binding_path),
            "execution_plan_sha256": sha(plan_path),
            "verification_plans": ["data/generation_internal_split.json", "data/generation_remaining_combined.json"],
            "limitation": "Source identity alone is not compilation or replay. Acceptance requires this combined module's own actual three-stage receipts.",
        }

    def signed_renaming_dependency(self):
        """Read the pinned original bundled receipt without manufacturing new stages."""
        name, module = "SignedRenaming", PREFIX + "SignedRenaming"
        old = Path("/workspace/scratch/41adaf5a294f/post_v13_defect_delta")
        original_source = old / "local_lean" / Path(module.replace(".", "/")).with_suffix(".lean")
        compilation = old / "signed_renaming_verification/attempt_0003"
        official = old / "transport_kernel_verification/SignedRenaming/attempt_0001"
        originals = {
            "compile.json": compilation / "receipt.json",
            "compile.log": compilation / "compiler.log",
            "official.json": official / "receipt.json",
            "replay.log": official / "official_kernel_replay.log",
            "audit.log": official / "imported_axiom_audit.log",
            "AxiomAudit.lean": official / "AxiomAudit.lean",
        }
        try:
            self.donor(name, "source.lean", original_source, SIGNED_PINS["source_sha256"])
            self.donor(name, "object.olean", original_source.with_suffix(".olean"), SIGNED_PINS["object_sha256"])
            snapshot = self.donor(name, "original_source.lean.snapshot", compilation / "source.lean.snapshot",
                                  SIGNED_PINS["source_sha256"])
            archived_object = self.donor(name, "original_module.olean", compilation / "module.olean",
                                         SIGNED_PINS["object_sha256"])
            evidence = {filename: self.donor(name, filename, original, SIGNED_EVIDENCE_PINS[filename])
                        for filename, original in originals.items()}
            source, obj, actual = self.module_pair(module, SIGNED_PINS)
            require(imported_names(source) == [PREFIX + "RupComposition", "Init.Data.List.Perm"],
                    "SignedRenaming import list differs")
            closure = self.closure(source)
            require(closure == {PREFIX + "RupComposition": BASE_PINS}, "SignedRenaming closure differs")
            c = read_json(evidence["compile.json"])
            require(c["compiler_log_sha256"] == sha(evidence["compile.log"]), "Original compiler log mismatch")
            require(c["object_bytes"] == obj.stat().st_size, "Original object byte count differs")
            require(c["official_replay"] is False and c["old_import_build"] is False,
                    "Original compilation scope differs")
            require("-j1" in c["command"] and "-DwarningAsError=true" not in c["command"],
                    "Original compile flag qualification differs")
            compiled = self.stage(module, "compile", evidence["compile.json"], evidence["compile.log"],
                                  actual, SIGNED_ENDPOINTS, closure, strict=False, historical=True)
            compiled.update({"warning_as_error_flag_present": False, "strict_source_compilation": False,
                             "qualification": "Original successful compile lacked -DwarningAsError=true; no stronger compile claim is made."})
            r = read_json(evidence["official.json"])
            require(r["schema"] == "p196-new-transport-first-official-replay-v1" and
                    r["module"] == module and r["status"] == "PASS", "Wrong original official receipt")
            require(r["source_recompile"] is False, "Official gate rebuilt the donor")
            binding = {key: {"source": value["source_sha256"], "object": value["object_sha256"]}
                       for key, value in {module: actual, **closure}.items()}
            require(r["before"] == binding == r["after"], "Official source/object closure changed")
            require(r["endpoints"] == SIGNED_ENDPOINTS, "Original endpoint inventory differs")
            require(r["checker_sha256"] == CHECKER_PIN and r["compiler_sha256"] == COMPILER_PIN,
                    "Original official tool pins differ")
            require(r["timeout_per_step"] == 1200 and r["address_space_limit_bytes"] == 8 * 1024**3,
                    "Original official resource limits differ")
            require(r["environment"]["LEAN_NUM_THREADS"] == "1" and
                    r["environment"]["LEAN_PATH"] == str(old / "local_lean"),
                    "Original official import environment differs")
            expected_audit = "import " + module + "\n" + "\n".join(
                "#print axioms " + e for e in SIGNED_ENDPOINTS) + "\n"
            require(evidence["AxiomAudit.lean"].read_text() == expected_audit, "Imported audit source differs")
            require([s["stage"] for s in r["steps"]] == ["official_kernel_replay", "imported_axiom_audit"],
                    "Original official stage set differs")
            stages = [compiled]
            for step, stage in zip(r["steps"], ("replay", "audit")):
                command, log = step["command"], evidence[stage + ".log"]
                require(step["returncode"] == 0 and step["log_sha256"] == sha(log),
                        "Original official stage failed or log changed")
                inventory = None
                if stage == "replay":
                    require(Path(command[0]).name == "lean4checker" and "--verbose" in command and
                            command[-1] == module, "Wrong original official replay command")
                    require("replaying " + module in log.read_text(), "Original replay target missing")
                else:
                    require(Path(command[0]).name == "lean" and "-j1" in command and
                            "-DwarningAsError=true" in command and command[-1] == str(official / "AxiomAudit.lean"),
                            "Original imported audit command is not strict")
                    inventory = parse_axioms(log.read_text(), SIGNED_ENDPOINTS)
                    require(inventory == compiled["axioms"], "Original compile/audit axiom inventories differ")
                self.retain(evidence["official.json"], "verification_receipt")
                self.retain(log, "verification_log")
                stages.append({
                    "stage": stage, "status": "PASSED", "returncode": step["returncode"],
                    "receipt": str(evidence["official.json"].relative_to(self.root)),
                    "receipt_stage": step["stage"], "receipt_sha256": sha(evidence["official.json"]),
                    "log": str(log.relative_to(self.root)), "log_sha256": sha(log),
                    **actual, "command": command, "closure_binding": "original_exact_before_and_after",
                    "timeout_seconds_recorded": r["timeout_per_step"],
                    "memory_limit_bytes_recorded": r["address_space_limit_bytes"],
                    "seconds": step["seconds"], "axioms": inventory,
                    "warning_as_error_flag_present": "-DwarningAsError=true" in command,
                })
            self.retain(evidence["AxiomAudit.lean"], "imported_audit_source")
            for filename in ("intake.json", "independent_review_excerpt.json"):
                supporting = self.pub / "provenance" / name / filename
                if supporting.is_file():
                    self.retain(supporting, "supporting_donor_review_record")
            return {
                "module": module, "status": "REUSED_EXACT_ACCEPTANCE", **actual,
                "provenance": "Original source compilation, same-object official replay, and strict imported six-endpoint audit; zero rebuild.",
                "qualification": "Original source compilation lacked -DwarningAsError=true. Later imported audit used it; historical source compilation is not relabeled strict.",
                "stages": stages, "custom_import_closure": closure,
                "audited_endpoints": SIGNED_ENDPOINTS, "axioms": stages[-1]["axioms"],
                "original_compile_warning_as_error": False, "imported_audit_warning_as_error": True,
                "source_recompiled_in_official_gate": False,
                "preserved_compile_snapshot": str(snapshot.relative_to(self.root)),
                "preserved_compile_object": str(archived_object.relative_to(self.root)),
                "original_source_contains_diagnostic_eval": "#eval" in source.read_text(),
                "source_diagnostic_note": "The exact historical source retains its diagnostic #eval; importing the accepted object does not re-elaborate it.",
                "new_source_rule_waiver": False, "canonical_activation_claim": False,
                "new_compilations_by_this_aggregator": 0, "new_replays_by_this_aggregator": 0,
            }
        except (Invalid, OSError, ValueError, KeyError, TypeError) as error:
            return {"module": module, "status": "DEPENDENCY_EVIDENCE_INCOMPLETE", "reason": str(error)}

    def dependencies(self):
        result = []
        old = Path("/workspace/scratch/41adaf5a294f/post_v13_defect_delta")
        r14 = Path("/workspace/scratch/d4d60eb31d5b/action30101")
        r22 = Path("/workspace/scratch/4afafa01ec65/rup19592_19719")
        specifications = [
            ("RupComposition", BASE_PINS, {
                "compile": (old / "rup_composition_verification/attempt_0004/receipt.json",
                            old / "rup_composition_verification/attempt_0004/compiler.log"),
                "replay": (r14 / "logs/dependency.json", r14 / "logs/dependency.log"),
            }, "Original compilation plus existing official replay; no rebuild or replay here."),
            ("LiteralRup", LITERAL_PINS, {
                "compile": (old / "literal_rup_verification/attempt_0001/receipt.json",
                            old / "literal_rup_verification/attempt_0001/compiler.log"),
                "replay": (self.root / "logs/LiteralRup/replay.json", self.root / "logs/LiteralRup/replay.log"),
                "audit": (self.root / "logs/LiteralRup/audit.json", self.root / "logs/LiteralRup/audit.log"),
            }, "Original compilation reused; researcher31 supplied only the missing same-object replay and imported audit."),
            ("SavedRupBatch19592_19607", {
                "source_sha256": "d420df81e82eea05b7c3cfae5f36e267a788f16a436c896326ba759d3b031950",
                "object_sha256": "06be73607541dfdc35b4477ab0c89042923ffd92c57c9a54c113a597393b789b",
            }, {s: (r22 / "logs/SavedRupBatch19592_19607" / (s + ".json"),
                    r22 / "logs/SavedRupBatch19592_19607" / (s + ".log"))
                for s in ("compile", "replay", "audit")}, "Researcher22's exact original three-stage acceptance; reused unchanged."),
            ("SavedRupRepresentatives19636_19709", {
                "source_sha256": "f8ea9f54b23b511484b7bfd769e34bc3c019c6cc0796331ed05660f45c3f73a5",
                "object_sha256": "2573fc1ac4dc1cc859baf1c3045bee25e56d0e5b9c1625e50e2c8e5b4167579e",
            }, {s: (r22 / "logs/SavedRupRepresentatives19636_19709" / (s + ".json"),
                    r22 / "logs/SavedRupRepresentatives19636_19709" / (s + ".log"))
                for s in ("compile", "replay", "audit")}, "Researcher22's exact original three-stage acceptance; reused unchanged."),
        ]
        for name, pins, records, provenance in specifications:
            module = PREFIX + name
            try:
                peer_root = r22 / "lean" if name.startswith("SavedRup") else old / "local_lean"
                relative = Path(module.replace(".", "/"))
                local = self.root / "lean" / relative.with_suffix(".lean")
                donor_source = local if local.exists() else peer_root / relative.with_suffix(".lean")
                donor_object = donor_source.with_suffix(".olean")
                self.donor(name, "source.lean", donor_source, pins["source_sha256"])
                self.donor(name, "object.olean", donor_object, pins["object_sha256"])
                source, obj, actual = self.module_pair(module, pins)
                closure = self.closure(source)
                stages = []
                for stage, (receipt, log) in records.items():
                    copied_receipt = self.donor(name, stage + ".json", receipt)
                    copied_log = self.donor(name, stage + ".log", log)
                    stages.append(self.stage(module, stage, copied_receipt, copied_log, pins, None,
                        closure, strict=not (stage == "compile" and name in ("RupComposition", "LiteralRup")),
                        require_module=False, historical=(stage == "compile")))
                require(len({s["object_sha256"] for s in stages}) == 1, "Donor object changed between stages")
                required = {
                    "RupComposition": {NS + x for x in ("eval_negUnits", "clause_of_unsat_negUnits", "hints_satisfied", "entails_of_local_unsat", "unsat_of_entails_empty")},
                    "LiteralRup": {NS + x for x in ("literal_clause_sat", "literal_formula_sat", "literal_rup_unsat", "first_literal_rup_check", "first_literal_unsat")},
                    "SavedRupBatch19592_19607": {NS + "SavedStep19600Direct." + x for x in ("saved_local_unsat", "saved_clause_entailment")},
                    "SavedRupRepresentatives19636_19709": {NS + "SavedStep19665Direct." + x for x in ("saved_local_unsat", "saved_clause_entailment")},
                }[name]
                for s in stages:
                    if s["stage"] in ("compile", "audit"):
                        require(required <= set(s["axioms"]), "Needed donor endpoints absent from inventory")
                result.append({"module": module, "status": "REUSED_EXACT_ACCEPTANCE", **actual,
                    "provenance": provenance, "stages": stages, "custom_import_closure": closure,
                    "new_compilations_by_this_aggregator": 0, "new_replays_by_this_aggregator": 0})
            except (Invalid, OSError, ValueError, KeyError) as error:
                result.append({"module": module, "status": "DEPENDENCY_EVIDENCE_INCOMPLETE", "reason": str(error)})
        result.append(self.signed_renaming_dependency())
        return result


def aggregate(root, packaging="individual"):
    inspector = Inspector(root)
    plan_rows, modules, errors = [], [], []
    input_pins = {
        "rebased_core.cnf": "39e12842170f5c347992a5159eb34a86fb179af99d4116d331a51ac3b61b8529",
        "rebased_core.lrat": "9223b267a2d1dcdabe02bb3c701346f66579d0ee0d92fad1ea7586a5100c44c1",
    }
    try:
        for name in PLANS:
            path = root / "data" / name
            data = read_json(path)
            require(data["input_sha256"] == input_pins, "Plan input pins differ: " + name)
            inspector.retain(path, "final_verification_plan")
            plan_rows.append({"path": str(path.relative_to(root)), "sha256": sha(path),
                "module_count": len(data["modules"]),
                "saved_actions": [sid for m in data["modules"] for sid in m.get("saved_actions", [])]})
            modules.extend(data["modules"])
        names = [m["module"] for m in modules]
        require(len(names) == len(set(names)), "Duplicate module across final plans")
        ids = [sid for m in modules for sid in m.get("saved_actions", [])]
        require(sorted(ids) == list(range(19848, 19912)), "Final plans do not cover exact64 IDs once")
        endpoints = [name for m in modules for name in m["endpoints"]]
        require(len(endpoints) == len(set(endpoints)), "Duplicate audited endpoint")
        require(len(modules) == 65 and len(endpoints) == 201, "Final65-module/201-endpoint inventory changed")
        for m in modules:
            require(m["endpoints"], "Module has no audited endpoint")
            for sid in m.get("saved_actions", []):
                prefix = NS + "SavedStep" + str(sid) + "Direct."
                require(prefix + "saved_local_unsat" in m["endpoints"], "Missing local-unsat endpoint")
                require(prefix + "saved_clause_entailment" in m["endpoints"], "Missing clause consequence endpoint")
        saved = root / "data/saved_batch.json"
        packet = read_json(saved)
        require(packet["input_sha256"] == input_pins, "Extracted input pins differ")
        require([s["saved_id"] for s in packet["samples"]] == list(range(19848, 19912)),
                "Extracted input action coverage differs")
        hints = [h for s in packet["samples"] for h in s["saved_hints"]]
        require(len(hints) == 2929 and len(set(hints)) == 514, "Original hint inventory differs")
        require(all(1 <= h <= 19462 for h in hints), "Unexpected learned hint dependency")
        inspector.retain(saved, "exact_selected_input")
    except (Invalid, OSError, ValueError, KeyError) as error:
        errors.append(str(error))
    execution_modules = modules
    packaging_record = {
        "mode": "individual", "original_source_modules": len(modules),
        "actual_execution_modules": len(modules),
        "verification_plans": ["data/" + name for name in PLANS],
    }
    if packaging == "combined":
        try:
            require(not errors, "Original source plans must be valid before combined packaging")
            execution_modules, packaging_record = inspector.combined_packaging(modules)
        except (Invalid, OSError, ValueError, KeyError, TypeError) as error:
            errors.append("Combined packaging: " + str(error))
            execution_modules = []
            packaging_record = {"mode": "combined", "status": "INVALID_PACKAGING",
                "original_source_modules": len(modules), "actual_execution_modules": 0,
                "verification_plans": ["data/generation_internal_split.json", "data/generation_remaining_combined.json"]}
    dependencies = inspector.dependencies()
    target_results = [inspector.target(m) for m in execution_modules]
    if packaging == "combined" and "combined_module" in packaging_record:
        combined_result = next(m for m in target_results if m["module"] == packaging_record["combined_module"])
        packaging_record["combined_gate_status"] = combined_result["status"]
        packaging_record["inlined_original_objects_separately_claimed"] = 0
    history = inspector.failed_history()
    for path in sorted(root.glob("*.py")):
        inspector.retain(path, "reproduction_script")
    for folder in ("reviews", "data"):
        for path in sorted((root / folder).glob("*")):
            if path.is_file() and path.suffix in (".json", ".py"):
                inspector.retain(path, "input_or_review_record")
    for name in ("SOURCE_README.md",):
        path = root / name
        if path.exists():
            inspector.retain(path, "scope_documentation")
    inspector.retain(inspector.pub / "aggregate_acceptance.py", "acceptance_aggregation_script")
    accepted = [m for m in target_results if m["status"] == "ACCEPTED"]
    accepted_ids = sorted(sid for m in accepted for sid in m["saved_actions"])
    target_statuses = dict(Counter(m["status"] for m in target_results))
    dep_complete = all(d["status"] == "REUSED_EXACT_ACCEPTANCE" for d in dependencies)
    valid_history = history["status"] == "PRESERVED_SIGNAL_9_WITHOUT_VERDICT"
    complete = not errors and len(accepted) == len(execution_modules) and len(accepted_ids) == 64 and dep_complete and valid_history
    invalid = bool(errors) or target_statuses.get("INVALID_EVIDENCE", 0) > 0 or not valid_history
    status = "ACCEPTED_EXACT_LOCAL_BATCH" if complete else ("INVALID_EVIDENCE" if invalid else "INCOMPLETE")
    inventory = {
        "schema": "p196-r31-reproduction-inventory-v1",
        "files": sorted(inspector.inventory.values(), key=lambda x: x["path"]),
        "file_count": len(inspector.inventory),
        "total_bytes": sum(x["bytes"] for x in inspector.inventory.values()),
        "required_runtime": {
            "lean": "Lean4.19.0, commit6caaee842e94, no Mathlib",
            "official_checker_sha256": CHECKER_PIN,
            "allowed_axioms": sorted(ALLOWED),
            "new_target_limits": {"maximum_memory_bytes": 8 * 1024**3, "maximum_seconds_per_stage": 1200},
        },
        "recheck_receipts_command": "python3 publication/aggregate_acceptance.py --root . --packaging " + packaging,
        "verification_plans": packaging_record["verification_plans"],
        "original_inputs": {
            "commit": "ee10fb7f271492b4dd714b695bf6c35349e1a3e5",
            "repository": "taco-jpg/p196-algorithm",
            "prefix": "reproduction/actual196_saved_direct22_41ada/extraction/results/",
            "sha256": input_pins,
            "selected_clauses": "data/saved_batch.json",
            "limitation": "Lean source and receipt rechecking uses the preserved files; regenerating the original chronological extraction additionally uses these pinned original CNF/LRAT inputs.",
        },
        "path_note": "Recorded process commands retain original absolute working paths. The inventory paths are relative to this preserved research root. No process is executed by this aggregation script.",
    }
    inventory_path = inspector.pub / "reproduction_inventory.json"
    write_json(inventory_path, inventory)
    report = {
        "schema": "p196-r31-exact-local-batch-acceptance-v1",
        "observed_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "status": status,
        "complete": complete,
        "scope": "Exactly64 saved local hint-formula implications for actions19848..19911, plus one clause-permutation helper. No full compactCore refutation, state lower bound, or P196 decision.",
        "canonical_main_activation": False,
        "aggregation_execution_counts": {"lean_compilations": 0, "official_replays": 0, "solvers": 0},
        "planned_modules": len(execution_modules),
        "planned_source_modules": len(modules),
        "planned_endpoints": sum(len(m["endpoints"]) for m in modules),
        "accepted_modules": len(accepted),
        "accepted_saved_actions": accepted_ids,
        "accepted_saved_action_count": len(accepted_ids),
        "accepted_endpoints": sum(len(m["endpoints"]) for m in accepted),
        "target_status_counts": target_statuses,
        "plan_errors": errors,
        "plans": plan_rows,
        "packaging": packaging_record,
        "dependencies": dependencies,
        "reused_dependency_count": sum(d["status"] == "REUSED_EXACT_ACCEPTANCE" for d in dependencies),
        "planned_reused_dependency_count": len(dependencies),
        "targets": target_results,
        "failed_grouped_attempt": history,
        "new_donor_copies": inspector.donor_copies,
        "reproduction_inventory": {"path": str(inventory_path.relative_to(root)), "sha256": sha(inventory_path)},
    }
    encoded = (json.dumps(report, indent=2) + "\n").encode()
    observation_name = hashlib.sha256(encoded).hexdigest() + ".json"
    observation = inspector.pub / "observations" / observation_name
    if not observation.exists():
        write_json(observation, report)
    write_json(inspector.pub / "acceptance.json", report)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).absolute().parent.parent)
    parser.add_argument("--allow-incomplete", action="store_true")
    parser.add_argument("--packaging", choices=("individual", "combined"), default="individual")
    args = parser.parse_args()
    root = args.root.resolve()
    require((root / "data").is_dir(), "Root must be the existing research packet")
    report = aggregate(root, args.packaging)
    print(json.dumps({
        "status": report["status"],
        "complete": report["complete"],
        "accepted_modules": report["accepted_modules"],
        "planned_modules": report["planned_modules"],
        "planned_source_modules": report["planned_source_modules"],
        "packaging": report["packaging"]["mode"],
        "accepted_saved_actions": report["accepted_saved_action_count"],
        "accepted_endpoints": report["accepted_endpoints"],
        "planned_endpoints": report["planned_endpoints"],
        "target_status_counts": report["target_status_counts"],
        "dependency_statuses": {d["module"]: d["status"] for d in report["dependencies"]},
        "reused_dependency_count": report["reused_dependency_count"],
        "planned_reused_dependency_count": report["planned_reused_dependency_count"],
        "plan_errors": report["plan_errors"],
        "failed_history_status": report["failed_grouped_attempt"]["status"],
        "acceptance": str(root / "publication/acceptance.json"),
        "acceptance_sha256": sha(root / "publication/acceptance.json"),
        "inventory": report["reproduction_inventory"],
    }), flush=True)
    if report["status"] == "INVALID_EVIDENCE":
        return 1
    return 0 if report["complete"] or args.allow_incomplete else 2


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Source-pinned, per-module X07 finite certificate validation.

No edits to the official verifier, source scanner, axiom policy, or replay
ledger. A leaf passes only compilation, a new official lean4checker process,
and its exact public endpoint audit. Dependency recovery is not new acceptance.
"""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import resource
import shutil
import signal
import subprocess
import sys
import time

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "lean"
PLAN_PATH = Path(__file__).with_name("plan.json")
AX = re.compile(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", re.M)
BAD_PROOF_OUTPUT = re.compile(r"sorryAx|declaration uses ['\u2018]sorry['\u2019]")
MODULE = re.compile(r"P196(?:\.[A-Za-z_][A-Za-z_0-9']*)+")


def now():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def write_json(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    os.replace(temporary, path)


def read_json(path):
    return json.loads(Path(path).read_text())


def module_rel(module, extension=".lean"):
    if not MODULE.fullmatch(module):
        raise ValueError("Invalid repository module: " + module)
    return Path(*module.split(".")).with_suffix(extension)


def safe_child(root, relative):
    root = Path(root).resolve()
    path = root / relative
    if Path(relative).is_absolute() or not path.resolve().is_relative_to(root):
        raise ValueError("Artifact path escapes its root: " + str(relative))
    return path


def parse_axioms(text, endpoints, allowed):
    text = text.replace("\n ", " ")
    got = {}
    for match in AX.finditer(text):
        name = match.group(1)
        values = [part.strip() for part in (match.group(2) or "").split(",") if part.strip()]
        if name in got and got[name] != values:
            raise ValueError("Conflicting axiom output for " + name)
        got[name] = values
    missing = sorted(set(endpoints) - set(got))
    extra = sorted(set(got) - set(endpoints))
    bad = {name: sorted(set(values) - set(allowed))
           for name, values in got.items() if set(values) - set(allowed)}
    if missing or extra or bad or BAD_PROOF_OUTPUT.search(text):
        raise ValueError(json.dumps({"missing": missing, "unexpected": extra,
                                     "disallowed_axioms": bad,
                                     "bad_proof_output": bool(BAD_PROOF_OUTPUT.search(text))}))
    return got


def validate_plan(plan):
    leaves, commons = plan["leaves"], plan["common_modules"]
    if len(leaves) != 61 or len(commons) != 2 or len(plan["shards"]) != 8:
        raise ValueError("Expected exactly 61 leaves, 2 common modules, and 8 shards")
    names = [entry["module"] for entry in leaves + commons]
    if len(set(names)) != len(names):
        raise ValueError("Duplicate module in plan")
    endpoints = [endpoint for entry in leaves + commons for endpoint in entry["endpoints"]]
    if len(set(endpoints)) != len(endpoints) or len(endpoints) != 79:
        raise ValueError("Expected 79 distinct public endpoints")
    assigned = []
    for shard in plan["shards"]:
        entries = sorted((entry for entry in leaves if entry["shard"] == shard["id"]),
                         key=lambda entry: entry["slot"])
        if len(entries) not in (7, 8) or [entry["slot"] for entry in entries] != list(range(len(entries))):
            raise ValueError("Invalid shard slots")
        if [entry["module"] for entry in entries] != shard["leaves"]:
            raise ValueError("Shard list does not match leaf assignments")
        assigned.extend(shard["leaves"])
    if sorted(assigned) != sorted(entry["module"] for entry in leaves):
        raise ValueError("Incomplete or repeated shard assignment")
    for entry in leaves + commons:
        if entry["path"] != (Path("lean") / module_rel(entry["module"])).as_posix():
            raise ValueError("Source path does not match module")
        if not re.fullmatch(r"[0-9a-f]{64}", entry["source_sha256"]):
            raise ValueError("Invalid source digest")
        if not entry["endpoints"]:
            raise ValueError("Missing exact public endpoints")


def clean_env():
    env = dict(os.environ)
    for key in ("LEAN_PATH", "LEAN_SYSROOT"):
        env.pop(key, None)
    env["LEAN_NUM_THREADS"] = "1"
    return env


def run_bounded(command, cwd, destination, limits, env=None):
    """One process group, per-process limits, durable started/completed records."""
    destination = Path(destination)
    destination.mkdir(parents=True, exist_ok=True)
    stdout, stderr = destination / "stdout.log", destination / "stderr.log"
    metrics = destination / "resources.log"
    result = {"status": "incomplete", "started_at_utc": now(),
              "command": list(map(str, command)), "cwd": str(cwd),
              "limits": dict(limits), "fresh_process": True}
    write_json(destination / "process.json", result)

    def impose_limits():
        memory, cpu = int(limits["address_space_bytes"]), int(limits["cpu_seconds"])
        resource.setrlimit(resource.RLIMIT_AS, (memory, memory))
        resource.setrlimit(resource.RLIMIT_CPU, (cpu, cpu))
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))

    launched = ["/usr/bin/time", "-v", "-o", str(metrics), "--"] + list(map(str, command))
    started, timed_out = time.monotonic(), False
    with stdout.open("wb") as out, stderr.open("wb") as err:
        process = subprocess.Popen(launched, cwd=cwd, env=env or clean_env(),
                                   stdout=out, stderr=err, start_new_session=True,
                                   preexec_fn=impose_limits)
        result["pid"] = process.pid
        write_json(destination / "process.json", result)
        try:
            code = process.wait(timeout=int(limits["wall_seconds"]))
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(process.pid, signal.SIGKILL)
            code = process.wait()
    result.update({"status": "passed" if code == 0 and not timed_out else "failed",
                   "returncode": code, "wall_timeout": timed_out,
                   "elapsed_seconds": round(time.monotonic() - started, 3),
                   "completed_at_utc": now(),
                   "stdout_sha256": sha(stdout), "stderr_sha256": sha(stderr),
                   "resources_sha256": sha(metrics) if metrics.is_file() else None})
    text = stdout.read_text(errors="replace") + stderr.read_text(errors="replace")
    result["bad_proof_output"] = bool(BAD_PROOF_OUTPUT.search(text))
    if result["bad_proof_output"]:
        result["status"] = "failed"
    write_json(destination / "process.json", result)
    print(json.dumps({"phase": str(destination), "status": result["status"],
                      "returncode": code, "elapsed_seconds": result["elapsed_seconds"]}), flush=True)
    return result, text


def validate_export_record(record, artifact, current_source, imports, report, toolchain):
    """Validate recovery bytes and provenance without manufacturing acceptance."""
    module = record["module"]
    expected = (Path("lean") / module_rel(module)).as_posix()
    file_map = {entry["path"]: entry for entry in record["files"]}
    if len(file_map) != len(record["files"]):
        raise ValueError("Repeated artifact path")
    required = [expected, str(Path(expected).with_suffix(".olean"))]
    permitted = set(required + [str(Path(expected).with_suffix(".trace"))])
    if not set(required).issubset(file_map) or set(file_map) - permitted:
        raise ValueError("Invalid source/object export set")
    for relative, metadata in file_map.items():
        path = safe_child(artifact, relative)
        if not path.is_file() or path.stat().st_size != metadata["bytes"] or sha(path) != metadata["sha256"]:
            raise ValueError("Artifact file digest/size mismatch: " + relative)
    source_hash = sha(current_source)
    if (file_map[expected]["sha256"] != source_hash
            or record.get("source_sha256") != source_hash
            or report["source_modules_sha256"].get(module) != source_hash):
        raise ValueError("Recovered source differs from checkout or official source report")
    if sorted(record["imports"]) != sorted(imports):
        raise ValueError("Dependency closure differs from exported source")
    object_path = safe_child(artifact, required[1])
    if record.get("olean_sha256") != sha(object_path):
        raise ValueError("Object identity mismatch")
    digest = hashlib.sha256(toolchain.encode())
    digest.update(object_path.read_bytes())
    trace = safe_child(artifact, str(Path(expected).with_suffix(".trace")))
    if trace.is_file():
        if str(Path(expected).with_suffix(".trace")) not in file_map:
            raise ValueError("Unmanifested trace")
        digest.update(trace.read_bytes())
    key = digest.hexdigest()
    if record.get("computed_kernel_key") != key:
        raise ValueError("Exported acceptance key does not match exact bytes")
    accepted = report["phases"]["kernel_replay"].get("accepted_module_keys", {})
    if record.get("current_gate_kernel_acceptance"):
        if accepted.get(module) != key or record.get("reported_kernel_key") != key:
            raise ValueError("Claimed historical acceptance does not match official report")
    return {"module": module, "source_sha256": source_hash,
            "olean_sha256": sha(object_path),
            "trace_sha256": sha(trace) if trace.is_file() else None,
            "computed_kernel_key": key,
            "historical_current_gate_acceptance": bool(record.get("current_gate_kernel_acceptance")),
            "historical_fresh_replay_status": record.get("fresh_replay_status"),
            "reuse_status": "dependency_object_recovery_only",
            "fresh_acceptance_in_this_job": False}

class Gate:
    def __init__(self, args):
        self.args = args
        self.plan = read_json(PLAN_PATH)
        validate_plan(self.plan)
        self.directory = Path(args.out).resolve() / ("shard-" + str(args.shard))
        self.directory.mkdir(parents=True, exist_ok=True)
        self.context_path = self.directory / "prepare" / "receipt.json"
        self.all_entries = {entry["module"]: entry
                            for entry in self.plan["common_modules"] + self.plan["leaves"]}
        self.leaves = sorted((entry for entry in self.plan["leaves"] if entry["shard"] == args.shard),
                             key=lambda entry: entry["slot"])
        self.limits = {key: self.plan["limits"][key] for key in
                       ("address_space_bytes", "cpu_seconds", "wall_seconds")}
        if sha(ROOT / "tools/lean_source.py") != self.plan["protected_sha256"]["tools/lean_source.py"]:
            raise ValueError("Official source scanner changed")
        spec = importlib.util.spec_from_file_location("p196_unchanged_source_scanner",
                                                     ROOT / "tools/lean_source.py")
        self.scanner = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.scanner)
        self.prepare_record = read_json(self.context_path) if self.context_path.is_file() else None

    def run(self, command, destination, cwd=LEAN):
        return run_bounded(command, cwd, destination, self.limits)

    def require(self, command, destination, cwd=LEAN):
        record, text = self.run(command, destination, cwd)
        if record["status"] != "passed":
            raise ValueError("Command failed; see " + str(destination))
        return record, text.strip()

    def protected_inputs(self):
        actual = {}
        for path, expected in self.plan["protected_sha256"].items():
            digest = sha(ROOT / path)
            if digest != expected:
                raise ValueError("Trusted input changed: " + path)
            actual[path] = digest
        for path, expected in self.plan["protected_git_blobs"].items():
            result = subprocess.run(["git", "hash-object", "--", path], cwd=ROOT,
                                    capture_output=True, text=True, check=True)
            if result.stdout.strip() != expected:
                raise ValueError("Trusted Git blob changed: " + path)
            actual[path] = {"git_blob": expected}
        for path in self.plan["absent_trusted_paths"]:
            if (ROOT / path).exists():
                raise ValueError("Unexpected trusted configuration: " + path)
        for entry in self.all_entries.values():
            if sha(ROOT / entry["path"]) != entry["source_sha256"]:
                raise ValueError("Frozen proof source changed: " + entry["module"])
        policy = set(read_json(LEAN / "registry.json")["allowed_axioms"])
        if policy != set(self.plan["allowed_axioms"]):
            raise ValueError("Allowed-axiom policy changed")
        return actual

    def dependencies(self, module):
        source = LEAN / module_rel(module)
        return [name for name in self.scanner.imports(source.read_text()) if name.startswith("P196.")]

    def closure(self, modules):
        visited, active, ordered = set(), set(), []
        def visit(module):
            if module in visited:
                return
            if module in active:
                raise ValueError("Cyclic import graph: " + module)
            if not (LEAN / module_rel(module)).is_file():
                raise ValueError("Missing source dependency: " + module)
            active.add(module)
            for dependency in self.dependencies(module):
                visit(dependency)
            active.remove(module)
            visited.add(module)
            ordered.append(module)
        for module in modules:
            visit(module)
        return ordered

    def snapshot(self, module):
        records = []
        for dependency in self.closure([module]):
            source = LEAN / module_rel(dependency)
            row = {"module": dependency, "source_sha256": sha(source),
                   "imports": self.dependencies(dependency)}
            if dependency != module:
                obj = LEAN / ".lake/build/lib/lean" / module_rel(dependency, ".olean")
                if not obj.is_file():
                    raise ValueError("Missing exact dependency object: " + dependency)
                row["olean_sha256"] = sha(obj)
                trace = obj.with_suffix(".trace")
                row["trace_sha256"] = sha(trace) if trace.is_file() else None
                if dependency in self.all_entries:
                    candidates = [self.directory / ("common-" + str(i)) / "receipt.json"
                                  for i, entry in enumerate(self.plan["common_modules"])
                                  if entry["module"] == dependency]
                    if not candidates or not candidates[0].is_file():
                        raise ValueError("No fresh common-module receipt: " + dependency)
                    receipt = read_json(candidates[0])
                    if (receipt.get("status") != "passed"
                            or receipt.get("source_sha256") != row["source_sha256"]
                            or receipt.get("olean_sha256") != row["olean_sha256"]):
                        raise ValueError("Common dependency has no matching fresh acceptance: " + dependency)
            records.append(row)
        return records

    def restore(self, artifact, destination):
        artifact = Path(artifact).resolve()
        manifest_path, report_path = artifact / "manifest.json", artifact / "verification.json"
        manifest, report = read_json(manifest_path), read_json(report_path)
        expected = self.plan["dependency_artifact"]
        for key in ("run_id", "run_attempt", "source_commit"):
            if str(manifest.get(key)) != str(expected[key]):
                raise ValueError("Wrong dependency artifact: " + key)
        if (manifest.get("gate_status") != "passed"
                or not manifest.get("report_matches_checkout")
                or not manifest.get("report_matches_toolchain")
                or manifest.get("toolchain") != self.plan["toolchain"]
                or manifest.get("toolchain_file_sha256") != sha(LEAN / "lean-toolchain")
                or manifest.get("report_sha256") != sha(report_path)
                or report.get("source_commit") != expected["source_commit"]
                or report.get("toolchain") != self.plan["toolchain"]
                or report.get("status") != "passed"):
            raise ValueError("Artifact toolchain/report provenance failed")
        if manifest.get("verification_script_sha256") != sha(ROOT / "tools/verify.py"):
            raise ValueError("Artifact came from a different official verifier")
        if manifest.get("source_parser_sha256") != sha(ROOT / "tools/lean_source.py"):
            raise ValueError("Artifact came from a different source scanner")
        if any(report.get("phases", {}).get(phase, {}).get("status") != "passed"
               for phase in ("rules", "build", "kernel_replay", "axioms")):
            raise ValueError("Artifact gate has incomplete phases")
        destination.mkdir(parents=True, exist_ok=True)
        shutil.copy2(manifest_path, destination / "upstream_manifest.json")
        shutil.copy2(report_path, destination / "upstream_verification.json")
        by_module = {entry["module"]: entry for entry in manifest["modules"]}
        if len(by_module) != len(manifest["modules"]):
            raise ValueError("Duplicate module in artifact")
        wanted = self.closure([entry["module"] for entry in self.leaves + self.plan["common_modules"]])
        recovered, failed = {}, {}
        for module in wanted:
            if module in self.all_entries:
                continue
            try:
                dependencies = self.dependencies(module)
                blocked = [name for name in dependencies if name in failed]
                if blocked:
                    raise ValueError("Unrestored dependency closure: " + ", ".join(blocked))
                if module not in by_module:
                    raise ValueError("Dependency absent from accepted84 artifact")
                record = validate_export_record(by_module[module], artifact,
                                                LEAN / module_rel(module), dependencies,
                                                report, self.plan["toolchain"])
                for extension in (".olean", ".trace"):
                    incoming = artifact / "lean" / module_rel(module, extension)
                    target = LEAN / ".lake/build/lib/lean" / module_rel(module, extension)
                    target.parent.mkdir(parents=True, exist_ok=True)
                    if incoming.is_file():
                        shutil.copy2(incoming, target)
                    elif target.exists():
                        target.unlink()
                recovered[module] = record
            except (ValueError, KeyError, OSError) as error:
                failed[module] = str(error)
                for extension in (".olean", ".trace"):
                    stale = LEAN / ".lake/build/lib/lean" / module_rel(module, extension)
                    if stale.exists():
                        stale.unlink()
        result = {"status": "complete" if not failed else "partial",
                  "artifact_manifest_sha256": sha(manifest_path),
                  "artifact_report_sha256": sha(report_path),
                  "recovered": recovered, "failed": failed,
                  "ledger_written": False,
                  "new_kernel_acceptances_claimed": False}
        write_json(destination / "recovery.json", result)
        return result

    def bootstrap_checker(self, destination):
        expected = self.plan["official_checker"]
        checker = LEAN / ".lake/lean4checker"
        if not checker.exists():
            self.require(["git", "-c", "advice.detachedHead=false", "clone", "-q",
                          "--depth", "1", "--branch", expected["tag"],
                          expected["repository"], str(checker)], destination / "clone", ROOT)
        _, revision = self.require(["git", "rev-parse", "HEAD"], destination / "revision", checker)
        if revision != expected["commit"]:
            raise ValueError("Official checker revision differs from the pinned tag")
        _, dirty = self.require(["git", "status", "--porcelain", "--untracked-files=no"],
                                destination / "source_status", checker)
        if dirty:
            raise ValueError("Official checker sources are modified")
        self.require(["lake", "build", "Lean4Checker"], destination / "build_library", checker)
        self.require(["lake", "build", "lean4checker"], destination / "build_executable", checker)
        executable = checker / ".lake/build/bin/lean4checker"
        if not executable.is_file():
            raise ValueError("Official checker binary was not produced")
        self.require(["lake", "env", str(executable), "Init.Prelude"],
                     destination / "standard_smoke")
        return {"repository": expected["repository"], "tag": expected["tag"],
                "commit": revision, "executable": str(executable),
                "executable_sha256": sha(executable),
                "invocation": ["lake", "env", str(executable)],
                "fresh_process_per_selected_module": True,
                "ledger_used_or_written": False}

    def prepare(self):
        output = self.directory / "prepare"
        output.mkdir(parents=True, exist_ok=True)
        record = {"schema": 1, "status": "incomplete", "started_at_utc": now(),
                  "shard": self.args.shard, "plan_sha256": sha(PLAN_PATH),
                  "driver_sha256": sha(Path(__file__)),
                  "run_id": os.environ.get("GITHUB_RUN_ID"),
                  "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
                  "ledger_policy": "Never read or write a kernel replay ledger"}
        write_json(self.context_path, record)
        try:
            record["protected_inputs"] = self.protected_inputs()
            _, commit = self.require(["git", "rev-parse", "HEAD"], output / "commit", ROOT)
            record["source_commit"] = commit
            _, compiler = self.require(["lake", "env", "lean", "--version"], output / "compiler")
            if not re.search(r"\bversion 4\.19\.0(?:\b|,)", compiler):
                raise ValueError("Wrong compiler version: " + compiler)
            record["compiler_version"] = compiler
            _, prefix = self.require(["lake", "env", "lean", "--print-prefix"], output / "prefix")
            record["compiler_executable_sha256"] = sha(Path(prefix) / "bin/lean")
            rules_report = output / "rules.json"
            self.require(["python3", "-B", "tools/verify.py", "--rules-only",
                          "--report-json", str(rules_report)], output / "rules_process", ROOT)
            rules = read_json(rules_report)
            if (rules.get("status") != "passed" or rules.get("mode") != "rules-only"
                    or rules.get("phases", {}).get("rules", {}).get("status") != "passed"):
                raise ValueError("Official source rules did not pass")
            record["rules_report_sha256"] = sha(rules_report)
            record["dependency_recovery"] = self.restore(self.args.artifact, output / "recovery")
            record["checker"] = self.bootstrap_checker(output / "checker")
            record["status"] = "ready"
        except Exception as error:
            record["status"] = "failed"
            record["error"] = repr(error)
        record["completed_at_utc"] = now()
        write_json(self.context_path, record)
        print(json.dumps({"prepare_status": record["status"], "shard": self.args.shard}), flush=True)
        return 0 if record["status"] == "ready" else 1

    def verify(self, entry, directory):
        directory.mkdir(parents=True, exist_ok=True)
        receipt = {"schema": 1, "status": "incomplete", "started_at_utc": now(),
                   "module": entry["module"], "source_sha256": entry["source_sha256"],
                   "exact_endpoints": entry["endpoints"], "source_origin": {
                       key: entry[key] for key in ("origin_commit", "origin_path", "git_blob")},
                   "shard": self.args.shard, "plan_sha256": sha(PLAN_PATH),
                   "phases": {}, "fresh_replay_required": True,
                   "aggregate_budget_acceptance_claimed": False}
        receipt_path = directory / "receipt.json"
        write_json(receipt_path, receipt)
        target = LEAN / ".lake/build/lib/lean" / module_rel(entry["module"], ".olean")
        try:
            if not self.prepare_record or self.prepare_record.get("status") != "ready":
                receipt["status"] = "blocked"
                raise ValueError("Preparation has no successful toolchain/rules/checker receipt")
            receipt["source_commit"] = self.prepare_record["source_commit"]
            receipt["preparation_receipt_sha256"] = sha(self.context_path)
            receipt["protected_inputs"] = self.protected_inputs()
            receipt["checker"] = self.prepare_record["checker"]
            checker = Path(receipt["checker"]["executable"])
            if sha(checker) != receipt["checker"]["executable_sha256"]:
                raise ValueError("Checker executable changed after preparation")
            source = ROOT / entry["path"]
            packaged_source = directory / "source" / entry["path"]
            packaged_source.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(source, packaged_source)
            stripped = self.scanner.strip(source.read_text())
            forbidden = [match.group(0) for match in self.scanner.banned_matches(stripped)]
            forbidden += [match.group(0) for match in self.scanner.meta_matches(stripped)]
            if forbidden:
                raise ValueError("Official source scanner rejected selected module")
            try:
                before = self.snapshot(entry["module"])
            except (ValueError, OSError) as error:
                receipt["status"] = "blocked"
                raise ValueError("Dependency closure unavailable: " + str(error)) from error
            write_json(directory / "dependency_snapshot_before.json", before)
            receipt["dependency_snapshot_sha256"] = sha(directory / "dependency_snapshot_before.json")
            target.parent.mkdir(parents=True, exist_ok=True)
            for extension in (".olean", ".trace", ".ilean"):
                stale = target.with_suffix(extension)
                if stale.exists():
                    stale.unlink()
            compile_command = ["lake", "env", "lean", "-j1", "-D", "Elab.async=false",
                               "-o", str(target), str(module_rel(entry["module"]))]
            compile_record, _ = self.run(compile_command, directory / "compile")
            receipt["phases"]["compile"] = compile_record
            write_json(receipt_path, receipt)
            if compile_record["status"] != "passed" or not target.is_file():
                raise ValueError("Compilation failed or exact output is absent")
            receipt["olean_sha256"] = sha(target)
            object_destination = directory / "object" / module_rel(entry["module"], ".olean")
            object_destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(target, object_destination)
            if self.snapshot(entry["module"]) != before:
                raise ValueError("Source or dependency changed during compilation")
            replay_command = receipt["checker"]["invocation"] + [entry["module"]]
            replay_record, _ = self.run(replay_command, directory / "replay")
            receipt["phases"]["fresh_official_kernel_replay"] = replay_record
            write_json(receipt_path, receipt)
            if replay_record["status"] != "passed":
                raise ValueError("Fresh official kernel replay failed")
            audit_source = directory / "Audit.lean"
            audit_source.write_text("import " + entry["module"] + "\n"
                                    + "".join("#print axioms " + endpoint + "\n"
                                              for endpoint in entry["endpoints"]))
            audit_record, audit_text = self.run(
                ["lake", "env", "lean", "-j1", "-D", "Elab.async=false", str(audit_source)],
                directory / "audit")
            receipt["phases"]["axiom_audit"] = audit_record
            write_json(receipt_path, receipt)
            if audit_record["status"] != "passed":
                raise ValueError("Endpoint audit process failed")
            receipt["observed_axioms"] = parse_axioms(audit_text, entry["endpoints"],
                                                      self.plan["allowed_axioms"])
            after = self.snapshot(entry["module"])
            write_json(directory / "dependency_snapshot_after.json", after)
            if after != before or sha(target) != receipt["olean_sha256"]:
                raise ValueError("Immutable proof inputs/output changed during verification")
            if self.protected_inputs() != receipt["protected_inputs"]:
                raise ValueError("Trusted verification inputs changed")
            if sha(checker) != receipt["checker"]["executable_sha256"]:
                raise ValueError("Official checker changed during verification")
            receipt["status"] = "passed"
            receipt["acceptance_scope"] = "Only this exact module and exact listed endpoints"
        except Exception as error:
            if receipt["status"] != "blocked":
                receipt["status"] = "failed"
            receipt["error"] = repr(error)
        for phase in ("compile", "fresh_official_kernel_replay", "axiom_audit"):
            receipt["phases"].setdefault(phase, {"status": "not-run"})
        if target.is_file() and receipt["phases"]["compile"].get("status") == "passed":
            object_destination = directory / "object" / module_rel(entry["module"], ".olean")
            object_destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(target, object_destination)
            receipt["available_olean_sha256"] = sha(target)
        receipt["completed_at_utc"] = now()
        receipt["ledger_written"] = False
        write_json(receipt_path, receipt)
        print(json.dumps({"module": entry["module"], "status": receipt["status"],
                          "receipt": str(receipt_path)}), flush=True)
        return 0 if receipt["status"] == "passed" else 1

    def finish(self):
        paths = [self.directory / ("common-" + str(index)) / "receipt.json"
                 for index in range(len(self.plan["common_modules"]))]
        paths += [self.directory / ("slot-" + str(entry["slot"])) / "receipt.json"
                  for entry in self.leaves]
        results = []
        for path in paths:
            if not path.is_file():
                results.append({"receipt": str(path), "status": "incomplete"})
                continue
            record = read_json(path)
            results.append({"receipt": str(path), "receipt_sha256": sha(path),
                            "module": record.get("module"), "status": record.get("status")})
        passed = all(row["status"] == "passed" for row in results)
        summary = {"schema": 1, "status": "passed" if passed else "failed",
                   "shard": self.args.shard, "assigned_leaf_count": len(self.leaves),
                   "assigned_leaf_modules": [entry["module"] for entry in self.leaves],
                   "results": results, "completed_at_utc": now(),
                   "plan_sha256": sha(PLAN_PATH),
                   "aggregate_61_leaf_acceptance": "not_performed",
                   "aggregate_mathematical_budget_claim": False}
        write_json(self.directory / "summary.json", summary)
        print(json.dumps(summary, indent=2), flush=True)
        return 0 if passed else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("prepare", "common", "leaf", "finish"))
    parser.add_argument("--shard", type=int, required=True, choices=range(8))
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--artifact", type=Path)
    parser.add_argument("--slot", type=int)
    args = parser.parse_args()
    gate = Gate(args)
    if args.action == "prepare":
        if args.artifact is None:
            parser.error("--artifact is required for prepare")
        return gate.prepare()
    if args.action == "common":
        if args.slot not in range(2):
            parser.error("common --slot must be 0 or 1")
        return gate.verify(gate.plan["common_modules"][args.slot],
                           gate.directory / ("common-" + str(args.slot)))
    if args.action == "leaf":
        if args.slot not in range(8):
            parser.error("leaf --slot must be 0 through 7")
        entries = [entry for entry in gate.leaves if entry["slot"] == args.slot]
        if not entries:
            write_json(gate.directory / ("slot-" + str(args.slot)) / "receipt.json",
                       {"status": "not-assigned", "shard": args.shard, "slot": args.slot})
            return 0
        return gate.verify(entries[0], gate.directory / ("slot-" + str(args.slot)))
    return gate.finish()


if __name__ == "__main__":
    raise SystemExit(main())

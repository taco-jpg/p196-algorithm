"""Receipt-aware strict Lean, official replay, and imported audit continuation.

No mathematical claim follows from this orchestration alone. The frozen inputs
and every successful stage are bound to exact source/object bytes. Failed and
interrupted attempts remain separate. --plan-only launches no proof process.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import resource
import signal
import subprocess
import sys
import time

PREFIX = "P196.UniformSixRelaxationProbe."
NS = "UniformSixRelaxationProbe.StationaryGraphCertificate."
ALLOW = {"propext", "Classical.choice", "Quot.sound"}
TOOLCHAIN = {
    "release_archive_sha256": "6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe",
    "lean_executable_sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
    "checker_commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f",
}
AGGREGATE = ["blocks_checked", "savedRow_exact", "savedValid_bound", "savedValid_iff", "savedSucc_exact"]
COVERAGE = ["encoded_savedValid", "encoded_savedSucc", "edge_rawEdge", "encoded_rawEdge_iff",
            "original_step_rawEdge", "rawEdge_original_lift", "rawEdge_iff_original",
            "rawEdge_target_bound", "rawEdge_target_valid", "rawEdge_decoded", "rawEdge_iff_decoded"]


class GateError(Exception):
    pass


class StageFailure(GateError):
    pass


class BudgetExhausted(GateError):
    pass


def require(condition, message):
    if not condition:
        raise GateError(message)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def digest(value):
    return hashlib.sha256(canonical(value)).hexdigest()


def sha(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def read_json(path):
    return json.loads(Path(path).read_text())


def atomic_json(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".pending")
    with temporary.open("w") as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temporary, path)


def safe_path(root, relative):
    p = PurePosixPath(relative)
    require(not p.is_absolute() and p.parts and all(x not in (".", "..") for x in p.parts), "Noncanonical path")
    result = root.joinpath(*p.parts)
    require(result.resolve().is_relative_to(root.resolve()), "Input path escapes root")
    return result


def expected_leaves():
    result = []
    for block in range(114):
        start = block * 722
        variant = "Chunk" if start in (11552, 23826) else "Linear"
        short = "StationaryGraphData%s%06d" % (variant, start)
        result.append((PREFIX + short, NS + "%sBlock%06d.checked" % (variant, start)))
    return result


def audit_output(text, expected):
    pattern = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", re.S)
    matches = list(pattern.finditer(text))
    require([m.group(1) for m in matches] == expected, "Imported audit endpoint identity/order mismatch")
    require(len(set(expected)) == len(expected), "Duplicate expected audit endpoint")
    cursor = 0
    result = {}
    for match in matches:
        require(not text[cursor:match.start()].strip(), "Unexpected text in imported audit")
        axioms = [] if match.group(2) is None else [x.strip() for x in match.group(2).split(",") if x.strip()]
        require(set(axioms) <= ALLOW and len(axioms) == len(set(axioms)), "Disallowed or duplicate axiom")
        result[match.group(1)] = axioms
        cursor = match.end()
    require(not text[cursor:].strip(), "Unexpected trailing imported audit text")
    return result


class Gate:
    def __init__(self, manifest_path):
        self.root = Path(os.environ.get("P196_GRAPH_SOURCE_ROOT", Path(__file__).resolve().parents[1])).resolve()
        self.evidence = Path(os.environ.get("P196_GRAPH_EVIDENCE_ROOT", self.root / "evidence/hosted_graph_gate")).resolve()
        self.bin = Path(os.environ["P196_LEAN_BIN"]).resolve()
        self.checker = Path(os.environ["P196_LEAN4CHECKER"]).resolve()
        self.wall = int(os.environ.get("P196_GRAPH_WALL_SECONDS", "1200"))
        self.memory = int(os.environ.get("P196_GRAPH_MEMORY_BYTES", str(8 * 1024**3)))
        self.total = int(os.environ.get("P196_GRAPH_TOTAL_SECONDS", "18000"))
        require(0 < self.wall <= 1200 and 0 < self.memory <= 8 * 1024**3, "Per-file limits exceed repository limits")
        require(0 < self.total <= 18000, "Overall budget must be in 1..18000 seconds")
        self.started = time.monotonic()
        self.manifest_path = Path(manifest_path).resolve()
        self.manifest_sha = sha(self.manifest_path)
        self.manifest = read_json(self.manifest_path)
        self.records = {}
        self.audit_records = {}
        self.invocations = 0
        self.active_child = None
        self.stop_signal = None
        self.env = dict(os.environ, LEAN_PATH=str(self.root), PATH=str(self.bin) + os.pathsep + os.environ.get("PATH", ""))

    def path(self, relative):
        return safe_path(self.root, relative)

    def request_stop(self, signum, _frame):
        self.stop_signal = signum
        child = self.active_child
        if child is not None and child.poll() is None:
            try:
                os.killpg(child.pid, signal.SIGTERM)
            except ProcessLookupError:
                pass

    def cleanup_active(self):
        child = self.active_child
        if child is None:
            return
        try:
            os.killpg(child.pid, signal.SIGTERM)
        except ProcessLookupError:
            pass
        if child.poll() is None:
            try:
                child.wait(timeout=5)
            except subprocess.TimeoutExpired:
                pass
        # Also terminate surviving descendants after the group leader exits.
        try:
            os.killpg(child.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        child.wait()
        self.active_child = None

    def transitive(self, name, active=None):
        active = set() if active is None else active
        require(name not in active, "Cyclic project imports")
        active = active | {name}
        result = set()
        for dep in self.modules[name]["imports"]:
            if dep.startswith("P196."):
                require(dep in self.modules, "Unbound project dependency: " + dep)
                result.add(dep)
                result.update(self.transitive(dep, active))
        return sorted(result)

    def preflight(self):
        m = self.manifest
        require(m["schema"] == "p196-hosted-graph-gate-inputs-v1", "Unknown input schema")
        require(m["toolchain"] == TOOLCHAIN, "Toolchain identity mismatch")
        require(sha(self.bin / "lean") == TOOLCHAIN["lean_executable_sha256"], "Lean executable hash mismatch")
        require(self.checker.is_file() and os.access(self.checker, os.X_OK), "Official checker executable missing")
        self.runtime = {"lean": str(self.bin / "lean"), "lean_sha256": sha(self.bin / "lean"),
                        "checker": str(self.checker), "checker_sha256": sha(self.checker),
                        "toolchain": TOOLCHAIN, "memory_cap_bytes": self.memory,
                        "per_file_wall_seconds": self.wall, "total_wall_seconds": self.total}
        for item in m["frozen_evidence"]:
            require(sha(self.path(item["path"])) == item["sha256"], "Frozen evidence changed: " + item["path"])
        require(sha(self.path(m["snapshot"]["path"])) == m["snapshot"]["sha256"], "Snapshot hash mismatch")
        snapshot = read_json(self.path(m["snapshot"]["path"]))
        self.seed = {PREFIX + row["module"]: row for row in snapshot["selected"]}
        require(len(self.seed) == 114, "Snapshot needs exactly 114 distinct slots")
        self.targets = m["targets"]
        self.dependencies = m["accepted_dependencies"]
        self.modules = {x["module"]: x for x in self.dependencies + self.targets}
        require(len(self.modules) == len(self.dependencies) + len(self.targets), "Duplicate module input")
        leaves = expected_leaves()
        require([(x["module"], x["endpoints"][0]) for x in self.targets[:114]] == leaves,
                "Selected 114 leaf identities differ from fixed code partition")
        require(len(self.targets) == 116 and all(len(x["endpoints"]) == 1 for x in self.targets[:114]), "Incorrect targets")
        require(self.targets[114]["module"] == PREFIX + "StationaryGraphCertificate" and
                self.targets[114]["endpoints"] == [NS + x for x in AGGREGATE], "Aggregate endpoint mismatch")
        require(self.targets[115]["module"] == PREFIX + "StationaryGraphCoverage" and
                self.targets[115]["endpoints"] == [NS + x for x in COVERAGE], "Coverage endpoint mismatch")
        require(set(self.seed) == {x[0] for x in leaves}, "Snapshot contains different leaf modules")
        for item in self.modules.values():
            require(item["source_path"] == item["module"].replace(".", "/") + ".lean", "Source/module path mismatch")
            require(item["object_path"] == item["module"].replace(".", "/") + ".olean", "Object/module path mismatch")
            require(sha(self.path(item["source_path"])) == item["source_sha256"], "Frozen source changed: " + item["module"])
            imports = re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$", self.path(item["source_path"]).read_text(), re.M)
            require(imports == item["imports"], "Source imports differ from frozen manifest: " + item["module"])
        for item in self.dependencies:
            require(sha(self.path(item["object_path"])) == item["object_sha256"], "Accepted dependency object changed")
        require([x for x in self.targets[114]["imports"] if x in self.seed] == [x[0] for x in leaves],
                "Aggregate/audited leaf import correspondence mismatch")
        closure_path = self.root / "HOSTED_CLOSURE_BINDINGS.json"
        closure = read_json(closure_path)
        require(closure["schema"] == "p196-hosted-import-closure-v1" and closure["toolchain"] == TOOLCHAIN,
                "Hosted closure identity mismatch")
        require(digest({k: v for k, v in closure.items() if k != "manifest_digest_sha256"}) == closure["manifest_digest_sha256"],
                "Hosted closure digest mismatch")
        self.closure_sha = sha(closure_path)
        self.closure_digest = closure["manifest_digest_sha256"]
        for name, item in self.modules.items():
            bound = closure["modules"][name]
            require(bound["source_sha256"] == item["source_sha256"] and bound["imports"] == item["imports"],
                    "Closure source/import mismatch: " + name)
            deps = self.transitive(name)
            require(bound["transitive_p196_dependencies"] == deps, "Transitive closure mismatch: " + name)
            bindings = [{"module": dep, "source_sha256": self.modules[dep]["source_sha256"],
                         "object_sha256": closure["modules"][dep]["object_sha256"]} for dep in deps]
            require(bindings == bound["dependency_bindings"], "Closure dependency bindings mismatch")
            require(digest({"toolchain": TOOLCHAIN, "dependencies": bindings}) == bound["dependency_digest_sha256"],
                    "Closure dependency digest mismatch")
            initial = bound["object_sha256"]
            expected = item.get("object_sha256") or self.seed.get(name, {}).get("object_sha256")
            require(initial == expected, "Initial object binding differs from reviewed seed: " + name)
        for name, row in self.seed.items():
            require(row["source_sha256"] == self.modules[name]["source_sha256"], "Seed source mismatch")
            for stage, key in (("strict", "compile_receipt"), ("replay", "replay_receipt")):
                receipt = row.get(key)
                if receipt and receipt.get("returncode") == 0:
                    self.validate_old_receipt(name, stage, receipt)
        return self.plan()

    def validate_old_receipt(self, name, stage, receipt):
        target = self.modules[name]
        require(receipt.get("returncode") == 0 and not receipt.get("timed_out", False), "Failed frozen stage cannot be reused")
        require(receipt["source_sha256"] == target["source_sha256"], "Prior stage/source binding mismatch")
        require(sha(self.path(target["object_path"])) == receipt["object_sha256"], "Prior PASS object missing or changed")
        command = receipt["command"]
        if stage == "strict":
            require(Path(command[0]).name == "lean" and "-DwarningAsError=true" in command and "-o" in command,
                    "Prior strict stage command invalid")
            require(command[-1].endswith("/" + target["source_path"]) and
                    command[command.index("-o") + 1].endswith("/" + target["object_path"]), "Prior strict identity mismatch")
        else:
            require(Path(command[0]).name == "lean4checker" and command[-1] == name, "Prior replay identity mismatch")

    def binding(self, names, include_objects=True):
        required = set(names)
        for name in names:
            required.update(self.transitive(name))
        rows = []
        for name in sorted(required):
            item = self.modules[name]
            require(sha(self.path(item["source_path"])) == item["source_sha256"], "Source changed during gate: " + name)
            row = {"module": name, "source_sha256": item["source_sha256"]}
            if include_objects or name not in names:
                row["object_sha256"] = sha(self.path(item["object_path"]))
                if item.get("object_sha256"):
                    require(row["object_sha256"] == item["object_sha256"], "Accepted dependency bytes changed")
                established = self.records.get(name, {}).get("object_sha256")
                if established:
                    require(row["object_sha256"] == established, "A completed stage's object changed: " + name)
            rows.append(row)
        return {"toolchain": TOOLCHAIN, "modules": rows}

    def plan(self):
        strict = sum(bool(r.get("compile_receipt") and r["compile_receipt"].get("returncode") == 0) for r in self.seed.values())
        replay = sum(bool(r.get("replay_receipt") and r["replay_receipt"].get("returncode") == 0) for r in self.seed.values())
        return {"status": "BYTE_PREFLIGHT_ONLY", "manifest_sha256": self.manifest_sha,
                "initial_closure_sha256": self.closure_sha, "selected_leaf_modules": 114,
                "frozen_strict_pass": strict, "frozen_replay_pass": replay,
                "missing_leaf_strict": 114 - strict, "missing_leaf_replay": 114 - replay,
                "leaf_imported_audit_pending": True, "aggregate_stages_pending": 3, "coverage_stages_pending": 3,
                "compiler_or_checker_invocations": 0, "leaf_endpoints": [x[1] for x in expected_leaves()],
                "aggregate_endpoints": [NS + x for x in AGGREGATE], "coverage_endpoints": [NS + x for x in COVERAGE]}

    def prior(self, name, stage, binding):
        directory = self.evidence / "attempts" / name.removeprefix(PREFIX) / stage
        if directory.exists():
            for path in sorted(directory.glob("*/receipt.json"), reverse=True):
                receipt = read_json(path)
                if receipt.get("status") != "PASS":
                    continue
                require(receipt["manifest_sha256"] == self.manifest_sha and receipt["binding_sha256"] == digest(binding),
                        "Prior PASS has different frozen inputs; use a separate evidence root")
                require(receipt["modules"] == [name] and receipt["stage"] == stage and
                        receipt["returncode"] == 0 and not receipt["timed_out"], "Malformed prior PASS receipt")
                require(sha(self.path(self.modules[name]["object_path"])) == receipt["object_sha256"], "Prior PASS object changed")
                require(sha(path.parent / "stdout.log") == receipt["log_sha256"], "Prior stage log changed")
                return {**receipt, "reused": True, "origin": "hosted_attempt",
                        "receipt_path": str(path), "receipt_sha256": sha(path)}
        key = "compile_receipt" if stage == "strict" else "replay_receipt"
        old = self.seed.get(name, {}).get(key)
        if old and old.get("returncode") == 0:
            self.validate_old_receipt(name, stage, old)
            return {"status": "PASS", "reused": True, "origin": "frozen_snapshot", "stage": stage,
                    "modules": [name], "source_sha256": old["source_sha256"], "object_sha256": old["object_sha256"],
                    "returncode": 0, "timed_out": False, "binding_sha256": digest(binding),
                    "snapshot": self.manifest["snapshot"], "snapshot_record": name,
                    "snapshot_stage": key, "historical_receipt": old}
        return None

    def attempt_directory(self, label, stage):
        base = self.evidence / "attempts" / label / stage
        base.mkdir(parents=True, exist_ok=True)
        index = 1
        while (base / ("%04d" % index)).exists():
            index += 1
        result = base / ("%04d" % index)
        result.mkdir()
        return result

    def execute(self, label, stage, names, endpoints=None):
        if self.stop_signal is not None:
            raise BudgetExhausted("Interrupted before native stage by signal " + str(self.stop_signal))
        remaining = self.total - (time.monotonic() - self.started)
        if remaining < 1:
            raise BudgetExhausted("Overall budget exhausted before " + label + "/" + stage)
        before = self.binding(names, include_objects=(stage != "strict"))
        if stage in ("strict", "replay"):
            reused = self.prior(names[0], stage, before)
            if reused:
                return reused
        directory = self.attempt_directory(label, stage)
        receipt_path = directory / "receipt.json"
        audit_path = directory / "ImportedAudit.lean"
        obj_tmp = directory / "output.olean"
        if stage == "strict":
            command = [str(self.bin / "lean"), "-j1", "-DwarningAsError=true", "-o", str(obj_tmp),
                       str(self.path(self.modules[names[0]]["source_path"]))]
        elif stage == "replay":
            command = [str(self.checker), "-v", names[0]]
        else:
            audit_path.write_text("\n".join(["import " + name for name in names] +
                                           ["#print axioms " + endpoint for endpoint in endpoints]) + "\n")
            command = [str(self.bin / "lean"), "-j1", "-DwarningAsError=true", str(audit_path)]
        remaining = self.total - (time.monotonic() - self.started)
        if remaining < 1:
            raise BudgetExhausted("Overall budget exhausted before native launch: " + label + "/" + stage)
        budget = min(self.wall, remaining)
        batch_limited = remaining < self.wall
        receipt = {"schema": "p196-hosted-graph-stage-v1", "status": "RUNNING", "stage": stage,
                   "modules": names, "endpoints": endpoints or [], "command": command,
                   "cwd": str(self.root), "manifest_sha256": self.manifest_sha,
                   "initial_closure_sha256": self.closure_sha, "binding": before,
                   "binding_sha256": digest(before), "runtime": self.runtime,
                   "memory_cap_bytes": self.memory, "timeout_seconds": budget,
                   "batch_budget_limited": batch_limited}
        atomic_json(receipt_path, receipt)
        self.progress("RUNNING", {"label": label, "stage": stage, "receipt_path": str(receipt_path)})
        start = time.monotonic()
        cpu_before = resource.getrusage(resource.RUSAGE_CHILDREN)
        timed_out = False
        def limits():
            resource.setrlimit(resource.RLIMIT_AS, (self.memory, self.memory))
            resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        try:
            with (directory / "stdout.log").open("wb") as output, (directory / "observations.jsonl").open("w", buffering=1) as observations:
                child = subprocess.Popen(command, cwd=self.root, env=self.env, stdout=output,
                                         stderr=subprocess.STDOUT, preexec_fn=limits, start_new_session=True)
                self.active_child = child
                self.invocations += 1
                next_sample = 0.0
                while child.poll() is None:
                    elapsed = time.monotonic() - start
                    if self.stop_signal is not None:
                        self.cleanup_active()
                        break
                    if elapsed >= next_sample:
                        try:
                            fields = Path("/proc/%d/stat" % child.pid).read_text().rsplit(")", 1)[1].split()
                            status = Path("/proc/%d/status" % child.pid).read_text().splitlines()
                            memory = {line.split(":", 1)[0]: line.split(":", 1)[1].strip() for line in status
                                      if line.startswith(("VmRSS:", "VmPeak:", "VmHWM:", "State:"))}
                            sample = {"elapsed_seconds": elapsed, "pid": child.pid, "start_ticks": fields[19],
                                      "user_ticks": fields[11], "system_ticks": fields[12], **memory}
                            observations.write(json.dumps(sample) + "\n")
                            observations.flush()
                            os.fsync(observations.fileno())
                        except (OSError, IndexError):
                            pass
                        next_sample = elapsed + 5
                    if elapsed >= budget:
                        os.killpg(child.pid, signal.SIGKILL)
                        timed_out = True
                        break
                    time.sleep(0.1)
                code = child.wait()
            cpu_after = resource.getrusage(resource.RUSAGE_CHILDREN)
            receipt.update(returncode=code, timed_out=timed_out, seconds=time.monotonic() - start,
                           interrupted_signal=self.stop_signal,
                           user_cpu_seconds=cpu_after.ru_utime - cpu_before.ru_utime,
                           system_cpu_seconds=cpu_after.ru_stime - cpu_before.ru_stime,
                           log_sha256=sha(directory / "stdout.log"), observations_sha256=sha(directory / "observations.jsonl"))
            if self.stop_signal is not None or (timed_out and batch_limited):
                raise BudgetExhausted("Native stage interrupted at batch boundary; no acceptance recorded")
            require(code == 0 and not timed_out, "Native stage did not complete successfully")
            require(self.binding(names, include_objects=(stage != "strict")) == before, "Inputs changed during native stage")
            if stage == "strict":
                require(obj_tmp.is_file() and obj_tmp.stat().st_size > 0, "Strict compile produced no nonempty object")
                target = self.modules[names[0]]
                receipt["object_sha256"] = sha(obj_tmp)
                receipt["source_sha256"] = target["source_sha256"]
                os.replace(obj_tmp, self.path(target["object_path"]))
            elif stage == "replay":
                target = self.modules[names[0]]
                receipt["object_sha256"] = sha(self.path(target["object_path"]))
                receipt["source_sha256"] = target["source_sha256"]
            else:
                receipt["audit_source_sha256"] = sha(audit_path)
                receipt["axioms"] = audit_output((directory / "stdout.log").read_text(), endpoints)
            receipt["status"] = "PASS"
        except Exception as error:
            receipt["status"] = "INCOMPLETE_BUDGET" if isinstance(error, BudgetExhausted) else "FAIL"
            receipt["failure"] = str(error)
            atomic_json(receipt_path, receipt)
            if isinstance(error, BudgetExhausted):
                raise
            raise StageFailure(label + "/" + stage + ": " + str(error)) from error
        finally:
            self.cleanup_active()
        atomic_json(receipt_path, receipt)
        print(json.dumps({"module_or_group": label, "stage": stage, "status": "PASS",
                          "seconds": receipt["seconds"], "receipt": str(receipt_path)}), flush=True)
        return {**receipt, "receipt_path": str(receipt_path), "receipt_sha256": sha(receipt_path), "reused": False}

    def audit(self, label, targets):
        names = [x["module"] for x in targets]
        endpoints = [endpoint for x in targets for endpoint in x["endpoints"]]
        before = self.binding(names)
        base = self.evidence / "attempts" / label / "imported_audit"
        if base.exists():
            for path in sorted(base.glob("*/receipt.json"), reverse=True):
                receipt = read_json(path)
                if receipt.get("status") != "PASS":
                    continue
                require(receipt["manifest_sha256"] == self.manifest_sha and receipt["binding_sha256"] == digest(before),
                        "Prior audit PASS has different frozen inputs")
                require(receipt["modules"] == names and receipt["endpoints"] == endpoints and
                        receipt["returncode"] == 0 and not receipt["timed_out"], "Prior audit identities differ")
                require(sha(path.parent / "stdout.log") == receipt["log_sha256"] and
                        sha(path.parent / "ImportedAudit.lean") == receipt["audit_source_sha256"], "Prior audit artifacts changed")
                require(audit_output((path.parent / "stdout.log").read_text(), endpoints) == receipt["axioms"], "Prior audit map changed")
                return {**receipt, "receipt_path": str(path), "receipt_sha256": sha(path), "reused": True}
        return self.execute(label, "imported_audit", names, endpoints)

    def progress(self, status, active=None, failure=None):
        atomic_json(self.evidence / "progress.json", {
            "schema": "p196-hosted-graph-progress-v1", "status": status,
            "manifest_sha256": self.manifest_sha, "initial_closure_sha256": self.closure_sha,
            "elapsed_seconds": time.monotonic() - self.started, "native_invocations_this_run": self.invocations,
            "modules": self.records, "audits": self.audit_records, "active": active, "failure": failure})

    def run(self):
        self.evidence.mkdir(parents=True, exist_ok=True)
        atomic_json(self.evidence / "runtime.json", self.runtime)
        self.progress("RUNNING")
        for index, target in enumerate(self.targets):
            name = target["module"]
            record = {"module": name, "source_path": target["source_path"], "source_sha256": target["source_sha256"],
                      "object_path": target["object_path"], "endpoints": target["endpoints"]}
            self.records[name] = record
            for stage in ("strict", "replay"):
                record["compile" if stage == "strict" else stage] = self.execute(name.removeprefix(PREFIX), stage, [name])
                record["object_sha256"] = sha(self.path(target["object_path"]))
                self.progress("RUNNING")
            if index == 113:
                self.audit_records["leaves114"] = self.audit("leaves114", self.targets[:114])
                for leaf in self.targets[:114]:
                    self.records[leaf["module"]]["audit"] = {"status": "PASS", "group": "leaves114",
                        "endpoint": leaf["endpoints"][0], "receipt_path": self.audit_records["leaves114"]["receipt_path"],
                        "receipt_sha256": self.audit_records["leaves114"]["receipt_sha256"]}
                self.progress("RUNNING")
            elif index in (114, 115):
                group = "aggregate5" if index == 114 else "coverage11"
                self.audit_records[group] = self.audit(group, [target])
                record["audit"] = {"status": "PASS", "group": group, "endpoints": target["endpoints"],
                    "receipt_path": self.audit_records[group]["receipt_path"],
                    "receipt_sha256": self.audit_records[group]["receipt_sha256"]}
                self.progress("RUNNING")
        final_binding = self.binding([x["module"] for x in self.targets])
        require(len(self.records) == 116 and set(self.audit_records) == {"leaves114", "aggregate5", "coverage11"},
                "Final verification coverage incomplete")
        require(all(x[stage]["status"] == "PASS" for x in self.records.values() for stage in ("compile", "replay", "audit")) and
                all(x["status"] == "PASS" for x in self.audit_records.values()), "Non-PASS stage in final result")
        endpoint_axioms = {name: axioms for audit in self.audit_records.values() for name, axioms in audit["axioms"].items()}
        expected = [x[1] for x in expected_leaves()] + [NS + x for x in AGGREGATE + COVERAGE]
        require(set(endpoint_axioms) == set(expected) and len(endpoint_axioms) == 130, "Final endpoint union mismatch")
        accepted = {"schema": "p196-hosted-graph-acceptance-v1", "status": "ACCEPTED",
                    "scope": "Exact saved stationary graph coverage only; no SCC, physical-cap, coherent path-lift, or P196 resolution claim.",
                    "manifest_sha256": self.manifest_sha, "initial_closure_sha256": self.closure_sha,
                    "closure_manifest_digest_sha256": self.closure_digest, "toolchain": TOOLCHAIN,
                    "selected_modules": [self.records[x["module"]] for x in self.targets[:114]],
                    "final_modules": [self.records[x["module"]] for x in self.targets[114:]],
                    "endpoint_axioms": endpoint_axioms, "audits": self.audit_records,
                    "accepted_dependencies": self.dependencies, "frozen_evidence": self.manifest["frozen_evidence"],
                    "final_binding": final_binding, "final_binding_sha256": digest(final_binding), "runtime": self.runtime,
                    "native_invocations_this_run": self.invocations}
        atomic_json(self.evidence / "ACCEPTED.json", accepted)
        self.progress("ACCEPTED")
        print(json.dumps({"status": "ACCEPTED", "receipt": str(self.evidence / "ACCEPTED.json"),
                          "selected_leaf_count": 114, "audited_endpoint_count": 130}), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", required=True)
    parser.add_argument("--plan-only", action="store_true")
    args = parser.parse_args()
    gate = None
    try:
        gate = Gate(args.manifest)
        signal.signal(signal.SIGTERM, gate.request_stop)
        signal.signal(signal.SIGINT, gate.request_stop)
        plan = gate.preflight()
        if args.plan_only:
            print(json.dumps(plan, indent=2))
            return 0
        gate.run()
        return 0
    except Exception as error:
        code = 3 if isinstance(error, BudgetExhausted) else 2 if isinstance(error, StageFailure) else 4
        status = "INCOMPLETE_BUDGET" if code == 3 else "INCOMPLETE_STAGE_FAILURE" if code == 2 else "PREFLIGHT_OR_BINDING_ERROR"
        if gate is not None and not args.plan_only and hasattr(gate, "closure_sha"):
            gate.progress(status, failure=str(error))
        print(json.dumps({"status": status, "error": str(error), "exit_code": code}), file=sys.stderr, flush=True)
        return code
    finally:
        if gate is not None:
            gate.cleanup_active()


if __name__ == "__main__":
    raise SystemExit(main())

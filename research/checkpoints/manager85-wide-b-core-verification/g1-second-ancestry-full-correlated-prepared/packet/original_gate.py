#!/usr/bin/env python3
"""Hosted-only finite standalone gate: NEW ScalarWidthTransport then SharpEvenAncestry then local X07WideBMiddleFour."""
import argparse
from contextlib import contextmanager
from datetime import datetime, timezone
import importlib.util
import math
import os
from pathlib import Path
import re
import resource
import signal
import subprocess
import sys
import time

spec = importlib.util.spec_from_file_location("frozen_intake", Path(__file__).with_name("intake.py"))
io = importlib.util.module_from_spec(spec)
spec.loader.exec_module(io)
need, read, sha, load, save = io.need, io.read, io.sha, io.load, io.save
LEAN_SHA = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_SHA = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
AS_LIMIT = 8 * 1024**3
MODULE_BUDGET = 1190
INTERRUPTS = {signal.SIGINT, signal.SIGTERM}

@contextmanager
def defer_interrupts():
    previous = signal.pthread_sigmask(signal.SIG_BLOCK, INTERRUPTS)
    try:
        yield previous
    finally:
        signal.pthread_sigmask(signal.SIG_SETMASK, previous)

def utc():
    return datetime.now(timezone.utc).isoformat()

def runtime(args):
    r = load(args.runtime_receipt, args.expected_runtime_receipt)
    need(r["lean_binary"]["sha256"] == LEAN_SHA and r["checker_binary"]["sha256"] == CHECKER_SHA
         and r["checker_source_commit"] == "e11f65c651edd58d68ba260015d2bfde5102cd7f"
         and r["install_provenance"]["archive_sha256"] == "6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"
         and r["install_provenance"]["archive_bytes"] == 343842845
         and r["workflow_commit"] == os.environ["GITHUB_SHA"]
         and r["workflow_run_id"] == os.environ["GITHUB_RUN_ID"], "Official runtime provenance mismatch")
    need(sha(read(args.toolchain / "bin/lean")) == LEAN_SHA and sha(read(args.checker)) == CHECKER_SHA,
         "Actual official runtime binary mismatch")
    need(not (args.toolchain / "lib/lean/P196").exists(), "Runtime project shadowing")
    return r

def environment(args):
    return {"PATH": str(args.toolchain / "bin") + ":/usr/local/bin:/usr/bin:/bin",
            "LC_ALL": "C.UTF-8", "TZ": "UTC", "LEAN_NUM_THREADS": "1", "OMP_NUM_THREADS": "1",
            "OPENBLAS_NUM_THREADS": "1", "LEAN_SYSROOT": str(args.toolchain),
            "LEAN_PATH": str(args.inputs / "lean"),
            "LD_LIBRARY_PATH": str(args.toolchain / "lib/lean") + ":" + str(args.toolchain / "lib")}

def context(args, c, generated):
    inputs = load(args.inputs / "input-context.json")
    need(inputs["status"] == "EXACT_61_ACCEPTED_INPUTS_READY"
         and inputs["manifest_sha256"] == args.expected_manifest
         and inputs["canonical_gate"] is False and not inputs["native_invocations"], "Unaccepted input context")
    actual_rows = {r["module"]: r for r in inputs["accepted_imports"]}
    need(set(actual_rows) == {r["module"] for r in c["accepted_imports"]}, "Input context scope mismatch")
    expected_objects = set()
    for row in c["accepted_imports"]:
        actual = actual_rows[row["module"]]
        need(all(actual[k] == v for k, v in row.items()), "Input provenance changed")
        for kind in ("source", "object"):
            raw = read(io.member(args.inputs, row[kind + "_path"]))
            need(sha(raw) == row[kind + "_sha256"] and len(raw) == actual[kind + "_bytes"],
                 "Accepted input bytes changed: " + row["module"])
        expected_objects.add(row["object_path"])
    for target in c["targets"]:
        src = io.member(args.inputs, target["source_path"])
        raw = read(src)
        need(sha(raw) == target["source_sha256"] and len(raw) == target["source_bytes"], "New source changed")
        obj = src.with_suffix(".olean")
        if target["module"] in generated:
            need(sha(read(obj)) == generated[target["module"]]["object_sha256"], "New object changed between stages")
            expected_objects.add(obj.relative_to(args.inputs).as_posix())
        else:
            need(not obj.exists(), "New object preexists its fresh compile")
    actual_objects = set()
    for path in (args.inputs / "lean").rglob("*"):
        need(not path.is_symlink(), "Project symlink")
        if path.is_file() and path.suffix == ".olean":
            actual_objects.add(path.relative_to(args.inputs).as_posix())
        need(path.suffix != ".trace" and path.name != "kernel-replay-ok.json", "Canonical state forbidden in standalone root")
    need(actual_objects == expected_objects, "Undeclared or missing project object")
    return {"status": "EXACT_INPUT_AND_GENERATED_OBJECTS_UNCHANGED", "accepted_input_count": 61,
            "generated_object_count": len(generated), "input_context_sha256": sha(read(args.inputs / "input-context.json")),
            "sole_project_LEAN_PATH": str(args.inputs / "lean"), "generated": generated}

class Gate:
    def __init__(self, args, c):
        self.args, self.c = args, c
        self.cpu = min(os.sched_getaffinity(0))
        self.receipt = {"schema": "p196-sharp-wide-standalone-result-v1", "status": "RUNNING",
            "started_at_utc": utc(), "source_commit": os.environ["GITHUB_SHA"], "run_id": os.environ["GITHUB_RUN_ID"],
            "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"], "manifest_sha256": args.expected_manifest,
            "runtime_receipt_sha256": args.expected_runtime_receipt, "canonical_gate": False,
            "canonical_ledger_mutations": False, "new_trace_sha256": None, "new_canonical_kernel_key": None,
            "p196_decided": False, "accepted_input_count": 61, "new_module_count": 3, "endpoint_count": 4,
            "old_dependency_builds": 0, "old_dependency_replays": 0, "modules": [],
            "resource_limits": {"address_space_bytes": AS_LIMIT, "cpu_affinity": [self.cpu],
                "module_proof_budget_seconds": MODULE_BUDGET, "unconditional_cleanup_seconds_max": 5,
                "total_per_module_proof_wall_seconds_upper_bound": 1195, "LEAN_NUM_THREADS": 1}}
        self.persist()

    def persist(self):
        save(self.args.output / "receipt.json", self.receipt)

    def stage(self, module_receipt, name, command, env, deadline):
        seconds = deadline - time.monotonic()
        need(seconds > 0, "Module proof deadline exhausted")
        out = self.args.output / module_receipt["module"]
        out.mkdir(exist_ok=True)
        stage = {"name": name, "command": command, "cwd": str(self.args.inputs / "lean"),
                 "status": "RUNNING", "started_at_utc": utc(), "wall_limit_seconds": seconds,
                 "log": module_receipt["module"] + "/" + name + ".log", "process_group_cleanup": "PENDING"}
        module_receipt["stages"].append(stage)
        save(out / (name + ".json"), stage)
        self.persist()
        process, error, started = None, None, time.monotonic()
        log_path = self.args.output / stage["log"]
        def limits():
            os.sched_setaffinity(0, {self.cpu})
            resource.setrlimit(resource.RLIMIT_AS, (AS_LIMIT, AS_LIMIT))
            cpu_seconds = min(1200, max(1, math.ceil(seconds)))
            resource.setrlimit(resource.RLIMIT_CPU, (cpu_seconds, cpu_seconds))
            resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
            signal.signal(signal.SIGINT, signal.SIG_DFL)
            signal.signal(signal.SIGTERM, signal.SIG_DFL)
            signal.pthread_sigmask(signal.SIG_SETMASK, registration_mask)
        try:
            print(module_receipt["module"] + " " + name + " starting", flush=True)
            with log_path.open("wb") as log:
                # Parent cannot receive an interrupt between child creation and registration.
                # The child restores its inherited mask only after limits and default handlers.
                with defer_interrupts() as registration_mask:
                    process = subprocess.Popen(command, cwd=self.args.inputs / "lean", env=env,
                        stdin=subprocess.DEVNULL, stdout=log, stderr=subprocess.STDOUT,
                        start_new_session=True, preexec_fn=limits)
                while process.poll() is None:
                    remaining = deadline - time.monotonic()
                    if remaining <= 0:
                        raise TimeoutError("Module proof wall deadline reached")
                    try:
                        process.wait(timeout=min(30, remaining))
                    except subprocess.TimeoutExpired:
                        print(module_receipt["module"] + " " + name + " running", flush=True)
                stage["returncode"] = process.returncode
                need(process.returncode == 0, name + " returned " + str(process.returncode))
                stage["status"] = "PASSED"
        except BaseException as caught:
            error = caught
            stage.update(status="FAILED", error={"type": type(caught).__name__, "message": str(caught)})
        finally:
            with defer_interrupts():
                if process is not None:
                    # Always kill descendants, including those of an already-exited leader.
                    try:
                        os.killpg(process.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    try:
                        process.wait(timeout=5)
                        stage["process_group_cleanup"] = "KILLED_AND_REAPED"
                    except subprocess.TimeoutExpired as cleanup_error:
                        stage["process_group_cleanup"] = "FAILED"
                        error = cleanup_error
                    stage["returncode"] = process.returncode
                stage.update(finished_at_utc=utc(), wall_seconds=time.monotonic() - started)
                if log_path.exists():
                    raw = read(log_path)
                    stage.update(log_sha256=sha(raw), log_bytes=len(raw))
                if error is not None:
                    stage["status"] = "FAILED"
                save(out / (name + ".json"), stage)
                self.persist()
        if error is not None:
            raise error
        return stage

def audit(text, names):
    pattern = r"'([^'\n]+)'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
    matches = list(re.finditer(pattern, text))
    need([m.group(1) for m in matches] == names, "Imported axiom endpoint/order mismatch")
    observed = {}
    for match in matches:
        axioms = [x.strip() for x in (match.group(2) or "").split(",") if x.strip()]
        need(set(axioms) <= io.ALLOWED, "Unapproved axiom")
        observed[match.group(1)] = axioms
    return observed

def run(args, c, gate):
    runtime(args)
    env, generated = environment(args), {}
    lean = str(args.toolchain / "bin/lean")
    base = [lean, "-j1", "-DElab.async=false", "-DwarningAsError=true"]
    for target in c["targets"]:
        context(args, c, generated)
        io.packet(args)
        r = {"module": target["module"], "status": "RUNNING", "source_sha256": target["source_sha256"],
             "source_bytes": target["source_bytes"], "endpoints": target["endpoints"], "stages": [],
             "canonical_gate": False, "canonical_kernel_key": None, "trace_sha256": None,
             "input_context_sha256": sha(read(args.inputs / "input-context.json")),
             "previous_new_module_objects": dict(generated)}
        gate.receipt["modules"].append(r)
        gate.persist()
        src = io.member(args.inputs, target["source_path"])
        obj = src.with_suffix(".olean")
        stem = src.relative_to(args.inputs / "lean").with_suffix("").as_posix()
        deadline = time.monotonic() + MODULE_BUDGET
        try:
            gate.stage(r, "compile", base + ["-o", stem + ".olean", "-i", stem + ".ilean",
                "-c", stem + ".c", stem + ".lean"], env, deadline)
            generated[target["module"]] = {"object_sha256": sha(read(obj)), "object_bytes": obj.stat().st_size}
            r.update(generated[target["module"]])
            save(args.output / target["module"] / "after-compile.json", context(args, c, generated))
            gate.stage(r, "official-replay", [str(args.checker), "--verbose", target["module"]], env, deadline)
            text = read(args.output / target["module"] / "official-replay.log").decode()
            need(re.findall(r"(?m)^replaying\s+(\S+)\s*$", text) == [target["module"]],
                 "Official checker must replay exactly this new module")
            save(args.output / target["module"] / "after-replay.json", context(args, c, generated))
            r["same_object_official_replay"] = True
            snippet = read(io.member(args.packet, target["audit_path"]))
            need(sha(snippet) == target["audit_sha256"], "Audit snippet changed")
            audit_file = args.output / target["module"] / "ImportedAudit.lean"
            io.copy(snippet, audit_file)
            gate.stage(r, "imported-audit", base + [str(audit_file)], env, deadline)
            audit_text = read(args.output / target["module"] / "imported-audit.log").decode()
            r["observed_axioms"] = audit(audit_text, target["endpoints"])
            save(args.output / target["module"] / "after-audit.json", context(args, c, generated))
            r.update(status="PASS_SCOPED", imported_complete_type_ascriptions_passed=True,
                     predicate_body_printed=target["predicate_type_and_body_print"],
                     predicate_body_equality_separately_proved=False, audit_sha256=sha(snippet))
        except BaseException as error:
            r.update(status="FAILED_NOT_ACCEPTED", error={"type": type(error).__name__, "message": str(error)})
            raise
        finally:
            with defer_interrupts():
                r["retained_generated_files"] = []
                for suffix in (".olean", ".ilean", ".c"):
                    file = src.with_suffix(suffix)
                    if file.exists():
                        raw = read(file)
                        r["retained_generated_files"].append({"path": file.relative_to(args.inputs).as_posix(),
                            "bytes": len(raw), "sha256": sha(raw), "accepted": r["status"] == "PASS_SCOPED"})
                save(args.output / target["module"] / "receipt.json", r)
                gate.persist()
    gate.receipt.update(status="PASS_SCOPED", accepted_new_module_count=3,
                        audited_endpoint_count=4, all_61_accepted_input_pairs_preserved=True)
    gate.persist()

def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("packet", "inputs", "toolchain", "checker", "runtime-receipt", "output"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--expected-manifest", required=True)
    p.add_argument("--expected-runtime-receipt", required=True)
    args = p.parse_args()
    for k, v in vars(args).items():
        if isinstance(v, Path):
            setattr(args, k, Path(os.path.abspath(v)))
    need(os.environ.get("GITHUB_ACTIONS") == "true" and os.environ.get("RUNNER_ENVIRONMENT") == "github-hosted"
         and os.environ.get("GITHUB_REPOSITORY") == io.REPO
         and os.environ.get("GITHUB_REF_NAME") == "ci/serotine57-t5-gauge", "Native execution is hosted-only")
    need(not args.output.exists(), "Use a fresh gate output")
    args.output.mkdir(parents=True)
    c = io.packet(args)
    gate = Gate(args, c)
    interrupted_once = False
    def interrupted(number, frame):
        nonlocal interrupted_once
        if interrupted_once:
            return
        interrupted_once = True
        raise InterruptedError("Received signal " + str(number))
    signal.signal(signal.SIGTERM, interrupted)
    signal.signal(signal.SIGINT, interrupted)
    try:
        run(args, c, gate)
        return 0
    except BaseException as error:
        gate.receipt.update(status="FAILED_NOT_ACCEPTED", error={"type": type(error).__name__, "message": str(error)})
        print(type(error).__name__ + ": " + str(error), file=sys.stderr, flush=True)
        return 1
    finally:
        with defer_interrupts():
            gate.receipt["finished_at_utc"] = utc()
            gate.persist()

if __name__ == "__main__":
    raise SystemExit(main())

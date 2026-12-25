#!/usr/bin/env python3
"""Five-reuse/one-prebuild CLI/scope adapter around the byte-identical original47a monitor.

The original resource monitor file, process observation, termination, inherited
limits and main loop remain unchanged. This adapter supplies only the pinned
driver CLI and additional scope/prior-object guards. It never writes a ledger.
"""
from __future__ import annotations
import argparse
import importlib.util
import json
import math
import os
from pathlib import Path
import runpy
import sys

ORIGINAL_MONITOR_SHA256 = "69cf9bc589657b925b7bc67b4f7c07aef7c128bf857cbda365f6f69638018f04"
DRIVER_SHA256 = "60fd35cf3a5dbba0b390118970930177264940bb9583f3318bc53494dc0d77de"


def require(value, message):
    if not value:
        raise AssertionError(message)


def import_original(path):
    import hashlib
    raw = path.read_bytes()
    require(not path.is_symlink() and hashlib.sha256(raw).hexdigest() == ORIGINAL_MONITOR_SHA256,
            "The original47a resource monitor must remain byte-identical")
    spec = importlib.util.spec_from_file_location("p196_original47a_monitor", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def prior_total_violation(totals, prior):
    for module, seconds in prior.items():
        current = totals.get(module, 0.0)
        if current + seconds >= 1200:
            return {"module": module, "prior_same_object_seconds": seconds,
                    "current_compile_replay_seconds": current,
                    "known_same_object_seconds": seconds + current}
    return None


def scope_violation(row, selected, foundation, reused, canonical_start):
    module, kind = row.get("module"), row.get("kind")
    if kind == "compile" and module in foundation | reused:
        return {"kind": "forbidden_preserved_object_compile", "module": module, "pid": row["pid"]}
    if kind == "replay" and module in foundation:
        return {"kind": "forbidden_foundation_replay", "module": module, "pid": row["pid"]}
    if canonical_start is None:
        if kind == "replay":
            return {"kind": "official_replay_before_all_prebuilds", "module": module, "pid": row["pid"]}
        if kind == "compile" and module is not None and module not in selected - reused:
            return {"kind": "prebuild_compiler_outside_light6", "module": module, "pid": row["pid"]}
    elif (kind == "compile" and module in selected and
          row["start_boot_seconds"] >= canonical_start):
        return {"kind": "selected_object_recompiled_during_canonical", "module": module, "pid": row["pid"]}
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", type=Path, required=True)
    parser.add_argument("--record", type=Path, required=True)
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command[1:] if args.command[:1] == ["--"] else args.command
    repo = args.repo_root.resolve()
    require(repo == Path.cwd().resolve(), "Run the scoped monitor from the repository root")
    root = Path(os.environ["GATE_ROOT"])
    require(not root.is_absolute() and ".." not in root.parts, "Unsafe gate root")
    require(Path(__file__).resolve() == (repo / root / "gate/prebuild_monitor.py").resolve(),
            "Scoped adapter path differs")
    driver_path = repo / root / "gate/prebuild_verify.py"
    import hashlib
    require(not driver_path.is_symlink()
            and hashlib.sha256(driver_path.read_bytes()).hexdigest() == DRIVER_SHA256,
            "Only the reviewed prebuild/canonical driver is allowed")
    driver = runpy.run_path(str(driver_path))
    cfg, checked_repo, checked_root, temp, api = driver["load_configuration"]()
    require(repo == checked_repo and root == checked_root, "Driver and adapter roots disagree")
    require(command == ["python3", str(root / "gate/prebuild_verify.py")],
            "Expected exactly the pinned no-argument prebuild/canonical driver")
    context = driver["load_inputs"](cfg, repo, root, temp, api)
    record_path = driver["safe_runtime_path"](args.record, temp, repo)
    require(record_path == temp / "w20-resource-monitor.json" and not record_path.exists(),
            "Refuse a noncanonical or stale resource receipt")
    require(not (temp / driver["RECEIPT_NAME"]).exists()
            and not (temp / driver["LOG_DIRECTORY"]).exists(), "Refuse a previous driver attempt")
    monitor = import_original(repo / root / "gate/resource_monitor.py")
    require(sys.platform == "linux" and Path("/proc/self/stat").is_file()
            and hasattr(monitor.time, "CLOCK_BOOTTIME"), "The real Linux monitor is mandatory")
    canonical = driver["canonical_command"](cfg, temp)
    selected = set(context["selected"])
    foundation = set(context["bound"]["authenticated_foundation_objects"])
    reused = set(context["reused"])
    prior = {m: row["known_same_object_compile_replay_seconds"]
             for m, row in context["intake"]["prior_object_resources"].items()}
    require(not set(prior) & reused, "Foundation and reused cost scopes overlap")
    prior.update({m: row["compile_replay_seconds"]
                  for m, row in context["partial_intake"]["prior_object_resources"].items()})
    source_commit = os.environ["GITHUB_SHA"]
    driver_receipt_path = temp / driver["RECEIPT_NAME"]
    adapter_sha = monitor.fingerprint(__file__)
    original_observation = monitor.Observation

    class ScopedObservation(original_observation):
        def __init__(self, *values):
            super().__init__(*values)
            self.scope_checked_rows = set()
            self.scope_driver_final = None
            self.record.update(
                scope_schema="p196-light6-prebuild-continuous-monitor-v1",
                monitored_command_kind="prebuild1-reuse5-then-unchanged-canonical",
                scope_adapter_sha256=adapter_sha, scope_driver_sha256=DRIVER_SHA256,
                scope_monitor_pid=os.getpid(), canonical_command=canonical,
                original_monitor_sha256=ORIGINAL_MONITOR_SHA256,
                original_monitor_file_unchanged=True,
                original_resource_observation_and_termination_core_unchanged=True,
                preserved_foundation_modules=sorted(foundation),
                preserved_unreplayed_modules=sorted(reused),
                allowed_prebuild_modules=sorted(selected - reused),
                prior_same_object_compile_replay_seconds=prior,
                prior_unreplayed_object_resources=context["partial_intake"]["prior_object_resources"],
                prior_foundation_object_resources=context["intake"]["prior_object_resources"],
                foundation_intake_sha256=context["intake_pin"]["sha256"],
                partial_retry_intake_sha256=context["partial_intake_pin"]["sha256"],
                known_prior_plus_current_module_seconds={},
                all_selected_modules_fresh=False, driver_returncode=None,
                actual_canonical_returncode=None,
                canonical_returncode_field_means="enclosing monitored driver returncode",
                mathematical_verification_claimed=False)

        def read_driver(self):
            if not driver_receipt_path.exists():
                return None
            value = driver["load_json_file"](driver_receipt_path)
            require(value["schema"] == "p196-light6-prebuild-then-canonical-v1"
                    and value["source_commit"] == source_commit
                    and value["inputs_sha256"] == os.environ["INPUTS_SHA256"]
                    and value["driver_sha256"] == DRIVER_SHA256
                    and value["canonical_command"] == canonical, "Live driver receipt binding differs")
            return value

        def enforce_scope_and_prior(self):
            progress = self.read_driver()
            canonical_start = None if progress is None else progress.get("canonical_started_boot_seconds")
            if canonical_start is not None:
                require(isinstance(canonical_start, (int, float))
                        and not isinstance(canonical_start, bool)
                        and math.isfinite(canonical_start) and canonical_start > 0,
                        "Invalid canonical start bound")
            for row in self.rows:
                if row["index"] in self.scope_checked_rows:
                    continue
                self.scope_checked_rows.add(row["index"])
                violation = scope_violation(row, selected, foundation, reused, canonical_start)
                if violation:
                    self.latch(violation.pop("kind"), **violation)
            totals = self.record["module_totals_seconds"]
            self.record["known_prior_plus_current_module_seconds"] = {
                m: totals.get(m, 0.0) + prior.get(m, 0.0)
                for m in set(totals) | set(prior)}
            violation = prior_total_violation(totals, prior)
            if violation:
                self.latch("prior_plus_current_same_object_wall_limit", **violation)
            return progress

        def observe(self, members, now):
            super().observe(members, now)
            self.enforce_scope_and_prior()

        def finish(self, now, returncode):
            super().finish(now, returncode)
            try:
                progress = self.enforce_scope_and_prior()
                self.record["driver_returncode"] = returncode
                if progress is not None:
                    self.record["driver_receipt_sha256"] = monitor.fingerprint(driver_receipt_path)
                    self.record["driver_status"] = progress["status"]
                    self.record["actual_canonical_returncode"] = progress["canonical_returncode"]
                    self.record["canonical_was_started"] = progress["canonical_started"]
                    require(returncode != 0 or (progress["canonical_started"]
                            and progress["canonical_returncode"] == 0
                            and progress["status"] == "CANONICAL_RETURNED_ZERO"),
                            "A zero driver return requires the actual unchanged canonical command")
                elif returncode == 0:
                    self.latch("driver_exited_zero_without_durable_receipt")
            except BaseException as error:
                self.latch("scoped_finalization_failure", error_type=type(error).__name__, error=str(error))
            if self.record["violations"]:
                self.record["status"] = "failed"
            self.checkpoint(monitor.boot_seconds(), force=True)

    # Only the CLI and additional subclass guards are adapted. All inherited
    # resource observation, limits, process lifecycle and termination remain47a.
    monitor.parse_arguments = lambda: (repo, record_path, command)
    monitor.Observation = ScopedObservation
    return monitor.main()


if __name__ == "__main__":
    sys.exit(main())

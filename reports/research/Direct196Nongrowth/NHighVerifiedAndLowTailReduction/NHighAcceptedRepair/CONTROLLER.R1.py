#!/usr/bin/env python3
"""Disabled N1122 isolated-recovery controller. External reviewed activation is mandatory."""
import datetime
import decimal
import hashlib
import json
import math
import os
from pathlib import Path
import re
import resource
import signal
import subprocess
import sys
import time
import traceback

ROOT = Path(__file__).resolve().parent
PLAN_PATH = ROOT / "PLAN.R1.json"
MANAGED_STOP_SIGNAL = None
NS = 1_000_000_000
D = decimal.Decimal
IDENTITY_KEYS = ("bytes", "sha256", "git_blob")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def identity(path):
    path = Path(path)
    size = path.stat().st_size
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(size).encode() + b"\0")
    total = 0
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            sha.update(chunk)
            git.update(chunk)
            total += len(chunk)
    if total != size or path.stat().st_size != size:
        raise RuntimeError("File changed while hashing: " + str(path))
    return {"path": str(path), "bytes": size, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}

def verify(ref):
    got = identity(ref["path"])
    if any(got[k] != ref[k] for k in IDENTITY_KEYS):
        raise RuntimeError("Frozen identity changed: " + ref["path"])
    return got

def read_pinned(ref):
    verify(ref)
    body = Path(ref["path"]).read_bytes()
    if len(body) != ref["bytes"] or hashlib.sha256(body).hexdigest() != ref["sha256"]:
        raise RuntimeError("Pinned read changed: " + ref["path"])
    return body

def fsync_directory(path):
    fd = os.open(str(path), os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)

def durable(path, value, exclusive=False):
    path = Path(path)
    raw = (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode()
    if exclusive:
        with path.open("xb") as f:
            f.write(raw)
            f.flush()
            os.fsync(f.fileno())
    else:
        tmp = path.with_name(path.name + ".next")
        with tmp.open("wb") as f:
            f.write(raw)
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp, path)
    fsync_directory(path.parent)

def seconds(value):
    return str(D(value) / D(NS))

def load_plan():
    plan = json.loads((PLAN_PATH).read_text())
    if not hasattr(signal, "pthread_sigmask"):
        raise RuntimeError("POSIX managed-signal masking unavailable")
    if plan["root"] != str(ROOT) or plan["execution_authorized"] is not False:
        raise RuntimeError("Wrong root or preparation authorization")
    if plan["old_accounting"]["actual_active_seconds"] is not None:
        raise RuntimeError("Old unknown cost must remain unknown")
    if plan["old_accounting"]["old_reusable_credit"] != 0:
        raise RuntimeError("No reusable old credit")
    if plan["bounds"] != {
        "active_ns": 300 * NS, "replay_ns": 120 * NS, "cleanup_ns": 5 * NS,
        "sampled_group_rss_bytes": 3 * 1024 ** 3,
        "per_process_address_space_bytes": 8 * 1024 ** 3,
        "workers": 1, "maximum_new_attempts": 1, "maximum_native_stages": 3
    }:
        raise RuntimeError("Bound mutation")
    verify(plan["controller"])
    verify(plan["controller_runtime"])
    if str(Path(sys.executable).resolve()) != str(Path(plan["controller_runtime"]["path"]).resolve()):
        raise RuntimeError("Controller Python runtime changed")
    return plan

def frozen_refs(plan):
    return [plan["input"], plan["controller"], plan["controller_runtime"], plan["disposition"],
            plan["selected"]["source"], plan["selected"]["audit"],
            *plan["history"].values(), *plan["runtime_files"],
            *[ref for item in plan["dependencies"] for ref in (item["source"], item["object"])]]

def validate_frozen(plan, retained_products=()):
    return [verify(ref) for ref in [*frozen_refs(plan), *retained_products]]

def observe_old(plan):
    """File observation only: no PID lookup, process signaling, or original-file write."""
    spec = plan["original_observation"]
    records = []
    for name, path in spec["paths"].items():
        p = Path(path)
        rec = {"name": name, "path": str(p), "exists": p.exists()}
        if p.exists():
            rec["identity"] = identity(p)
            if name == "result":
                try:
                    rec["body"] = json.loads(p.read_text())
                except Exception as exc:
                    rec["parse_error"] = repr(exc)
        records.append(rec)
    by_name = {r["name"]: r for r in records}
    result = by_name["result"]
    old_status = (result.get("body") or {}).get("status")
    unchanged_running = (
        result.get("identity", {}).get("git_blob") == spec["running_snapshot_git_blob"]
        and old_status == "RUNNING"
    )
    any_target_product = any(by_name[n]["exists"] for n in ("olean", "ilean"))
    accepted_candidate = old_status == "THREEPASS_EXACT_SELECTED_TARGET"
    if accepted_candidate:
        decision = "STOP_REPLACEMENT_RECOVER_ACCEPTED_CANDIDATE"
    elif not unchanged_running or any_target_product:
        decision = "BLOCK_CHANGED_OLD_EVIDENCE_REQUIRES_MANAGER_RECONCILIATION"
    else:
        decision = "UNCHANGED_NONTERMINAL_OBSERVATION_ONLY"
    return {
        "captured_utc": utc(), "captured_unix_ns": time.time_ns(),
        "decision": decision, "records": records,
        "old_disposition": "ABANDONED_UNOBSERVED_NO_ACCEPTANCE",
        "old_actual_active_seconds": None, "old_actual_cleanup_seconds": None,
        "old_actual_upper_bound_seconds": None,
        "old_process_state": "UNKNOWN_NOT_PROBED"
    }

def old_fingerprint(observation):
    return [(r["name"], r["exists"], r.get("identity")) for r in observation["records"]]

def preflight():
    plan = load_plan()
    if (ROOT / "ATTEMPT_STARTED.json").exists():
        raise RuntimeError("Attempt already marked; no implicit restart")
    frozen = validate_frozen(plan)
    old = observe_old(plan)
    cpus = sorted(os.sched_getaffinity(0))
    if not cpus:
        raise RuntimeError("No allowed CPU")
    record = {
        "schema": "support388-N1122-isolated-prelaunch-v1",
        "created_utc": utc(), "created_unix_ns": time.time_ns(),
        "plan": identity(PLAN_PATH), "controller": identity(__file__),
        "disposition": plan["disposition"], "frozen_context": frozen,
        "old_observation": old,
        "selected_cpu": cpus[0], "allowed_cpu_snapshot": cpus,
        "status": "READY_FOR_EXPLICIT_MANAGER_ACTIVATION" if
            old["decision"] == "UNCHANGED_NONTERMINAL_OBSERVATION_ONLY" else old["decision"],
        "native_processes_created": 0, "activation": None
    }
    path = ROOT / "preflight" / ("PRELAUNCH-" + str(time.time_ns()) + ".json")
    durable(path, record, True)
    print(json.dumps({"prelaunch": identity(path), "status": record["status"],
                      "native_processes_created": 0}), flush=True)
    return 0 if record["status"] == "READY_FOR_EXPLICIT_MANAGER_ACTIVATION" else 2

def receipt(value, label):
    if not isinstance(value, str) or re.fullmatch(r"[0-9a-f]{40}", value) is None:
        raise RuntimeError("Missing immutable " + label + " receipt")

def require_activation(path, plan, prelaunch, activation_pin=None):
    if activation_pin is not None:
        verify(activation_pin)
    a = json.loads(Path(path).read_text())
    if a.get("schema") != "manager365-N1122-isolated-recovery-final-activation-v1":
        raise RuntimeError("Wrong activation schema")
    expected = {
        "plan_git_blob": identity(PLAN_PATH)["git_blob"],
        "controller_git_blob": plan["controller"]["git_blob"],
        "prelaunch_git_blob": prelaunch["pin"]["git_blob"],
        "disposition_git_blob": plan["disposition"]["git_blob"],
        "source_git_blob": plan["selected"]["source"]["git_blob"],
        "audit_git_blob": plan["selected"]["audit"]["git_blob"]
    }
    for key, value in expected.items():
        if a.get(key) != value:
            raise RuntimeError("Activation identity mismatch: " + key)
    if a.get("holder") != 370 or a.get("operator") != 388:
        raise RuntimeError("Activation holder/operator mismatch")
    manager = a.get("manager_activation", {})
    root = a.get("root_activation", {})
    review = a.get("independent_controller_review", {})
    if manager.get("agent") != 365 or manager.get("approved") is not True:
        raise RuntimeError("Final manager365 activation absent")
    receipt(manager.get("receipt"), "manager activation")
    if root.get("holder") != 370 or root.get("approved") is not True:
        raise RuntimeError("Root370 activation absent")
    receipt(root.get("receipt"), "Root activation")
    if review.get("status") != "PASS" or review.get("reviewer") in (None, 388):
        raise RuntimeError("Independent controller review absent")
    receipt(review.get("receipt"), "independent review")
    if review.get("controller_git_blob") != plan["controller"]["git_blob"]:
        raise RuntimeError("Independent review controller mismatch")
    if review.get("plan_git_blob") != expected["plan_git_blob"]:
        raise RuntimeError("Independent review plan mismatch")
    if a.get("bounds") != plan["bounds"] or a.get("maximum_new_attempts") != 1:
        raise RuntimeError("Activation bounds mismatch")
    if a.get("old_disposition") != "ABANDONED_UNOBSERVED_NO_ACCEPTANCE":
        raise RuntimeError("Old disposition changed")
    if a.get("cost_model") != "UNKNOWN_OLD_PLUS_MEASURED_NEW":
        raise RuntimeError("Old cost model changed")
    if a.get("unknown_old_execution_acknowledged") is not True:
        raise RuntimeError("Unknown old execution not acknowledged")
    if a.get("combined_family_actual_bound", "missing") is not None:
        raise RuntimeError("No combined family actual bound")
    claim = a.get("claim", {})
    if claim.get("taskId") != plan["required_claim_taskId"] or claim.get("agentNumber") != 370:
        raise RuntimeError("Claim task/holder mismatch")
    if claim.get("status") != "active" or type(claim.get("fence")) is not int or claim["fence"] <= 0:
        raise RuntimeError("Claim status/fence")
    if type(claim.get("expiresAt")) is not int or claim["expiresAt"] <= time.time_ns() // 1_000_000:
        raise RuntimeError("Claim expired")
    return a

def require_room(activation, active_ns, cleanup_ns):
    room_ms = math.ceil((active_ns + cleanup_ns) / 1_000_000)
    if activation["claim"]["expiresAt"] < time.time_ns() // 1_000_000 + room_ms:
        raise RuntimeError("Claim lacks stage plus cleanup room")

def parse_stat(raw):
    tail = raw[raw.rfind(")") + 2:].split()
    if len(tail) < 22:
        raise RuntimeError("Truncated /proc stat")
    return {"state": tail[0], "pgid": int(tail[2]), "start_ticks": int(tail[19]),
            "virtual_bytes": int(tail[20]), "rss_pages": int(tail[21])}

def group_members(pgid):
    """Sample one process group; disappearance is a race, unreadable live state is an error."""
    found = []
    page_size = os.sysconf("SC_PAGE_SIZE")
    for path in Path("/proc").iterdir():
        if not path.name.isdigit():
            continue
        try:
            stat = parse_stat((path / "stat").read_text())
        except (FileNotFoundError, ProcessLookupError):
            continue
        if stat["pgid"] != pgid:
            continue
        found.append({"pid": int(path.name), **stat,
                      "rss_bytes": max(0, stat["rss_pages"]) * page_size})
    return found, sum(x["rss_bytes"] for x in found)

def restrict_child(cpu, as_bytes, receipt_path):
    os.sched_setaffinity(0, {cpu})
    resource.setrlimit(resource.RLIMIT_AS, (as_bytes, as_bytes))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    observed_cpus = sorted(os.sched_getaffinity(0))
    observed_as = resource.getrlimit(resource.RLIMIT_AS)
    observed_core = resource.getrlimit(resource.RLIMIT_CORE)
    if observed_cpus != [cpu] or observed_as != (as_bytes, as_bytes) or observed_core != (0, 0):
        raise RuntimeError("Child resource restriction did not bind")
    durable(receipt_path, {"pid": os.getpid(), "pgid": os.getpgrp(),
        "observed_cpu_affinity": observed_cpus, "observed_rlimit_as": list(observed_as),
        "observed_rlimit_core": list(observed_core), "created_utc": utc(),
        "phase": "AFTER_RESTRICTION_BEFORE_NATIVE_EXEC"}, True)
    signal.pthread_sigmask(signal.SIG_UNBLOCK, {signal.SIGINT, signal.SIGTERM})

def cleanup_group(proc, available_ns, rss_limit):
    """Always attempt final group KILL, including after leader exit and observer exceptions."""
    start = time.monotonic_ns()
    deadline = start + max(0, available_ns)
    errors = []
    signals = []
    last_group = None
    peak_rss = 0
    try:
        try:
            os.killpg(proc.pid, signal.SIGTERM)
            signals.append("SIGTERM")
        except ProcessLookupError:
            signals.append("SIGTERM_GROUP_ABSENT")
        except BaseException as exc:
            errors.append("SIGTERM: " + repr(exc))
        try:
            proc.wait(timeout=min(0.05, max(0.0, (deadline - time.monotonic_ns()) / NS)))
        except subprocess.TimeoutExpired:
            pass
        except BaseException as exc:
            errors.append("TERM_WAIT: " + repr(exc))
    finally:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
            signals.append("SIGKILL")
        except ProcessLookupError:
            signals.append("SIGKILL_GROUP_ABSENT")
        except BaseException as exc:
            errors.append("SIGKILL: " + repr(exc))
        while True:
            try:
                last_group, rss = group_members(proc.pid)
                peak_rss = max(peak_rss, rss)
                if rss > rss_limit and "CLEANUP_SAMPLED_GROUP_RSS_LIMIT" not in errors:
                    errors.append("CLEANUP_SAMPLED_GROUP_RSS_LIMIT")
                live = [x for x in last_group if x["state"] != "Z"]
            except BaseException as exc:
                errors.append("GROUP_OBSERVATION: " + repr(exc))
                live = None
                break
            try:
                code = proc.poll()
            except BaseException as exc:
                errors.append("LEADER_POLL: " + repr(exc))
                code = None
            if not live and code is not None:
                break
            if time.monotonic_ns() >= deadline:
                errors.append("CLEANUP_DEADLINE_EXHAUSTED")
                break
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            except BaseException as exc:
                errors.append("REPEATED_SIGKILL: " + repr(exc))
                break
            time.sleep(min(0.01, max(0.0, (deadline - time.monotonic_ns()) / NS)))
    elapsed = time.monotonic_ns() - start
    remaining_live = None if last_group is None else [x for x in last_group if x["state"] != "Z"]
    return {
        "cleanup_ns": elapsed, "cleanup_seconds": seconds(elapsed),
        "exit_code": proc.returncode, "signals": signals, "errors": errors,
        "sampled_peak_group_rss_bytes": peak_rss,
        "remaining_group": last_group, "remaining_live_group": remaining_live,
        "leader_termination_observed": proc.returncode is not None,
        "group_vacancy_observed": remaining_live == []
    }

def axiom_gate(text, endpoints):
    if "sorryAx" in text:
        return False, {"reason": "sorryAx"}
    result = {}
    for endpoint in endpoints:
        pat = re.compile(r"'" + re.escape(endpoint) +
                         r"'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
        matches = list(pat.finditer(text))
        if len(matches) != 1:
            return False, {"reason": "missing-or-duplicate-query", "endpoint": endpoint,
                           "count": len(matches)}
        axioms = {x.strip() for x in (matches[0].group(1) or "").split(",") if x.strip()}
        if not axioms <= ALLOWED_AXIOMS:
            return False, {"reason": "unexpected-axioms", "endpoint": endpoint,
                           "axioms": sorted(axioms)}
        result[endpoint] = sorted(axioms)
    return True, result

def post_exit_violations(code, reason, error, active_ns, cap_ns, total_active_ns,
                         total_cleanup_ns, peak_rss, bounds, cleanup):
    violations = []
    if reason:
        violations.append(reason)
    if error:
        violations.append("PROCESS_OR_CONTROLLER_EXCEPTION")
    if code != 0:
        violations.append("NONZERO_OR_UNOBSERVED_EXIT")
    if active_ns > cap_ns:
        violations.append("POST_EXIT_STAGE_LIMIT")
    if total_active_ns > bounds["active_ns"]:
        violations.append("POST_EXIT_CUMULATIVE_ACTIVE_LIMIT")
    if total_cleanup_ns > bounds["cleanup_ns"]:
        violations.append("POST_EXIT_CUMULATIVE_CLEANUP_LIMIT")
    if peak_rss > bounds["sampled_group_rss_bytes"]:
        violations.append("POST_EXIT_SAMPLED_GROUP_RSS_LIMIT")
    if cleanup["errors"] or not cleanup["group_vacancy_observed"] or not cleanup["leader_termination_observed"]:
        violations.append("CLEANUP_OR_TERMINATION_UNRECONCILED")
    return violations

def interrupted(signum, frame):
    """Record only: never raise across cleanup or accounting entry."""
    global MANAGED_STOP_SIGNAL
    MANAGED_STOP_SIGNAL = signum

def managed_stop_signals():
    """Safe-point observation includes signals pending while launch/accounting is masked."""
    pending = set(signal.sigpending()) & {signal.SIGINT, signal.SIGTERM}
    if MANAGED_STOP_SIGNAL is not None:
        pending.add(MANAGED_STOP_SIGNAL)
    return sorted(pending)

def run(activation_path):
    plan = load_plan()
    if (ROOT / "ATTEMPT_STARTED.json").exists() or (ROOT / "RESULT.json").exists():
        raise RuntimeError("Existing new attempt/result; no implicit retry")
    initial_activation = json.loads(Path(activation_path).read_text())
    pre_path = Path(initial_activation["prelaunch_path"])
    if pre_path.parent != ROOT / "preflight":
        raise RuntimeError("Prelaunch must belong to isolated root")
    pre_pin = identity(pre_path)
    pre = json.loads(pre_path.read_text())
    if pre["status"] != "READY_FOR_EXPLICIT_MANAGER_ACTIVATION":
        raise RuntimeError("Prelaunch not ready")
    if time.time_ns() - pre["created_unix_ns"] > plan["prelaunch_freshness_ns"]:
        raise RuntimeError("Prelaunch too old; obtain fresh read-only preflight and activation")
    if pre["plan"]["git_blob"] != identity(PLAN_PATH)["git_blob"]:
        raise RuntimeError("Prelaunch plan changed")
    activation_pin = identity(activation_path)
    activation = require_activation(activation_path, plan, {"pin": pre_pin}, activation_pin)
    validate_frozen(plan)
    old_now = observe_old(plan)
    if old_now["decision"] != "UNCHANGED_NONTERMINAL_OBSERVATION_ONLY":
        path = ROOT / "preflight" / ("BLOCKED-OLD-" + str(time.time_ns()) + ".json")
        durable(path, old_now, True)
        raise RuntimeError(old_now["decision"])
    if old_fingerprint(old_now) != old_fingerprint(pre["old_observation"]):
        raise RuntimeError("Old evidence changed after manager prelaunch")
    cpu = pre["selected_cpu"]
    if cpu not in os.sched_getaffinity(0):
        raise RuntimeError("Selected CPU unavailable")
    require_room(activation, plan["bounds"]["active_ns"], plan["bounds"]["cleanup_ns"])
    marker = {
        "schema": "support388-N1122-isolated-attempt-start-v1",
        "created_utc": utc(), "holder": 370, "operator": 388,
        "plan": identity(PLAN_PATH), "controller": plan["controller"],
        "activation": activation_pin, "prelaunch": pre_pin, "claim": activation["claim"],
        "maximum_new_attempts": 1, "old_actual_active_seconds": None,
        "old_actual_cleanup_seconds": None, "cost_model": "UNKNOWN_OLD_PLUS_MEASURED_NEW"
    }
    durable(ROOT / "ATTEMPT_STARTED.json", marker, True)
    result = {
        "schema": "support388-N1122-isolated-native-result-v1",
        "status": "RUNNING", "started_utc": utc(), "holder": 370, "operator": 388,
        "plan": marker["plan"], "controller": plan["controller"], "activation": activation_pin,
        "prelaunch": pre_pin, "claim": activation["claim"], "selected": plan["selected"],
        "disposition": plan["disposition"], "stages": [], "native_launch_requests": 0,
        "native_children_observed": 0, "accepted_provider_executions": 0,
        "old_actual_active_seconds": None, "old_actual_cleanup_seconds": None,
        "old_actual_upper_bound_seconds": None, "old_reusable_credit": 0,
        "new_actual_active_seconds": None, "new_actual_cleanup_seconds": None,
        "completed_stage_active_ns": 0, "completed_stage_cleanup_ns": 0,
        "family_cost": "UNKNOWN_OLD_PLUS_MEASURED_NEW", "combined_family_actual_bound": None,
        "automatic_admission": False, "admission_owner": 365
    }
    durable(ROOT / "RESULT.json", result, True)
    previous_handlers = {s: signal.signal(s, interrupted) for s in (signal.SIGINT, signal.SIGTERM)}
    used_active = 0
    used_cleanup = 0
    kept = []
    env = os.environ.copy()
    env.update(plan["environment"])
    try:
        for stage in plan["stages"]:
            if managed_stop_signals():
                result["status"] = "FAILED_MANAGED_STOP_REQUEST"
                break
            available = plan["bounds"]["active_ns"] - used_active
            cleanup_available = plan["bounds"]["cleanup_ns"] - used_cleanup
            cap_ns = min(available, stage["active_cap_ns"])
            if cap_ns <= 0 or cleanup_available <= 0:
                result["status"] = "BLOCKED_EXHAUSTED_NEW_ALLOWANCE"
                break
            validate_frozen(plan, kept)
            verify(activation_pin)
            activation = require_activation(activation_path, plan, {"pin": pre_pin}, activation_pin)
            require_room(activation, cap_ns, cleanup_available)
            if cpu not in os.sched_getaffinity(0):
                raise RuntimeError("Selected CPU changed")
            if any(Path(p).exists() for p in stage["outputs"]):
                raise RuntimeError("Refuse preexisting new target output")
            event = {
                **stage, "status": "LAUNCH_INTENT", "utc_intent": utc(),
                "cap_ns": cap_ns, "cleanup_available_ns": cleanup_available,
                "pid": None, "pgid": None, "selected_cpu": cpu,
                "resources": plan["bounds"], "stdout": None, "stderr": None
            }
            result["stages"].append(event)
            result["native_launch_requests"] += 1
            durable(ROOT / "RESULT.json", result)
            out_path = ROOT / "logs" / (stage["name"] + ".stdout")
            err_path = ROOT / "logs" / (stage["name"] + ".stderr")
            proc = None
            start_ns = None
            active_ns = 0
            reason = None
            error = None
            peak_rss = 0
            samples = 0
            last_group = []
            cleanup = {
                "cleanup_ns": 0, "cleanup_seconds": "0", "exit_code": None,
                "signals": [], "errors": [], "remaining_group": None,
                "remaining_live_group": None, "leader_termination_observed": False,
                "group_vacancy_observed": False
            }
            try:
                with out_path.open("xb") as out, err_path.open("xb") as err:
                    verify(activation_pin)
                    activation = require_activation(activation_path, plan, {"pin": pre_pin}, activation_pin)
                    require_room(activation, cap_ns, cleanup_available)
                    # This final old-file observation occurs before any native child is launched.
                    current_old = observe_old(plan)
                    if current_old["decision"] != "UNCHANGED_NONTERMINAL_OBSERVATION_ONLY":
                        raise RuntimeError(current_old["decision"])
                    if old_fingerprint(current_old) != old_fingerprint(pre["old_observation"]):
                        raise RuntimeError("Old evidence changed immediately before launch")
                    start_ns = time.monotonic_ns()
                    wall_start_ns = time.time_ns()
                    launch_mask = signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGINT, signal.SIGTERM})
                    try:
                        verify(activation_pin)
                        activation = require_activation(activation_path, plan, {"pin": pre_pin}, activation_pin)
                        require_room(activation, cap_ns, cleanup_available)
                        if managed_stop_signals():
                            raise RuntimeError("MANAGED_STOP_REQUEST_BEFORE_LAUNCH")
                        proc = subprocess.Popen(stage["argv"], cwd=stage["cwd"], env=env,
                            stdout=out, stderr=err, start_new_session=True,
                            preexec_fn=lambda: restrict_child(cpu, plan["bounds"]["per_process_address_space_bytes"],
                                ROOT / "events" / (stage["name"] + ".RESOURCES.json")))
                        event.update({
                            "status": "RUNNING", "pid": proc.pid, "pgid": proc.pid,
                            "pgid_binding": "Popen(start_new_session=True)",
                            "start_monotonic_ns": start_ns, "deadline_monotonic_ns": start_ns + cap_ns,
                            "start_unix_ns": wall_start_ns, "deadline_unix_ns": wall_start_ns + cap_ns,
                            "started_utc": utc(),
                            "child_resource_receipt": identity(ROOT / "events" / (stage["name"] + ".RESOURCES.json"))
                        })
                        result["native_children_observed"] += 1
                        # PID/PGID/start/deadline and directory are durable before the first poll/wait.
                        durable(ROOT / "RESULT.json", result)
                        durable(ROOT / "events" / (stage["name"] + ".STARTED.json"), event, True)
                    finally:
                        signal.pthread_sigmask(signal.SIG_SETMASK, launch_mask)
                    last_heartbeat = 0
                    while True:
                        if managed_stop_signals():
                            reason = "MANAGED_STOP_REQUEST"
                            break
                        last_group, rss = group_members(proc.pid)
                        samples += 1
                        peak_rss = max(peak_rss, rss)
                        elapsed = time.monotonic_ns() - start_ns
                        if rss > plan["bounds"]["sampled_group_rss_bytes"]:
                            reason = "SAMPLED_GROUP_RSS_LIMIT"
                        if elapsed > cap_ns:
                            reason = reason or ("REPLAY_LIMIT" if stage["name"] == "default_same_object_replay" else "ACTIVE_LIMIT")
                        code = proc.poll()
                        if reason or code is not None:
                            break
                        if elapsed - last_heartbeat >= NS:
                            durable(ROOT / "HEARTBEAT.json", {
                                "stage": stage["name"], "pid": proc.pid, "pgid": proc.pid,
                                "created_utc": utc(), "current_active_lower_bound_ns": elapsed,
                                "completed_stage_active_ns": used_active,
                                "sampled_group_rss_bytes": rss, "sampled_peak_rss_bytes": peak_rss,
                                "old_charge": None, "new_final_charge": None
                            })
                            last_heartbeat = elapsed
                        time.sleep(min(0.025, max(0.0, (cap_ns - elapsed) / NS)))
            except BaseException:
                error = traceback.format_exc()
            finally:
                if start_ns is not None:
                    active_ns = time.monotonic_ns() - start_ns
                if proc is not None:
                    cleanup_start = time.monotonic_ns()
                    cleanup_mask = signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGINT, signal.SIGTERM})
                    try:
                        cleanup = cleanup_group(proc, cleanup_available, plan["bounds"]["sampled_group_rss_bytes"])
                    except BaseException:
                        cleanup_error = traceback.format_exc()
                        try:
                            os.killpg(proc.pid, signal.SIGKILL)
                        except ProcessLookupError:
                            pass
                        except BaseException:
                            cleanup_error += traceback.format_exc()
                        cleanup.update({"cleanup_ns": time.monotonic_ns() - cleanup_start,
                            "errors": ["CLEANUP_EXCEPTION_UNRECONCILED", cleanup_error]})
                        cleanup["cleanup_seconds"] = seconds(cleanup["cleanup_ns"])
                    finally:
                        try:
                            signal.pthread_sigmask(signal.SIG_SETMASK, cleanup_mask)
                        except BaseException:
                            error = (error or "") + traceback.format_exc()
                for log in (out_path, err_path):
                    if log.exists():
                        try:
                            with log.open("rb") as f:
                                os.fsync(f.fileno())
                        except BaseException:
                            error = (error or "") + traceback.format_exc()
            if managed_stop_signals():
                reason = reason or "MANAGED_STOP_REQUEST"
            used_active += active_ns
            used_cleanup += cleanup["cleanup_ns"]
            violations = post_exit_violations(
                cleanup["exit_code"], reason, error, active_ns, cap_ns, used_active,
                used_cleanup, peak_rss, plan["bounds"], cleanup
            )
            products = []
            for output in stage["outputs"]:
                if Path(output).exists():
                    products.append(identity(output))
            if len(products) != len(stage["outputs"]):
                violations.append("MISSING_OUTPUT")
            try:
                validate_frozen(plan, kept)
            except BaseException:
                violations.append("FROZEN_INPUT_OR_SAME_OBJECT_CHANGED")
                error = (error or "") + traceback.format_exc()
            if stage["name"] in ("strict_compile", "full_imported_audit") and not violations:
                output = out_path.read_text(errors="replace") + "\n" + err_path.read_text(errors="replace")
                ok, details = axiom_gate(output, plan["endpoints"])
                event["axiom_gate"] = details
                if not ok:
                    violations.append("FULL_STANDARD_AXIOM_GATE")
            stage_stop_signals = managed_stop_signals()
            if stage_stop_signals and "MANAGED_STOP_REQUEST" not in violations:
                violations.append("MANAGED_STOP_REQUEST")
            event.update({
                "managed_stop_signals": stage_stop_signals,
                "status": "PASS" if not violations else "FAIL", "finished_utc": utc(),
                "exit_code": cleanup["exit_code"], "limit_reason": reason, "error": error,
                "active_ns": active_ns, "active_seconds": seconds(active_ns),
                "cleanup": cleanup, "sampled_peak_group_rss_bytes": peak_rss,
                "rss_samples": samples, "last_active_group": last_group,
                "violations": violations, "products": products,
                "stdout": identity(out_path) if out_path.exists() else None,
                "stderr": identity(err_path) if err_path.exists() else None
            })
            result.update({
                "completed_stage_active_ns": used_active, "completed_stage_cleanup_ns": used_cleanup,
                "new_actual_active_seconds": seconds(used_active),
                "new_actual_cleanup_seconds": seconds(used_cleanup),
                "status": "RUNNING" if not violations else "FAILED_" + violations[0]
            })
            durable(ROOT / "events" / (stage["name"] + ".RESULT.json"), event, True)
            durable(ROOT / "RESULT.json", result)
            print(json.dumps({"stage": stage["name"], "status": event["status"],
                              "active_seconds": seconds(active_ns), "violations": violations}), flush=True)
            if violations:
                break
            kept.extend(products)
    except BaseException:
        result["status"] = "FAILED_CONTROLLER_OR_PRE_STAGE_EXCEPTION"
        result["controller_error"] = traceback.format_exc()
    finally:
        accounting_mask = signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGINT, signal.SIGTERM})
        try:
            result["finished_utc"] = utc()
            accounted = all(s["status"] in ("PASS", "FAIL") for s in result["stages"])
            resources_reconciled = all(s.get("cleanup", {}).get("group_vacancy_observed") is True
                and s.get("cleanup", {}).get("leader_termination_observed") is True for s in result["stages"])
            result["new_measured_completed_active_seconds"] = seconds(used_active)
            result["new_measured_completed_cleanup_seconds"] = seconds(used_cleanup)
            result["new_all_stages_accounted"] = accounted
            result["new_terminal_resources_reconciled"] = resources_reconciled
            result["new_actual_active_seconds"] = seconds(used_active) if accounted and resources_reconciled else None
            result["new_actual_cleanup_seconds"] = seconds(used_cleanup) if accounted else None
            result["new_actual_upper_bound_seconds"] = None
            result["accepted_provider_executions"] = 0
            result["old_actual_active_seconds"] = None
            result["old_actual_cleanup_seconds"] = None
            result["old_actual_upper_bound_seconds"] = None
            result["combined_family_actual_bound"] = None
            result["products"] = kept
            terminal_stop_signals = managed_stop_signals()
            result["managed_stop_signals"] = terminal_stop_signals
            if terminal_stop_signals:
                result["status"] = "FAILED_MANAGED_STOP_REQUEST"
            elif len(result["stages"]) == 3 and all(s["status"] == "PASS" for s in result["stages"]):
                result["status"] = "THREEPASS_EXACT_SELECTED_TARGET"
            durable(ROOT / "RESULT.json", result)
        finally:
            try:
                for sig, handler in previous_handlers.items():
                    signal.signal(sig, handler)
            finally:
                signal.pthread_sigmask(signal.SIG_SETMASK, accounting_mask)
    print(json.dumps({"status": result["status"], "result": identity(ROOT / "RESULT.json"),
                      "old_charge": None, "new_active_seconds": result["new_actual_active_seconds"]}), flush=True)
    return 0 if result["status"] == "THREEPASS_EXACT_SELECTED_TARGET" else 1

def main():
    if len(sys.argv) == 2 and sys.argv[1] == "preflight":
        return preflight()
    if len(sys.argv) == 3 and sys.argv[1] == "run":
        return run(sys.argv[2])
    raise SystemExit("Disabled preparation. Usage after review: CONTROLLER.py preflight | run EXPLICIT_FINAL_ACTIVATION.json")

if __name__ == "__main__":
    raise SystemExit(main())


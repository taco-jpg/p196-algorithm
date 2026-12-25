#!/usr/bin/env python3
"""Display bounded original failed-target logs; never validate or execute a proof."""
from pathlib import Path
import argparse, hashlib, json, os, re, resource, signal, stat, sys
sys.dont_write_bytecode = True

GATE = "12a5326f29ee58194a72b9a645ca30c71a52eb0be90715d247b8e8db3ce41664"
MASTER_SCHEMA = "e8-native-depth4-partitioned-literal-gate-v1"
MAX_METADATA = 16 * 1024**2
MAX_LOG = 128 * 1024
STAGES = (("build", "strict-build-"), ("replay", "official-same-object-replay-"),
          ("endpoint_audit", "audit-imported-endpoints-"))

def need(value, label):
    if not value:
        raise ValueError(label)

def unique(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "duplicate-json-key")
        result[key] = value
    return result

def reject_constant(value):
    raise ValueError("nonfinite-json-number")

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def metadata(raw):
    return json.loads(raw, object_pairs_hook=unique, parse_constant=reject_constant)

def snapshot(info):
    return (info.st_dev, info.st_ino, info.st_mode, info.st_size, info.st_mtime_ns)

def read_regular(path, cap):
    need(path.is_absolute() and path == path.resolve(strict=True), "aliased-read-path")
    before = path.lstat()
    need(stat.S_ISREG(before.st_mode) and before.st_size <= cap, "bounded-regular-file-required")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as stream:
        need(snapshot(os.fstat(stream.fileno())) == snapshot(before), "read-snapshot-changed")
        raw = stream.read(cap + 1)
        need(len(raw) == before.st_size and len(raw) <= cap, "read-size-changed")
        need(snapshot(os.fstat(stream.fileno())) == snapshot(before), "read-file-changed")
    need(snapshot(path.lstat()) == snapshot(before), "read-path-changed")
    return raw, snapshot(before)

def emit(value):
    print(json.dumps(value, sort_keys=True, ensure_ascii=True), flush=True)

def limits():
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_AS, (256 * 1024**2,) * 2)
    resource.setrlimit(resource.RLIMIT_CPU, (5, 5))
    def timeout(signum, frame):
        raise TimeoutError("diagnostic-time-bound")
    signal.signal(signal.SIGALRM, timeout)
    signal.setitimer(signal.ITIMER_REAL, 10)

def main():
    if not __debug__:
        raise RuntimeError("Python optimization is not permitted")
    limits()
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("root", "plan", "plan-sha256", "command-token"):
        parser.add_argument("--" + name, required=True)
    args = parser.parse_args()
    need(re.fullmatch(r"e8-diagnostic-[0-9a-f]{48}", args.command_token), "command-token-required")
    need(re.fullmatch(r"[0-9a-f]{64}", args.plan_sha256), "plan-digest-required")
    root = Path(args.root).absolute()
    need(root == root.resolve(strict=True) and root.is_dir(), "canonical-job-root-required")
    plan_raw, unused = read_regular(Path(args.plan).absolute(), MAX_METADATA)
    need(digest(plan_raw) == args.plan_sha256, "wrapper-plan-digest")
    plan = metadata(plan_raw)
    need(plan["binding_status"] == "FROZEN_READY", "unbound-wrapper-plan")
    need(plan["repository"] == os.environ.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm",
         "repository-mismatch")
    need(plan["branch"] == os.environ.get("GITHUB_REF_NAME") and
         os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "original-job-context")
    run_id = os.environ.get("GITHUB_RUN_ID", "")
    need(re.fullmatch(r"[1-9][0-9]{0,19}", run_id), "actual-run-id-required")
    cohort = plan["cohort_id"]
    need(isinstance(cohort, str) and re.fullmatch(r"[a-z][a-z0-9_]{0,31}", cohort), "cohort-id")
    proof = plan["proof"]
    need(proof["controller_sha256"] == GATE, "unsupported-controller")
    need(all(isinstance(proof[k], str) and re.fullmatch(r"[0-9a-f]{40}", proof[k])
             for k in ("source_commit", "source_tree")) and
         isinstance(proof["plan_sha256"], str) and re.fullmatch(r"[0-9a-f]{64}", proof["plan_sha256"]),
         "bounded-source-identities")
    order = proof["target_order"]
    need(isinstance(order, list) and 1 <= len(order) <= 239 and len(set(order)) == len(order)
         and all(isinstance(n, str) and len(n) <= 256 and re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", n) for n in order),
         "target-order")
    native_id = "e8-native-depth4-partition-" + cohort + "-" + run_id
    context_raw, unused = read_regular(root / "native_context.json", 64 * 1024)
    context = metadata(context_raw)
    need(context["schema"] == "e8-native-proof-context-v1" and context["execution_mode"] == "native",
         "native-context-schema")
    need(context["native_run_id"] == native_id and context["controller_sha256"] == GATE,
         "native-context-identity")
    need(context["source_commit"] == proof["source_commit"] and
         context["source_tree"] == proof["source_tree"] and
         context["source_plan_sha256"] == proof["plan_sha256"], "native-source-identity")
    history = root / "history"
    need(context["native_history_root"] == str(history), "history-root")
    gate = history / native_id
    master_path = gate / "execution.json"
    raw, master_snapshot = read_regular(master_path, MAX_METADATA)
    master = metadata(raw)
    need(master["schema"] == MASTER_SCHEMA and master["execution_mode"] == "native",
         "master-schema")
    need(master["native_run_id"] == native_id and master["native_history_root"] == str(history),
         "master-run-identity")
    need(master["native_context_sha256"] == digest(context_raw) and master["native_context"] == context,
         "master-context-binding")
    need(master["source_commit"] == proof["source_commit"] and
         master["source_tree"] == proof["source_tree"] and
         master["source_plan_sha256"] == proof["plan_sha256"], "master-source-binding")
    need(master["status"] in ("failed", "running", "starting"), "failure-display-only")
    targets = master["targets"]
    need(isinstance(targets, dict) and list(targets) == order[:len(targets)], "original-target-prefix")
    pending = [(i, n, targets[n]) for i, n in enumerate(order[:len(targets)])
               if targets[n].get("status") != "passed"]
    need(len(pending) <= 1, "unexpected-multiple-unfinished-targets")
    emit({"diagnostic": "ORIGINAL_FAILURE_LOG_DISPLAY_ONLY_NO_ACCEPTANCE",
          "native_run_id": native_id, "source_commit": proof["source_commit"],
          "source_plan_sha256": proof["plan_sha256"], "master_sha256": digest(raw),
          "master_bytes": len(raw), "master_status": master["status"],
          "unfinished_targets": len(pending)})
    displayed = 0
    for index, name, target in pending:
        need(isinstance(target["source_sha256"], str) and
             re.fullmatch(r"[0-9a-f]{64}", target["source_sha256"]), "bounded-target-source-digest")
        need(target["module"] == name and target["source_sha256"] ==
             master["new_source_bindings"][name]["sha256"], "target-source-binding")
        for key, prefix in STAGES:
            if key not in target:
                continue
            action = target[key]
            stage = prefix + str(index)
            need(action in master["actions"] and action["name"] == stage, "original-stage-binding")
            need(action["status"] in ("passed", "failed") and type(action["exit_code"]) is int and
                 -255 <= action["exit_code"] <= 255, "bounded-original-action-status")
            if action["status"] == "passed":
                continue
            path = gate / (stage + ".log")
            need(action["log"] == str(path), "exact-stage-log-path")
            need(re.fullmatch(r"[0-9a-f]{64}", action["log_sha256"]), "recorded-log-digest")
            need(path == path.resolve(strict=True), "aliased-log")
            info = path.lstat()
            need(stat.S_ISREG(info.st_mode), "regular-log-required")
            header = {"module": name, "source_sha256": target["source_sha256"],
                      "stage": stage, "exit_code": action["exit_code"],
                      "stage_status": action["status"], "recorded_log_sha256": action["log_sha256"],
                      "observed_log_bytes": info.st_size}
            for metric in ("wall_timeout", "seconds", "cpu_user_seconds", "cpu_system_seconds",
                           "cpu_limit_seconds", "wall_limit_seconds"):
                value = action[metric]
                need(type(value) is bool if metric == "wall_timeout" else
                     type(value) in (int, float) and 0 <= value <= 18000, "stage-metric-type-or-bound")
                header[metric] = value
            if info.st_size > MAX_LOG:
                emit(dict(header, display="OMITTED_SIZE_BOUND_ORIGINAL_ARCHIVE_REMAINS_AUTHORITATIVE",
                          actual_log_digest_checked=False))
                continue
            log, unused = read_regular(path, MAX_LOG)
            need(digest(log) == action["log_sha256"], "original-log-digest-mismatch")
            emit(dict(header, display="EXACT_COMPLETE_ORIGINAL_LOG_BYTES",
                      actual_log_digest_checked=True, displayed_bytes=len(log)))
            token = args.command_token
            need(("::" + token + "::").encode() not in log, "command-token-collision")
            sys.stdout.write("::stop-commands::" + token + "\n"); sys.stdout.flush()
            try:
                sys.stdout.buffer.write(log)
                sys.stdout.buffer.flush()
            finally:
                sys.stdout.write("\n::" + token + "::\n"); sys.stdout.flush()
            emit({"stage": stage, "display": "END_ORIGINAL_LOG", "bytes": len(log)})
            displayed += 1
    need(snapshot(master_path.lstat()) == master_snapshot, "master-changed-during-display")
    emit({"diagnostic": "DISPLAY_COMPLETE", "logs_displayed": displayed,
          "maximum_log_count": 3, "maximum_bytes_per_log": MAX_LOG,
          "acceptance_validated": False, "original_evidence_modified": False})

if __name__ == "__main__":
    try:
        main()
    except BaseException as error:
        emit({"diagnostic": "UNAVAILABLE_OR_REFUSED_NO_EVIDENCE_CHANGED",
              "error_type": type(error).__name__, "acceptance_validated": False})
        raise SystemExit(1)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)

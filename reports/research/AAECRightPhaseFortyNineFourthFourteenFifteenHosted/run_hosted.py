#!/usr/bin/env python3
"""Bound one canonical changed-source gate; never publish or edit verification policy."""
import hashlib
import json
import os
from pathlib import Path
import resource
import shutil
import signal
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[3]
PACKAGE = ROOT / "reports/research/AAECRightPhaseFortyNineFourthFourteenFifteenHosted"
MANIFEST = PACKAGE / "input_manifest.json"
WORKFLOW = ROOT / ".github/workflows/research-aaec-right-phase-forty-nine-fourth-fourteen-fifteen.yml"
OUT = Path(os.environ["RUNNER_TEMP"]) / "aaec-right-phase-forty-nine-fourth-fourteen-fifteen" / (
    "run_" + os.environ["GITHUB_RUN_ID"] + "_attempt_" + os.environ["GITHUB_RUN_ATTEMPT"])
MEMORY = 8 * 1024**3
SECONDS = 1200
FLOOR = 180 * 1024**2
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
MODULES = ["P196.UniformCapGluing.RightPhaseFiftyFourPrefix2699Cut","P196.UniformCapGluing.RightPhaseFiftySevenThirdSevenCarry","P196.UniformCapGluing.RightPhaseFortyNineFourthEightFifthTwo","P196.UniformCapGluing.RightPhaseFortyNineFourthFifteenCut","P196.UniformCapGluing.RightPhaseFortyNineFourthFourteenCut","P196.UniformCapGluing.RightPhaseFortyNineFourthFourteenEightPredecessor","P196.UniformCapGluing.RightPhaseFortyNineFourthFourteenFifth","P196.UniformCapGluing.RightPhaseFortyNineFourthFourteenFifthEightCut","P196.UniformCapGluing.RightPhaseFortyNineFourthFourteenFifthEightStrip","P196.UniformCapGluing.RightPhaseFortyNineFourthFourteenFifthNineCut","P196.UniformCapGluing.RightPhaseFortyNineFourthFourteenSixthNineCut","P196.UniformCapGluing.RightPhaseFortyNineFourthLateCarryOptions"]
PROJECT = "UniformCapRightPhaseFortyNineFourthFourteenFifteen"
BRANCH = "research/aaec-right-phase-forty-nine-fourth-fourteen-fifteen-native-01"

def digest(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def command(argv, cwd=ROOT):
    return subprocess.check_output(argv, cwd=cwd, text=True).strip()

def write_json(name, value):
    path = OUT / name
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_name(path.name + ".tmp")
    temp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    os.replace(temp, path)

def pin(path, row):
    require(path.is_file() and not path.is_symlink(), "Missing regular pinned file: " + str(path))
    require(digest(path) == row["sha256"], "Pinned bytes changed: " + str(path))
    require(path.stat().st_size == row["bytes"], "Pinned size changed: " + str(path))

def inputs():
    raw = MANIFEST.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == os.environ["EXPECTED_MANIFEST_SHA256"],
            "Manifest does not match workflow pin")
    m = json.loads(raw)
    require(m["schema"] == "p196-right-phase-forty-nine-fourth-fourteen-fifteen-hosted-v1", "Manifest schema")
    require(m["modules"] == MODULES and m["project"] == PROJECT and m["branch"] == BRANCH, "Scope drift")
    require(m["resources"] == {"one_cpu": True, "address_space_bytes": MEMORY,
            "cpu_seconds": SECONDS, "invocation_wall_seconds": SECONDS,
            "prelaunch_free_bytes": FLOOR}, "Resource drift")
    require(digest(__file__) == os.environ["EXPECTED_HELPER_SHA256"] == m["helper_sha256"],
            "Supervisor pin changed")
    yaml = WORKFLOW.read_text()
    for value, token in [(os.environ["EXPECTED_MANIFEST_SHA256"], "@MANIFEST_SHA256@"),
                         (os.environ["EXPECTED_HELPER_SHA256"], "@HELPER_SHA256@")]:
        require(yaml.count(value) == 1, "Workflow control pin must occur once")
        yaml = yaml.replace(value, token)
    require(hashlib.sha256(yaml.encode()).hexdigest() == m["workflow_template_sha256"],
            "Workflow template changed")
    for rel, row in {**m["baseline_files"], **m["payload_files"]}.items():
        pin(ROOT / rel, row)
    require(command(["git", "rev-parse", "HEAD"]) == os.environ["GITHUB_SHA"], "Checkout/head mismatch")
    require(os.environ["GITHUB_REF_NAME"] == BRANCH and os.environ["GITHUB_EVENT_NAME"] == "push",
            "Wrong activation event or branch")
    require(command(["git", "status", "--porcelain", "--untracked-files=no", "--",
                     "lean", "tools", ".github"]) == "", "Protected working tree changed")
    return m

def floor():
    observed = {str(p): shutil.disk_usage(p).free for p in (ROOT, OUT.parent)}
    require(all(v >= FLOOR for v in observed.values()), "Insufficient existing disk headroom")
    return observed

def catalog_outputs():
    sys.path.insert(0, str(ROOT / "tools"))
    from research_catalog import OUTPUTS
    return [str(x) for x in OUTPUTS]

def working_tree_catalog_only():
    allowed = set(catalog_outputs())
    changed = set(command(["git", "diff", "--name-only"]).splitlines())
    added = set(command(["git", "ls-files", "--others", "--exclude-standard"]).splitlines())
    require((changed | added) <= allowed, "Unexpected working tree output: " + repr(sorted((changed | added) - allowed)))

def runtime_identity():
    compiler = Path(command(["elan", "which", "lean"], ROOT / "lean")).resolve()
    lake = Path(command(["elan", "which", "lake"], ROOT / "lean")).resolve()
    checker = ROOT / "lean/.lake/lean4checker"
    require(command(["git", "rev-parse", "HEAD"], checker) == CHECKER_COMMIT, "Official checker commit")
    require(command(["git", "status", "--porcelain", "--untracked-files=no"], checker) == "",
            "Official checker tracked sources changed")
    files = command(["git", "ls-files"], checker).splitlines()
    tracked = {rel: digest(checker / rel) for rel in files if (checker / rel).is_file()}
    binary = checker / ".lake/build/bin/lean4checker"
    ledger_path = ROOT / "lean/.lake/kernel-replay-ok.json"
    ledger_entries = {module: None for module in MODULES}
    if ledger_path.is_file():
        try:
            ledger_data = json.loads(ledger_path.read_bytes())
            ledger_entries = {module: ledger_data.get(module) for module in MODULES}
        except (OSError, ValueError, AttributeError):
            pass
    return {"kernel_replay_ledger_sha256": digest(ledger_path) if ledger_path.is_file() else None,
            "selected_ledger_entries": ledger_entries,
            "compiler_path": str(compiler), "compiler_sha256": digest(compiler),
            "lake_path": str(lake), "lake_sha256": digest(lake),
            "checker_commit": CHECKER_COMMIT, "checker_tracked_files": tracked,
            "checker_binary_path": str(binary),
            "checker_binary_sha256": digest(binary) if binary.is_file() else None}

def preflight(m):
    require(not OUT.exists(), "Fresh output directory already exists")
    OUT.mkdir(parents=True)
    require(command(["git", "status", "--porcelain", "--untracked-files=all"]) == "", "Input checkout is not clean")
    subprocess.run(["git", "merge-base", "--is-ancestor", m["baseline_commit"], "HEAD"], cwd=ROOT, check=True)
    expected = set(m["payload_files"]) | {
        str(MANIFEST.relative_to(ROOT)), str(WORKFLOW.relative_to(ROOT))}
    delta = command(["git", "diff", "--name-status", "--no-renames", m["baseline_commit"], "HEAD"]).splitlines()
    observed = {}
    for line in delta:
        fields = line.split("\t")
        require(len(fields) == 2 and fields[0] == "A", "Only the reviewed additions may differ from baseline")
        observed[fields[1]] = fields[0]
    require(set(observed) == expected, "Input addition inventory differs")
    registry = json.loads((ROOT / m["registry_path"]).read_bytes())
    require(set(registry) == {PROJECT}, "Registry project mismatch")
    entry = registry[PROJECT]
    require(entry["modules"] == MODULES and entry["roots"] == MODULES, "Registry widens build selection")
    require(entry["endpoints"] == m["endpoints"], "Registry endpoints differ")
    require(entry["endpoint_modules"] == m["endpoint_modules"]
            and set(m["endpoint_modules"]) == set(m["endpoints"])
            and set(m["endpoint_modules"].values()) == set(MODULES), "Endpoint owner mismatch")
    current = json.loads((ROOT / "lean/registry.json").read_bytes())
    require(sorted(current["allowed_axioms"]) == m["allowed_axioms"], "Axiom policy changed")
    actual_runtime = runtime_identity()
    require(actual_runtime["compiler_sha256"] == m["compiler_binary_sha256"], "Official compiler binary changed")
    ledger = ROOT / "lean/.lake/kernel-replay-ok.json"
    if ledger.is_file():
        shutil.copyfile(ledger, OUT / "kernel-replay-ok.before.json")
    for rel in sorted(expected):
        target = OUT / "input" / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / rel, target)
    write_json("SOURCE_PREFLIGHT.json", {"status": "PASS", "input_commit": os.environ["GITHUB_SHA"],
        "baseline_commit": m["baseline_commit"], "input_paths": sorted(expected),
        "manifest_sha256": digest(MANIFEST), "helper_sha256": digest(__file__),
        "workflow_sha256": digest(WORKFLOW), "runtime": actual_runtime,
        "free_bytes": floor(), "actual_build_started": False,
        "cache_matched_key": os.environ.get("AAEC_CACHE_MATCHED_KEY", "")})

def process_group_sample(group):
    ticks = os.sysconf("SC_CLK_TCK")
    page = os.sysconf("SC_PAGE_SIZE")
    live = []
    for item in Path("/proc").iterdir():
        if not item.name.isdigit():
            continue
        try:
            raw = (item / "stat").read_text()
            fields = raw[raw.rfind(")") + 2:].split()
            if int(fields[2]) != group:
                continue
            pid = int(item.name)
            argv = (item / "cmdline").read_bytes().split(b"\0")
            live.append({"pid": pid, "start_ticks": int(fields[19]),
                "cpu_seconds_including_reaped_children": sum(int(fields[j]) for j in (11,12,13,14)) / ticks,
                "rss_bytes": max(0, int(fields[21])) * page,
                "affinity": sorted(os.sched_getaffinity(pid)),
                "argv": [x.decode(errors="replace") for x in argv if x]})
        except (FileNotFoundError, ProcessLookupError, PermissionError, ValueError, IndexError):
            continue
    return live

def bounded(label, argv, env=None):
    work = OUT / label
    work.mkdir(parents=True, exist_ok=False)
    cpu = min(os.sched_getaffinity(0))
    free = floor()
    def limits():
        resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))
        resource.setrlimit(resource.RLIMIT_CPU, (SECONDS, SECONDS))
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        os.sched_setaffinity(0, {cpu})
    start = time.monotonic()
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    child = None
    trigger = None
    seen = {}
    peak_rss = 0
    peak_cpu = 0.0
    write_json(label + "/START.json", {"status": "RUNNING", "argv": argv, "cwd": str(ROOT),
        "resources": {"affinity": [cpu], "address_space_bytes_per_process": MEMORY,
                      "cpu_seconds": SECONDS, "whole_invocation_wall_seconds": SECONDS},
        "free_bytes": free})
    try:
        with (work / "stdout.log").open("xb") as out, (work / "stderr.log").open("xb") as err:
            child = subprocess.Popen(argv, cwd=ROOT, env=env, stdout=out, stderr=err,
                                     preexec_fn=limits, start_new_session=True)
            write_json(label + "/CHILD.json", {"pid": child.pid, "process_group": child.pid})
            while child.poll() is None:
                live = process_group_sample(child.pid)
                rss = sum(x["rss_bytes"] for x in live)
                elapsed_cpu = sum(x["cpu_seconds_including_reaped_children"] for x in live)
                peak_rss = max(peak_rss, rss)
                peak_cpu = max(peak_cpu, elapsed_cpu)
                for row in live:
                    key = str(row["pid"]) + ":" + str(row["start_ticks"]) + ":" + repr(row["argv"])
                    seen[key] = row
                if any(x["affinity"] != [cpu] for x in live):
                    trigger = "CHILD_AFFINITY_CHANGED"
                if rss > MEMORY:
                    trigger = "OBSERVED_PROCESS_GROUP_RSS_LIMIT"
                if elapsed_cpu >= SECONDS:
                    trigger = "OBSERVED_PROCESS_GROUP_CPU_LIMIT"
                if time.monotonic() - start >= SECONDS:
                    trigger = "WHOLE_INVOCATION_WALL_LIMIT"
                if shutil.disk_usage(ROOT).free < FLOOR or shutil.disk_usage(OUT).free < FLOOR:
                    trigger = "EXISTING_DISK_HEADROOM_GUARD"
                if trigger is not None:
                    try:
                        os.killpg(child.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    break
                time.sleep(0.10)
            rc = child.wait()
            remaining = process_group_sample(child.pid)
            if remaining:
                trigger = trigger or "CHILDREN_REMAINED_AFTER_VERIFIER_EXIT"
                try:
                    os.killpg(child.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
    except BaseException as exc:
        if child is not None and child.poll() is None:
            try:
                os.killpg(child.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            child.wait()
        write_json(label + "/CONTROLLER_EXCEPTION.json", {
            "error": str(exc), "native_returncode": child.returncode if child is not None else None,
            "wall_seconds": time.monotonic() - start})
        raise
    elapsed = time.monotonic() - start
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    cpu_used = (after.ru_utime + after.ru_stime) - (before.ru_utime + before.ru_stime)
    if elapsed > SECONDS:
        trigger = trigger or "WHOLE_INVOCATION_WALL_LIMIT"
    if cpu_used > SECONDS:
        trigger = trigger or "REAPED_CHILD_CPU_LIMIT"
    receipt = {"status": "PASS" if rc == 0 and trigger is None else "FAILED_OR_INCOMPLETE",
        "native_returncode": rc, "wall_seconds": elapsed, "reaped_child_cpu_seconds": cpu_used,
        "watchdog_trigger": trigger, "peak_observed_process_group_rss_bytes": peak_rss,
        "peak_observed_process_group_cpu_seconds": peak_cpu, "observed_processes": list(seen.values()),
        "sampling_complete": False, "stdout_sha256": digest(work / "stdout.log"),
        "stderr_sha256": digest(work / "stderr.log")}
    write_json(label + "/receipt.json", receipt)
    print(json.dumps({"record": label + "/receipt.json", "status": receipt["status"],
                      "native_returncode": rc, "wall_seconds": elapsed,
                      "watchdog_trigger": trigger}), flush=True)
    return receipt

def metadata(m):
    require(json.loads((OUT / "SOURCE_PREFLIGHT.json").read_bytes())["status"] == "PASS", "Preflight missing")
    existing = ROOT / ".github/workflows/verify.yml"
    lines = existing.read_text().splitlines()
    starts = [i for i, line in enumerate(lines) if line.strip() == "python3 - <<'PY'"]
    require(len(starts) == 1, "Authoritative history-fetch block changed")
    start = starts[0]
    indent = len(lines[start]) - len(lines[start].lstrip())
    end = next(i for i in range(start + 1, len(lines)) if lines[i].strip() == "PY")
    script = "\n".join(line[indent:] for line in lines[start+1:end]) + "\n"
    history = OUT / "historical_snapshot_fetch.py"
    history.write_text(script)
    plan = [
        ("history_fetch", ["python3", "-B", str(history)]),
        ("metadata_01_tests", ["python3", "-B", "-m", "unittest", "discover", "-s", "tools", "-p", "test_*.py"]),
        ("metadata_02_catalog_write", ["python3", "-B", "tools/research_catalog.py", "--write"]),
        ("metadata_03_catalog_check", ["python3", "-B", "tools/research_catalog.py", "--check"]),
        ("metadata_04_references", ["python3", "-B", "tools/check_references.py", "--check"]),
        ("metadata_05_checkpoints", ["python3", "-B", "tools/audit_checkpoints.py", "--check"]),
        ("metadata_06_preservation", ["python3", "-B", "tools/audit_preservation.py", "--check"]),
        ("metadata_07_alert", ["python3", "-B", "calculation/new_structures/U44/test_alert_check.py"]),
    ]
    steps = []
    write_json("METADATA_PLAN.json", {"commands": plan, "historical_fetch_sha256": digest(history),
               "authoritative_workflow_sha256": digest(existing)})
    for label, argv in plan:
        inputs()
        receipt = bounded(label, argv, dict(os.environ, PYTHONDONTWRITEBYTECODE="1"))
        steps.append({"label": label, "status": receipt["status"], "native_returncode": receipt["native_returncode"]})
        write_json("METADATA_RECEIPT.json", {"status": "INCOMPLETE", "steps": steps})
        if receipt["status"] != "PASS":
            write_json("METADATA_RECEIPT.json", {"status": "FAILED_OR_INCOMPLETE", "steps": steps})
            return 1
    inputs()
    working_tree_catalog_only()
    generated = {}
    for rel in catalog_outputs():
        path = ROOT / rel
        if path.is_file():
            target = OUT / "generated_catalog" / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, target)
            generated[rel] = {"sha256": digest(path), "bytes": path.stat().st_size}
    write_json("GENERATED_CATALOG.json", {"files": generated})
    write_json("METADATA_RECEIPT.json", {"status": "PASS", "steps": steps})
    return 0

def verify(m):
    require(json.loads((OUT / "METADATA_RECEIPT.json").read_bytes())["status"] == "PASS", "Metadata incomplete")
    working_tree_catalog_only()
    catalog = json.loads((OUT / "GENERATED_CATALOG.json").read_bytes())["files"]
    for rel, row in catalog.items():
        pin(ROOT / rel, row)
    runtime_before = runtime_identity()
    require(runtime_before["compiler_sha256"] == m["compiler_binary_sha256"], "Compiler changed")
    write_json("RUNTIME_BEFORE.json", runtime_before)
    env = dict(os.environ)
    env.pop("LEAN4CHECKER", None)
    env.pop("LEAN_PATH", None)
    env.update(LEAN_NUM_THREADS="1", KERNEL_REPLAY_JOBS="1",
               KERNEL_REPLAY_BATCH_SIZE="1", KERNEL_REPLAY_BUDGET_MIN="20",
               PYTHONDONTWRITEBYTECODE="1", ELAN_TOOLCHAIN=m["toolchain"])
    report_path = OUT / "verification_report.json"
    argv = ["python3", "-B", "tools/verify.py", "--changed", m["baseline_commit"],
            "--report-json", str(report_path)]
    native = bounded("canonical_verify", argv, env)
    inputs()
    working_tree_catalog_only()
    for rel, row in catalog.items():
        pin(ROOT / rel, row)
    runtime_after = runtime_identity()
    write_json("RUNTIME_AFTER.json", runtime_after)
    require(runtime_before["compiler_sha256"] == runtime_after["compiler_sha256"], "Compiler identity changed")
    require(runtime_before["checker_tracked_files"] == runtime_after["checker_tracked_files"],
            "Official checker source changed during invocation")
    try:
        report = json.loads(report_path.read_bytes()) if report_path.exists() else {}
    except (OSError, ValueError) as exc:
        report = {}
        write_json("REPORT_PARSE_FAILURE.json", {"error": str(exc), "raw_report_preserved": report_path.exists()})
    phases = report.get("phases", {})
    replay = phases.get("kernel_replay", {})
    audit = report.get("endpoint_audits", {}).get(PROJECT, {})
    axioms = audit.get("observed_axioms", {})
    checks = {
        "native_command_and_resources": native["status"] == "PASS",
        "canonical_pass": report.get("status") == "passed" and not report.get("errors"),
        "changed_mode": report.get("mode") == "changed" and report.get("base") == m["baseline_commit"],
        "exact_input_head": report.get("source_commit") == os.environ["GITHUB_SHA"],
        "twelve_selected_modules": report.get("requested_build_modules") == sorted(MODULES),
        "one_selected_project": report.get("requested_audit_projects") == [PROJECT],
        "exact_new_sources": set(m["source_sha256"]) == set(MODULES) and all(
            report.get("source_modules_sha256", {}).get(module) == m["source_sha256"][module]
            for module in MODULES),
        "toolchain": report.get("toolchain") == m["toolchain"],
        "unchanged_verifier": report.get("verification_script_sha256") == m["baseline_files"]["tools/verify.py"]["sha256"],
        "unchanged_parser": report.get("verification_support_sha256", {}).get("lean_source.py") ==
                            m["baseline_files"]["tools/lean_source.py"]["sha256"],
        "all_canonical_phases": all(phases.get(x, {}).get("status") == "passed"
                                   for x in ("rules", "build", "kernel_replay", "axioms")),
        "all_build_selections": phases.get("build", {}).get("selected_module_count") == len(MODULES),
        "all_fresh_official_replays": replay.get("module_count") == len(MODULES) and replay.get("incomplete_count") == 0
            and replay.get("requested_replay_count") == len(MODULES) and replay.get("accepted_unchanged_count") == 0,
        "endpoint_scope": audit.get("requested") == m["endpoints"] and set(axioms) == set(m["endpoints"])
            and phases.get("axioms", {}).get("endpoint_entries_checked") == len(m["endpoints"]),
        "allowed_axioms": report.get("allowed_axioms") == m["allowed_axioms"]
            and all(set(v) <= set(m["allowed_axioms"]) for v in axioms.values()),
    }
    module_bindings = {}
    for module in MODULES:
        object_base = ROOT / "lean/.lake/build/lib/lean" / module.replace(".", "/")
        obj = Path(str(object_base) + ".olean")
        trace = Path(str(object_base) + ".trace")
        key = hashlib.sha256(m["toolchain"].encode())
        if obj.is_file():
            key.update(obj.read_bytes())
            if trace.is_file():
                key.update(trace.read_bytes())
        module_bindings[module] = {
            "source_sha256": m["source_sha256"][module],
            "object_sha256": digest(obj) if obj.is_file() else None,
            "trace_sha256": digest(trace) if trace.is_file() else None,
            "replay_key": key.hexdigest() if obj.is_file() else None,
            "exported_replay_key_matches": obj.is_file() and
                replay.get("accepted_module_keys", {}).get(module) == key.hexdigest(),
            "endpoint_axioms": {e: axioms[e] for e in m["endpoints"]
                if m["endpoint_modules"][e] == module and e in axioms}}
    checks["same_exported_replay_keys"] = all(
        row["exported_replay_key_matches"] for row in module_bindings.values())
    accepted = all(checks.values())
    stdout = (OUT / "canonical_verify/stdout.log").read_text(errors="replace")
    if replay.get("requested_replay_count") == len(MODULES):
        checker_mode = ("official_interpreter" if "using the interpreter (lean --run)" in stdout
                        else "official_compiled_binary")
    elif replay.get("accepted_unchanged_count") == len(MODULES):
        checker_mode = "canonical_unchanged_accepted_key"
    else:
        checker_mode = "not_established"
    binding = {"status": "PASS" if accepted else "FAILED_OR_INCOMPLETE",
        "scope": "Twelve selected canonical modules; imported cache fills receive zero new mathematical credit",
        "input_commit": os.environ["GITHUB_SHA"], "baseline_commit": m["baseline_commit"],
        "modules": MODULES, "module_bindings": module_bindings,
        "fresh_replays": replay.get("requested_replay_count"),
        "accepted_unchanged_replays": replay.get("accepted_unchanged_count"),
        "endpoint_axioms": axioms, "checks": checks,
        "raw_report_sha256": digest(report_path) if report_path.exists() else None,
        "native_receipt_sha256": digest(OUT / "canonical_verify/receipt.json"),
        "checker_mode": checker_mode,
        "checker_commit": runtime_after["checker_commit"],
        "checker_binary_sha256": runtime_after["checker_binary_sha256"],
        "compiler_sha256": runtime_after["compiler_sha256"],
        "canonical_whole_repository_claim": False, "reverse646_restarted": False}
    write_json("ACCEPTANCE_BINDING.json", binding)
    print(json.dumps({"record": "ACCEPTANCE_BINDING.json", "value": binding}, sort_keys=True), flush=True)
    return 0 if accepted else 1

def finalize():
    OUT.mkdir(parents=True, exist_ok=True)
    final_integrity = True
    try:
        inputs()
    except BaseException as exc:
        final_integrity = False
        write_json("FINAL_INTEGRITY_FAILURE.json", {"error": str(exc),
            "raw_evidence_exported": True, "no_acceptance_inferred": True})
    exports = {}
    for module in MODULES:
        base = ROOT / "lean/.lake/build/lib/lean" / module.replace(".", "/")
        for suffix in (".olean", ".ilean", ".trace"):
            path = Path(str(base) + suffix)
            if path.is_file():
                destination = OUT / "native_output" / (module.rsplit(".", 1)[1] + suffix)
                destination.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(path, destination)
                exports[str(destination.relative_to(OUT))] = {
                    "sha256": digest(destination), "bytes": destination.stat().st_size}
    ledger = ROOT / "lean/.lake/kernel-replay-ok.json"
    if ledger.is_file():
        shutil.copyfile(ledger, OUT / "kernel-replay-ok.after.json")
    accepted = False
    binding = {}
    if (OUT / "ACCEPTANCE_BINDING.json").is_file():
        try:
            binding = json.loads((OUT / "ACCEPTANCE_BINDING.json").read_bytes())
        except (OSError, ValueError) as exc:
            write_json("BINDING_PARSE_FAILURE.json", {"error": str(exc), "raw_binding_preserved": True})
    final_checks = {
        "all_control_and_source_pins_unchanged": final_integrity,
        "accepted_binding": binding.get("status") == "PASS",
        "exported_objects_match": all(
            exports.get("native_output/" + module.rsplit(".", 1)[1] + ".olean", {}).get("sha256")
                == binding.get("module_bindings", {}).get(module, {}).get("object_sha256")
                and bool(binding.get("module_bindings", {}).get(module, {}).get("object_sha256"))
            for module in MODULES),
        "exported_traces_match": all(
            exports.get("native_output/" + module.rsplit(".", 1)[1] + ".trace", {}).get("sha256")
                == binding.get("module_bindings", {}).get(module, {}).get("trace_sha256")
            for module in MODULES),
        "raw_report_unchanged": (OUT / "verification_report.json").is_file() and
            digest(OUT / "verification_report.json") == binding.get("raw_report_sha256"),
        "native_receipt_unchanged": (OUT / "canonical_verify/receipt.json").is_file() and
            digest(OUT / "canonical_verify/receipt.json") == binding.get("native_receipt_sha256"),
    }
    accepted = all(final_checks.values())
    write_json("OUTPUT_STATUS.json", {"status": "ACCEPTED_BY_BOUND_CANONICAL_GATE" if accepted else
        "UNACCEPTED_OR_INCOMPLETE", "files": exports, "final_checks": final_checks,
        "scope": "An exported object alone is not acceptance; no reverse646 state is used.",
        "log_scope": "Raw canonical-verifier stdout/stderr; its unchanged internal diagnostic truncation remains."})
    for name in ("SOURCE_PREFLIGHT.json", "METADATA_RECEIPT.json", "canonical_verify/receipt.json",
                 "ACCEPTANCE_BINDING.json", "OUTPUT_STATUS.json"):
        path = OUT / name
        if path.is_file():
            try:
                value = json.loads(path.read_bytes())
            except (OSError, ValueError) as exc:
                print(json.dumps({"record": name, "sha256": digest(path),
                                  "parse_error": str(exc), "raw_file_preserved": True}), flush=True)
                continue
            if "observed_processes" in value:
                value["observed_process_count"] = len(value.pop("observed_processes"))
            if "runtime" in value:
                value["runtime"].pop("checker_tracked_files", None)
            print(json.dumps({"record": name, "sha256": digest(path), "value": value}, sort_keys=True), flush=True)
        else:
            print(json.dumps({"record": name, "observed": False}), flush=True)
    for path in sorted(OUT.rglob("*.log")):
        raw = path.read_bytes()
        print(json.dumps({"log": str(path.relative_to(OUT)), "sha256": digest(path),
                          "bytes": len(raw), "tail": raw[-12000:].decode(errors="replace")}), flush=True)
    index = {str(p.relative_to(OUT)): {"sha256": digest(p), "bytes": p.stat().st_size}
             for p in sorted(OUT.rglob("*")) if p.is_file() and p.name != "ARTIFACT_INDEX.json"}
    write_json("ARTIFACT_INDEX.json", {"input_commit": os.environ["GITHUB_SHA"], "files": index})
    print(json.dumps({"artifact_index_sha256": digest(OUT / "ARTIFACT_INDEX.json"),
                      "file_count": len(index), "output_directory": str(OUT)}), flush=True)
    return 0 if final_integrity else 1

if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) == 2 else ""
    require(mode in ("preflight", "metadata", "verify", "finalize"), "Expected one lifecycle phase")
    try:
        if mode == "finalize":
            result = finalize()
        else:
            manifest = inputs()
            if mode == "preflight":
                preflight(manifest)
                result = 0
            elif mode == "metadata":
                result = metadata(manifest)
            else:
                result = verify(manifest)
    except BaseException as exc:
        if OUT.exists():
            write_json("CONTROLLER_FAILURE_" + mode + ".json", {"status": "FAILED_OR_INCOMPLETE",
                       "phase": mode, "error": str(exc), "no_acceptance_inferred": True})
        print(json.dumps({"controller_phase": mode, "error": str(exc)}), flush=True)
        raise
    sys.exit(result)

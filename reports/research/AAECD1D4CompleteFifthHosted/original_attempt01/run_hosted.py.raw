#!/usr/bin/env python3
"""Bound one canonical changed-source gate; never publish or edit verification policy."""
import base64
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
PACKAGE = ROOT / "reports/research/AAECD1D4CompleteFifthHosted"
MANIFEST = PACKAGE / "input_manifest.json"
WORKFLOW = ROOT / ".github/workflows/research-aaec-d1-d4-complete-fifth.yml"
OUT = Path(os.environ["RUNNER_TEMP"]) / "aaec-d1-d4-complete-fifth" / (
    "run_" + os.environ["GITHUB_RUN_ID"] + "_attempt_" + os.environ["GITHUB_RUN_ATTEMPT"])
MEMORY = 8 * 1024**3
SECONDS = 1200
FLOOR = 180 * 1024**2
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
MODULES = ["P196.UniformCapGluing.RightPhaseSeventySixPrefix148Cut","P196.UniformCapGluing.RightPhaseSeventyOnePrefix101217Zero71","P196.UniformCapGluing.RightPhaseEightyHead8SecondCut","P196.UniformCapGluing.RightPhaseSeventySixPrefix145To147Carries","P196.UniformCapGluing.RightPhaseEightyPrefix812ThirdSelection","P196.UniformCapGluing.RightPhaseSeventySixPrefix146ThirdSelection","P196.UniformCapGluing.RightPhaseSeventySixPrefix147One77","P196.UniformCapGluing.RightPhaseSeventyOnePrefix101217FourthOneOptions","P196.UniformCapGluing.RightPhaseSeventySixPrefix147UpperThirdCarries","P196.UniformCapGluing.RightPhaseSeventyOnePrefix101217FourthOneOneRefinement","P196.UniformCapGluing.AlignedOneZeroShiftedNineBarrier","P196.UniformCapGluing.RightPhaseSeventyThreePrefix48121014ZeroChain","P196.UniformCapGluing.RightWidthConservation","P196.UniformCapGluing.RightPhaseSeventyOneFourthOneTripleOneFifth","P196.UniformCapGluing.RightPhaseSeventyOneFourthOneTripleOnePredecessor","P196.UniformCapGluing.RightPhaseEightyFourPrefix117Cut","P196.UniformCapGluing.RightPhaseEightyOnePrefix161611ZeroCut","P196.UniformCapGluing.RightPhaseSeventyTwoPrefix261549ZeroChainCut","P196.UniformCapGluing.RightPhaseSeventyOneFourthOneTripleOneZero73Cut","P196.UniformCapGluing.RightPhaseSeventySixPrefix147160Cut","P196.UniformCapGluing.RightPhaseSeventyOneFourthOneTripleOneOne75","P196.UniformCapGluing.RightPhaseEightyFourHeadOneCut","P196.UniformCapGluing.RightPhaseSeventySixPrefix147161LateCarries","P196.UniformCapGluing.RightPhaseSeventyOneFourthOneTripleOneLateCarries","P196.UniformCapGluing.RightPhaseSeventyTwoPrefix26159FifthDescent","P196.UniformCapGluing.RightPhaseSeventyFourPrefix8174149NoZeroFifth","P196.UniformCapGluing.RightPhaseSeventyTwoPrefix26159Fourth76","P196.UniformCapGluing.RightPhaseEightyFourPrefix21Cut","P196.UniformCapGluing.RightPhaseSeventySixPrefix1459129Cut","P196.UniformCapGluing.RightPhaseSeventyFourPrefix8174149NoOneFifth","P196.UniformCapGluing.RightPhaseSeventyTwoPrefix26159ExactlyOneFifth","P196.UniformCapGluing.RightPhaseSeventySixPrefix1459Fourth1011One77","P196.UniformCapGluing.RightPhaseSeventySixPrefix1459Fourth1011FifthOptions","P196.UniformCapGluing.RightPhaseSeventySixPrefix147161FifthStrip"]
PROJECT = "UniformCapD1D4CompleteFifthClosure"
BRANCH = "research/aaec-d1-d4-complete-fifth-native-01"

CAPTURE_OBSERVER_SHA256 = "9dc75f1dcfc073904b2dd56d21bd119138fac63dea9d9e0fb9df5f51df258eda"
CAPTURE_OBSERVER_BYTES = 8666
CAPTURE_VERIFIER_SHA256 = "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
CAPTURE_BUILD_LINE = "    r = subprocess.run([\"lake\", \"build\", *sorted(targets or [])], cwd=LEAN, capture_output=True, text=True)"
CAPTURE_NEXT_LINE = "sys.stdout.write(r.stdout[-4000:]); sys.stderr.write(r.stderr[-4000:])"
CAPTURE_CONTRACT = {
    "schema": "aaec-complete-build-capture-v1",
    "observer_path": "reports/research/AAECD1D4CompleteFifthHosted/complete_build_capture.py",
    "observer_sha256": "9dc75f1dcfc073904b2dd56d21bd119138fac63dea9d9e0fb9df5f51df258eda",
    "observer_bytes": 8666,
    "verifier_sha256": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
    "build_line": 307,
    "capture_line": 308,
    "maximum_stream_utf8_bytes": 67108864,
    "maximum_total_utf8_bytes": 134217728,
    "scope": "Complete text returned by the original selected Lake build; killed builds are incomplete."
}

CHUNK_BYTES = 3072
INDEXED_CONSOLE_CONTRACT = {
    "schema": "aaec-complete-native-console-v1",
    "chunk_bytes": 3072,
    "maximum_file_bytes": 67108864,
    "maximum_total_file_bytes": 134217728,
    "maximum_journal_bytes": 268435456,
    "maximum_files": 256,
    "journal_build_seconds": 240,
    "mandatory_files": ["SOURCE_PREFLIGHT.json", "METADATA_RECEIPT.json", "canonical_verify/START.json", "canonical_verify/receipt.json", "canonical_verify/stdout.log", "canonical_verify/stderr.log", "complete_build/config.json", "complete_build/INSTALL.json", "complete_build/BUILD_START.json", "complete_build/CAPTURE_RECEIPT.json", "complete_build/build.stdout.log", "complete_build/build.stderr.log", "COMPLETE_BUILD_CAPTURE_BINDING.json", "verification_report.json", "ACCEPTANCE_BINDING.json"],
    "proof_inventory_source": "verification_report.json: endpoint_audits[PROJECT].requested and observed_axioms",
    "proof_inventory_binding": "ACCEPTANCE_BINDING.json: endpoint_axioms, per-module endpoint_axioms, endpoint_scope and allowed_axioms checks",
    "success_and_failure_original_streams": True,
    "archive_only_for_mandatory": False,
    "scope": "Complete original native stdout/stderr/receipts, complete returned Lake build text, and raw canonical selected proof inventories. Missing, changed, oversized or time-limited evidence fails the console gate. No original rerun or raw artifact admission."
}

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
    require(m["schema"] == "p196-d1-d4-complete-fifth-hosted-v1", "Manifest schema")
    require(m["modules"] == MODULES and m["project"] == PROJECT and m["branch"] == BRANCH, "Scope drift")
    require(m["diagnostic_capture"] == CAPTURE_CONTRACT, "Complete-build capture contract changed")
    require(m["indexed_console_capture"] == INDEXED_CONSOLE_CONTRACT, "Indexed-console capture contract changed")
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

def prepare_build_capture(m, argv, env):
    observer = PACKAGE / "complete_build_capture.py"
    require(digest(observer) == CAPTURE_OBSERVER_SHA256 and observer.stat().st_size == CAPTURE_OBSERVER_BYTES,
            "Complete-build observer changed")
    require(m["diagnostic_capture"] == CAPTURE_CONTRACT, "Complete-build capture contract changed")
    require(argv[:3] == ["python3", "-B", "tools/verify.py"], "Unexpected verifier entry")
    verifier = ROOT / "tools/verify.py"
    require(digest(verifier) == CAPTURE_VERIFIER_SHA256, "Capture verifier changed")
    lines = verifier.read_text().splitlines()
    require(lines[306] == CAPTURE_BUILD_LINE and lines[307] == CAPTURE_NEXT_LINE,
            "Complete-build source boundary changed")
    directory = OUT / "complete_build"
    require(directory == directory.resolve() and Path(os.environ["RUNNER_TEMP"]).resolve() in directory.parents,
            "Complete-build output is outside the owned temporary root")
    directory.mkdir(mode=0o700, parents=False, exist_ok=False)
    injection = directory / "injection"
    injection.mkdir(mode=0o700, exist_ok=False)
    copied = injection / "sitecustomize.py"
    with copied.open("xb") as stream:
        stream.write(observer.read_bytes())
    copied.chmod(0o600)
    require(digest(copied) == CAPTURE_OBSERVER_SHA256, "Observer copy changed")
    config = {
        "schema": "aaec-complete-build-capture-v1", "input_commit": os.environ["GITHUB_SHA"],
        "repository_root": str(ROOT), "verifier": str(verifier), "verifier_argv": argv[2:],
        "verifier_sha256": CAPTURE_VERIFIER_SHA256, "observer_sha256": CAPTURE_OBSERVER_SHA256,
        "lean_directory": str(ROOT / "lean"), "output_directory": str(directory),
        "build_argv": ["lake", "build", *sorted(MODULES)],
        "build_line": 307, "capture_line": 308,
        "expected_build_line": CAPTURE_BUILD_LINE, "expected_capture_line": CAPTURE_NEXT_LINE,
    }
    config_raw = (json.dumps(config, indent=2, sort_keys=True) + "\n").encode("utf-8")
    require(len(config_raw) <= 65536, "Capture config exceeds bound")
    config_path = directory / "config.json"
    with config_path.open("xb") as stream:
        stream.write(config_raw)
    config_path.chmod(0o600)
    config_hash = hashlib.sha256(config_raw).hexdigest()
    for name in ("PYTHONPATH", "PYTHONHOME", "AAEC_FULL_BUILD_CAPTURE_CONFIG",
                 "AAEC_FULL_BUILD_CAPTURE_CONFIG_SHA256"):
        env.pop(name, None)
    env.update(PYTHONPATH=str(injection),
               AAEC_FULL_BUILD_CAPTURE_CONFIG=str(config_path),
               AAEC_FULL_BUILD_CAPTURE_CONFIG_SHA256=config_hash)
    setup = {"schema": "aaec-complete-build-capture-setup-v1",
        "directory": str(directory), "config": config, "config_sha256": config_hash,
        "copied_observer_sha256": digest(copied),
        "canonical_verifier_bytes_changed": False,
        "canonical_verifier_argv_changed": False,
        "resource_limits_changed": False}
    write_json("COMPLETE_BUILD_CAPTURE_SETUP.json", setup)
    return setup

def inspect_build_capture(setup, report):
    directory = Path(setup["directory"])
    config = setup["config"]
    checks = {}
    files = {}
    error = None
    receipt = {}
    try:
        expected_names = {"config.json", "injection", "INSTALL.json", "BUILD_START.json",
                          "CAPTURE_RECEIPT.json", "build.stdout.log", "build.stderr.log"}
        checks["exact_capture_files"] = {p.name for p in directory.iterdir()} == expected_names
        checks["no_capture_error"] = not (directory / "CAPTURE_ERROR.json").exists()
        records = {}
        for name in ("INSTALL.json", "BUILD_START.json", "CAPTURE_RECEIPT.json", "config.json"):
            path = directory / name
            require(path.is_file() and not path.is_symlink() and path.stat().st_size <= 65536,
                    "Missing bounded capture record: " + name)
            raw = path.read_bytes()
            records[name] = json.loads(raw)
            files["complete_build/" + name] = {"sha256": hashlib.sha256(raw).hexdigest(), "bytes": len(raw)}
        install = records["INSTALL.json"]
        start = records["BUILD_START.json"]
        receipt = records["CAPTURE_RECEIPT.json"]
        checks["config_unchanged"] = records["config.json"] == config and digest(directory / "config.json") == setup["config_sha256"]
        checks["installed_exact_input"] = install.get("status") == "INSTALLED" and install.get("input_commit") == os.environ["GITHUB_SHA"]
        checks["installed_exact_verifier"] = install.get("verifier_sha256") == CAPTURE_VERIFIER_SHA256 and install.get("argv") == config["verifier_argv"]
        checks["installed_exact_observer"] = install.get("observer_sha256") == CAPTURE_OBSERVER_SHA256
        checks["original_build_start"] = start.get("argv") == config["build_argv"] and start.get("cwd") == config["lean_directory"] and start.get("verifier_line") == 307 and start.get("native_command_not_modified") is True
        checks["complete_exact_input"] = receipt.get("status") == "COMPLETE" and receipt.get("complete") is True and receipt.get("input_commit") == os.environ["GITHUB_SHA"]
        checks["complete_source_bindings"] = receipt.get("verifier_sha256") == CAPTURE_VERIFIER_SHA256 and receipt.get("observer_sha256") == CAPTURE_OBSERVER_SHA256 and receipt.get("config_sha256") == setup["config_sha256"]
        checks["one_original_selected_build"] = receipt.get("build_argv") == config["build_argv"] and receipt.get("cwd") == config["lean_directory"] and receipt.get("subprocess_count") == 1 and receipt.get("native_result_not_modified") is True
        checks["build_returncode_matches_report"] = type(receipt.get("returncode")) is int and receipt["returncode"] == report.get("phases", {}).get("build", {}).get("returncode")
        checks["selected_modules_match_report"] = report.get("requested_build_modules") == sorted(MODULES)
        total = 0
        for stream_name in ("stdout", "stderr"):
            name = "build." + stream_name + ".log"
            path = directory / name
            require(path.is_file() and not path.is_symlink() and path.stat().st_size <= 64 * 1024 * 1024,
                    "Missing bounded full capture stream: " + name)
            row = {"sha256": digest(path), "bytes": path.stat().st_size}
            total += row["bytes"]
            files["complete_build/" + name] = row
            checks[stream_name + "_full_identity"] = receipt.get(stream_name) == row
        checks["total_capture_bound"] = total <= 128 * 1024 * 1024
        copied = directory / "injection/sitecustomize.py"
        checks["exact_injection_files"] = {p.name for p in (directory / "injection").iterdir()} == {"sitecustomize.py"}
        checks["observer_copy_unchanged"] = copied.is_file() and not copied.is_symlink() and copied.stat().st_size == CAPTURE_OBSERVER_BYTES and digest(copied) == CAPTURE_OBSERVER_SHA256
        files["complete_build/injection/sitecustomize.py"] = {"sha256": digest(copied), "bytes": copied.stat().st_size}
    except (OSError, ValueError, KeyError, TypeError, RuntimeError) as exc:
        error = type(exc).__name__ + ": " + str(exc)
    result = {"status": "PASS" if checks and all(checks.values()) and error is None else "FAILED_OR_INCOMPLETE",
        "input_commit": os.environ["GITHUB_SHA"], "checks": checks, "files": files,
        "error": error, "build_returncode": receipt.get("returncode"),
        "scope": "Complete text stdout/stderr returned by the one original selected Lake build. No pre-decoding raw-byte or killed-build completeness claim.",
        "canonical_verifier_bytes_changed": False, "canonical_result_changed": False,
        "proof_or_build_replays": 0}
    write_json("COMPLETE_BUILD_CAPTURE_BINDING.json", result)
    return result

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
    capture_setup = prepare_build_capture(m, argv, env)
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
    capture_binding = inspect_build_capture(capture_setup, report)
    phases = report.get("phases", {})
    replay = phases.get("kernel_replay", {})
    audit = report.get("endpoint_audits", {}).get(PROJECT, {})
    axioms = audit.get("observed_axioms", {})
    checks = {
        "native_command_and_resources": native["status"] == "PASS",
        "complete_original_build_diagnostics": capture_binding["status"] == "PASS",
        "canonical_pass": report.get("status") == "passed" and not report.get("errors"),
        "changed_mode": report.get("mode") == "changed" and report.get("base") == m["baseline_commit"],
        "exact_input_head": report.get("source_commit") == os.environ["GITHUB_SHA"],
        "thirty_four_selected_modules": report.get("requested_build_modules") == sorted(MODULES),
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
        "scope": "Thirty-four selected canonical modules; nine prior-native dependencies retain raw-pending status and receive zero repeated mathematical credit",
        "input_commit": os.environ["GITHUB_SHA"], "baseline_commit": m["baseline_commit"],
        "modules": MODULES, "module_bindings": module_bindings,
        "fresh_replays": replay.get("requested_replay_count"),
        "accepted_unchanged_replays": replay.get("accepted_unchanged_count"),
        "endpoint_axioms": axioms, "checks": checks,
        "complete_build_capture": capture_binding,
        "complete_build_capture_binding_sha256": digest(OUT / "COMPLETE_BUILD_CAPTURE_BINDING.json"),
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

def console_journal(out):
    started = time.monotonic()
    required = list(INDEXED_CONSOLE_CONTRACT["mandatory_files"])
    selected = set(required)
    errors = []
    absent = []
    files = {}
    original_evidence_bindings = {}
    journal = out / "CONSOLE_CHUNKS.jsonl"
    counters = {"journal_bytes": 0, "source_bytes": 0, "complete_files": 0,
                "chunks": 0, "complete_source_bytes": 0}
    def note(message):
        errors.append(message)
    def deadline():
        require(time.monotonic() - started <= INDEXED_CONSOLE_CONTRACT["journal_build_seconds"],
                "Console journal time limit exceeded")
    def identity(path, maximum=None):
        deadline()
        require(path.is_file() and not path.is_symlink()
                and path.resolve().is_relative_to(out.resolve()), "Console evidence is not a regular owned file")
        before = path.stat()
        limit = INDEXED_CONSOLE_CONTRACT["maximum_file_bytes"] if maximum is None else maximum
        require(0 <= before.st_size <= limit, "Console identity file-size limit exceeded before hashing")
        observed = hashlib.sha256()
        length = 0
        with path.open("rb") as stream:
            while True:
                deadline()
                block = stream.read(min(1024 * 1024, limit - length + 1))
                if not block:
                    break
                length += len(block)
                require(length <= before.st_size and length <= limit,
                        "Console identity source grew while hashing")
                observed.update(block)
        deadline()
        after = path.stat()
        require(length == before.st_size
                and (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns)
                    == (before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns)
                and not path.is_symlink(), "Console identity source changed while hashing")
        return {"sha256": observed.hexdigest(), "bytes": length}
    try:
        for paths in (out.rglob("*.log"), out.rglob("receipt.json"),
                      out.glob("CONTROLLER_FAILURE_*.json")):
            for path in paths:
                deadline()
                selected.add(path.relative_to(out).as_posix())
                require(len(selected) <= INDEXED_CONSOLE_CONTRACT["maximum_files"],
                        "Console file-count limit exceeded")
        for name in ("RUNTIME_BEFORE.json", "RUNTIME_AFTER.json", "REPORT_PARSE_FAILURE.json",
                     "BINDING_PARSE_FAILURE.json", "FINAL_INTEGRITY_FAILURE.json",
                     "complete_build/CAPTURE_ERROR.json", "kernel-replay-ok.before.json",
                     "kernel-replay-ok.after.json"):
            deadline()
            if (out / name).exists():
                selected.add(name)
        for receipt_path in sorted(out.rglob("receipt.json")):
            deadline()
            require(receipt_path.relative_to(out).as_posix() in selected,
                    "Original process receipt inventory changed after discovery")
            try:
                bound = identity(receipt_path)
                require(bound["bytes"] <= INDEXED_CONSOLE_CONTRACT["maximum_file_bytes"],
                        "Original process receipt exceeds console file bound")
                deadline()
                receipt = json.loads(receipt_path.read_bytes())
                require(isinstance(receipt, dict), "Original process receipt must be a JSON object")
                deadline()
                require(identity(receipt_path) == bound, "Original process receipt changed while reading")
                original_evidence_bindings[receipt_path.relative_to(out).as_posix()] = bound
                for stream_name in ("stdout", "stderr"):
                    path = receipt_path.parent / (stream_name + ".log")
                    selected.add(path.relative_to(out).as_posix())
                    expected = receipt.get(stream_name + "_sha256")
                    require(isinstance(expected, str) and len(expected) == 64,
                            "Original process receipt lacks its stream digest")
                    original_evidence_bindings[path.relative_to(out).as_posix()] = {"sha256": expected}
            except (OSError, ValueError, KeyError, TypeError, RuntimeError) as exc:
                note("Original receipt binding failed: " + receipt_path.relative_to(out).as_posix()
                     + ": " + type(exc).__name__ + ": " + str(exc))
        build_receipt = out / "complete_build/CAPTURE_RECEIPT.json"
        if build_receipt.exists():
            try:
                bound = identity(build_receipt)
                require(bound["bytes"] <= INDEXED_CONSOLE_CONTRACT["maximum_file_bytes"],
                        "Original build receipt exceeds console file bound")
                deadline()
                receipt = json.loads(build_receipt.read_bytes())
                require(isinstance(receipt, dict), "Original build receipt must be a JSON object")
                deadline()
                require(identity(build_receipt) == bound, "Original build receipt changed while reading")
                original_evidence_bindings["complete_build/CAPTURE_RECEIPT.json"] = bound
                for stream_name in ("stdout", "stderr"):
                    expected = receipt[stream_name]
                    require(isinstance(expected, dict) and set(expected) == {"sha256", "bytes"}
                            and isinstance(expected["sha256"], str) and len(expected["sha256"]) == 64
                            and type(expected["bytes"]) is int and expected["bytes"] >= 0,
                            "Original build receipt lacks an exact stream identity")
                    original_evidence_bindings["complete_build/build." + stream_name + ".log"] = expected
            except (OSError, ValueError, KeyError, TypeError, RuntimeError) as exc:
                note("Original build receipt binding failed: " + type(exc).__name__ + ": " + str(exc))
        ordered = required + sorted(selected - set(required))
        require(len(ordered) <= INDEXED_CONSOLE_CONTRACT["maximum_files"], "Console file-count limit exceeded")
        with journal.open("x", encoding="utf-8") as handle:
            def record(value):
                require(time.monotonic() - started <= INDEXED_CONSOLE_CONTRACT["journal_build_seconds"],
                        "Console journal time limit exceeded")
                line = json.dumps(value, sort_keys=True) + "\n"
                length = len(line.encode("utf-8"))
                require(counters["journal_bytes"] + length <= INDEXED_CONSOLE_CONTRACT["maximum_journal_bytes"],
                        "Console journal byte limit exceeded")
                require(shutil.disk_usage(out).free >= FLOOR + length,
                        "Console journal would cross existing disk-headroom guard")
                handle.write(line)
                counters["journal_bytes"] += length
            for relative in ordered:
                path = out / relative
                if not path.is_file():
                    if relative in required or relative in original_evidence_bindings:
                        absent.append(relative)
                    note("Selected original evidence is missing: " + relative)
                    record({"record": "DIAGNOSTIC_FILE_MISSING", "path": relative,
                            "required": relative in required or relative in original_evidence_bindings,
                            "complete_console_recovery": False})
                    continue
                try:
                    bound = identity(path)
                    expected = original_evidence_bindings.get(relative)
                    require(expected is None or all(bound[key] == value for key, value in expected.items()),
                            "Original evidence differs from its receipt")
                    require(bound["bytes"] <= INDEXED_CONSOLE_CONTRACT["maximum_file_bytes"],
                            "Console source file-size limit exceeded")
                    require(counters["source_bytes"] + bound["bytes"] <= INDEXED_CONSOLE_CONTRACT["maximum_total_file_bytes"],
                            "Console total source-byte limit exceeded")
                    counters["source_bytes"] += bound["bytes"]
                    count = max(1, (bound["bytes"] + CHUNK_BYTES - 1) // CHUNK_BYTES)
                    record({"record": "DIAGNOSTIC_FILE_BEGIN", "path": relative,
                            **bound, "chunk_count": count, "encoding": "base64",
                            "accepted_Lean_claim": False})
                    observed = hashlib.sha256()
                    with path.open("rb") as stream:
                        for index in range(count):
                            block = stream.read(CHUNK_BYTES)
                            require(len(block) == min(CHUNK_BYTES, bound["bytes"] - index * CHUNK_BYTES),
                                    "Console source changed length during capture")
                            observed.update(block)
                            record({"record": "DIAGNOSTIC_FILE_CHUNK", "path": relative,
                                    "index": index, "chunk_count": count, "offset": index * CHUNK_BYTES,
                                    "bytes": len(block), "sha256": hashlib.sha256(block).hexdigest(),
                                    "whole_sha256": bound["sha256"],
                                    "data": base64.b64encode(block).decode("ascii")})
                            counters["chunks"] += 1
                        require(stream.read(1) == b"" and observed.hexdigest() == bound["sha256"],
                                "Console source changed during capture")
                    require(identity(path) == bound, "Console source changed after capture")
                    record({"record": "DIAGNOSTIC_FILE_END", "path": relative,
                            **bound, "chunk_count": count})
                    files[relative] = bound
                    counters["complete_files"] += 1
                    counters["complete_source_bytes"] += bound["bytes"]
                except (OSError, ValueError, KeyError, TypeError, RuntimeError) as exc:
                    message = type(exc).__name__ + ": " + str(exc)
                    note("Console capture failed for " + relative + ": " + message)
                    record({"record": "DIAGNOSTIC_FILE_ERROR", "path": relative,
                            "error": message, "complete_console_recovery": False})
    except (OSError, ValueError, KeyError, TypeError, RuntimeError) as exc:
        note("Console journal failed: " + type(exc).__name__ + ": " + str(exc))
    journal_identity = None
    try:
        if journal.is_file() and not journal.is_symlink():
            journal_identity = identity(journal, INDEXED_CONSOLE_CONTRACT["maximum_journal_bytes"])
        deadline()
    except (OSError, ValueError, KeyError, TypeError, RuntimeError) as exc:
        note("Final console journal identity failed: " + type(exc).__name__ + ": " + str(exc))
    elapsed = time.monotonic() - started
    if elapsed > INDEXED_CONSOLE_CONTRACT["journal_build_seconds"]:
        note("Console journal time limit exceeded before completion")
    complete = not errors and journal_identity is not None and all(relative in files for relative in required)
    result = {"schema": INDEXED_CONSOLE_CONTRACT["schema"],
              "status": "COMPLETE" if complete else "FAILED_OR_INCOMPLETE",
              "input_commit": os.environ["GITHUB_SHA"], "run_id": os.environ["GITHUB_RUN_ID"],
              "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"], "contract": INDEXED_CONSOLE_CONTRACT,
              "required_files": required, "files": files, "absent_required_files": absent,
              "original_evidence_bindings": original_evidence_bindings, "errors": errors,
              "counters": counters, "wall_seconds": elapsed,
              "journal": journal_identity,
              "complete_console_recovery": complete, "native_result_changed": False,
              "raw_artifact_acceptance": False, "proof_or_build_replays": 0}
    write_json("INDEXED_CONSOLE_STATUS.json", result)
    return journal, result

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
    capture = binding.get("complete_build_capture", {})
    capture_names = {"complete_build/" + x for x in ("config.json", "injection/sitecustomize.py",
        "INSTALL.json", "BUILD_START.json", "CAPTURE_RECEIPT.json", "build.stdout.log", "build.stderr.log")}
    final_checks = {
        "all_control_and_source_pins_unchanged": final_integrity,
        "accepted_binding": binding.get("status") == "PASS",
        "complete_build_capture_binding_unchanged": (OUT / "COMPLETE_BUILD_CAPTURE_BINDING.json").is_file() and
            digest(OUT / "COMPLETE_BUILD_CAPTURE_BINDING.json") == binding.get("complete_build_capture_binding_sha256"),
        "complete_build_capture_preserved": capture.get("status") == "PASS" and
            set(capture.get("files", {})) == capture_names and not (OUT / "complete_build/CAPTURE_ERROR.json").exists() and
            all((OUT / rel).is_file() and not (OUT / rel).is_symlink() and
                (OUT / rel).stat().st_size == row.get("bytes") and digest(OUT / rel) == row.get("sha256")
                for rel, row in capture.get("files", {}).items()),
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
    journal, console_capture = console_journal(OUT)
    final_checks["complete_indexed_native_console"] = (
        console_capture["status"] == "COMPLETE"
        and console_capture["complete_console_recovery"] is True)
    final_checks["indexed_console_journal_preserved"] = (
        journal.is_file() and not journal.is_symlink()
        and console_capture["journal"] is not None
        and digest(journal) == console_capture["journal"]["sha256"]
        and journal.stat().st_size == console_capture["journal"]["bytes"])
    accepted = all(final_checks.values())
    write_json("OUTPUT_STATUS.json", {"status": "ACCEPTED_BY_BOUND_CANONICAL_GATE" if accepted else
        "UNACCEPTED_OR_INCOMPLETE", "files": exports, "final_checks": final_checks,
        "scope": "An exported object alone is not acceptance; no reverse646 state is used.",
        "log_scope": "Original verifier stdout/stderr and separately retained complete returned Lake build text; the canonical verifier and its own tail fields are unchanged. Missing or interrupted build capture is incomplete."})
    for name in ("SOURCE_PREFLIGHT.json", "METADATA_RECEIPT.json", "canonical_verify/receipt.json",
                 "COMPLETE_BUILD_CAPTURE_BINDING.json", "ACCEPTANCE_BINDING.json", "OUTPUT_STATUS.json"):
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
    if journal.is_file() and not journal.is_symlink():
        with journal.open("r", encoding="utf-8") as stream:
            for line in stream:
                sys.stdout.write(line)
        sys.stdout.flush()
    status_path = OUT / "INDEXED_CONSOLE_STATUS.json"
    print(json.dumps({"record": "INDEXED_CONSOLE_STATUS.json",
                      "identity": {"sha256": digest(status_path), "bytes": status_path.stat().st_size},
                      "value": console_capture}, sort_keys=True), flush=True)
    return 0 if final_integrity and console_capture["status"] == "COMPLETE" else 1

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

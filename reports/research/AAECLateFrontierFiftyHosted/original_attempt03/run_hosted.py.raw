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
PACKAGE = ROOT / "reports/research/AAECLateFrontierFiftyHosted"
MANIFEST = PACKAGE / "input_manifest.json"
WORKFLOW = ROOT / ".github/workflows/research-aaec-late-frontier-fifty.yml"
OUT = Path(os.environ["RUNNER_TEMP"]) / "aaec-late-frontier-fifty" / (
    "run_" + os.environ["GITHUB_RUN_ID"] + "_attempt_" + os.environ["GITHUB_RUN_ATTEMPT"])
MEMORY = 8 * 1024**3
SECONDS = 1200
FLOOR = 180 * 1024**2
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
MODULES = ["P196.UniformCapGluing.RightPhaseSeventyThreePrefix481269OneFifthPullback","P196.UniformCapGluing.RightPhaseSeventySixPrefix145911Fifth77HighCut","P196.UniformCapGluing.RightPhaseSeventyThreePrefix481269OneFifthNine","P196.UniformCapGluing.RightPhaseSeventyEightPrefix22149ZeroLatch","P196.UniformCapGluing.RightPhaseSeventySixPrefix145911FifthNineStrip","P196.UniformCapGluing.RightPhaseNinetyTwoHeadTenFifteenCut","P196.UniformCapGluing.RightPhaseEightyFourPrefix223Cut","P196.UniformCapGluing.RightPhaseSeventySixPrefix145911FifthNineRefinement","P196.UniformCapPrefixGraph.ExistingRankCertificateCore","P196.UniformCapPrefixGraph.ExistingRankCertificateKinds","P196.UniformCapPrefixGraph.ExistingRankCertificateApplied","P196.UniformCapGluing.RightPhaseEightyFourPrefix224SmallFourthCut","P196.UniformCapGluing.RightPhaseSeventySixPrefix145911FifthNineForcedBranch","P196.UniformCapGluing.RightPhaseSeventySevenFifthNineSixthSelection","P196.UniformCapGluing.RightPhaseSeventyThreePrefix481269SixthSeventyEightBound","P196.UniformCapGluing.RightPhaseSeventySixPrefix14591179ZeroLatch","P196.UniformCapGluing.RightPhaseSeventyThreePrefix481269SixthSeventyEightFourteenBound","P196.UniformCapGluing.RightPhaseSeventyFourPrefix817414912SeventhBound","P196.UniformCapGluing.RightPhaseSeventyThreePrefix481269ExtremeSeventhBound","P196.UniformCapGluing.RightPhaseEightySevenPrefix1616125Cut","P196.UniformCapGluing.RightPhaseEightyFourPrefix2246FifthCases","P196.UniformCapGluing.RightPhaseNinetyThreeThirdNineCuts","P196.UniformCapGluing.RightPhaseNinetyTwoPrefix890899Cuts","P196.UniformCapGluing.RightPhaseNinetyThreePrefix161710FourthSmallCut","P196.UniformCapGluing.RightPhaseNinetyTwoPrefix891Cut","P196.UniformCapGluing.RightPhaseEightyFourPrefix2245Fifth5To8Cut","P196.UniformCapGluing.RightPhaseEightyFourPrefix2245Fifth14To17Cut","P196.UniformCapGluing.RightPhaseNinetyTwoPrefix899CarryCut","P196.UniformCapGluing.RightPhaseSeventyEightPrefix269189SixthDescent","P196.UniformCapGluing.RightPhaseSeventySixPrefix147161NineNext","P196.UniformCapGluing.RightPhaseEightyFourPrefix20010Cut","P196.UniformCapGluing.RightPhaseEightyPrefix817121899NoOneFifth","P196.UniformCapGluing.RightPhaseSeventySixPrefix147161NineZero80","P196.UniformCapGluing.RightPhaseEightyFourPrefix2009Fifth91718Cut","P196.UniformCapGluing.RightPhaseEightyOnePrefix1616111289NoOneSixth","P196.UniformCapGluing.RightPhaseSeventySixPrefix147161NineZero81","P196.UniformCapGluing.RightPhaseEightySixPrefix88139FifthSmallCut","P196.UniformCapGluing.RightPhaseNinetyThreePrefix1616Third1415Cut","P196.UniformCapGluing.RightPhaseNinetyThreePrefix161718FourthCut","P196.UniformCapGluing.RightPhaseNinetyTwoPrefix899FourthSelection","P196.UniformCapGluing.RightPhaseEightySixPrefix88139Fifth1011Cut","P196.UniformCapGluing.RightPhaseEightyFourPrefix2245Fifth918Carries","P196.UniformCapGluing.RightPhaseEightySixPrefix881399SixthSmallCut","P196.UniformCapGluing.RightPhaseEightyFourPrefix2245Fifth918SixthSelection","P196.UniformCapGluing.RightVariablePrefixWindow","P196.UniformCapGluing.RightPhaseEightySixPrefix881399Sixth121617Cut","P196.UniformCapGluing.RightPhaseEightyFivePrefix44691418SeventhLower","P196.UniformCapGluing.RightPhaseEightyFivePrefix446914WidthSeven","P196.UniformCapGluing.RightPhaseEightyFivePrefix44691418Cut","P196.UniformCapGluing.RightPhaseEightyFivePrefix446914SixthOptions"]
PROJECT = "UniformCapLateFrontierFifty"
BRANCH = "research/aaec-late-frontier-fifty-native-03"

CAPTURE_OBSERVER_SHA256 = "9e6a05cd12d3959e4f5b2e87b36141986970be3370008f3c6f6dedb56df575e9"
CAPTURE_OBSERVER_BYTES = 20371
CAPTURE_VERIFIER_SHA256 = "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
CAPTURE_BUILD_LINE = "    r = subprocess.run([\"lake\", \"build\", *sorted(targets or [])], cwd=LEAN, capture_output=True, text=True)"
CAPTURE_NEXT_LINE = "sys.stdout.write(r.stdout[-4000:]); sys.stderr.write(r.stderr[-4000:])"
CAPTURE_CONTRACT = {
    "schema": "aaec-complete-build-capture-v1",
    "observer_path": "reports/research/AAECLateFrontierFiftyHosted/complete_build_capture.py",
    "observer_sha256": "9e6a05cd12d3959e4f5b2e87b36141986970be3370008f3c6f6dedb56df575e9",
    "observer_bytes": 20371,
    "verifier_sha256": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
    "build_line": 307,
    "capture_line": 308,
    "maximum_stream_utf8_bytes": 67108864,
    "maximum_total_utf8_bytes": 134217728,
    "scope": "Complete text returned by the original selected Lake build; killed builds are incomplete."
}

PARTIAL_CAPTURE_CONTRACT = {
    "schema": "aaec-partial-build-progress-v1",
    "maximum_stream_bytes": 67108864,
    "maximum_total_bytes": 134217728,
    "minimum_free_bytes": 188743680,
    "method": "copy_exact_original_os_read_result_for_selected_Popen_communicate",
    "completed_return_gate_required": True,
    "partial_prefix_is_acceptance": False,
}

FRESH_SOURCE_CONTRACT = {"schema": "aaec-fresh-closure-source-build-v1", "selected_modules": 50, "compiled_source_contexts": 120, "closed_source_modules": 170, "project_build_directory": "lean/.lake/build", "project_replay_ledger": "lean/.lake/kernel-replay-ok.json", "project_cache_restore": False, "binary_reuse_admitted": False, "late_gate": "after_metadata_and_capture_setup_before_original_canonical_verifier", "before_requirement": "project_build_directory_and_replay_ledger_absent_without_deletion", "after_requirement": "regular_nonempty_olean_for_every_exact_closure_source", "official_selected_fresh_replays": 50, "official_selected_reused_replays": 0, "context_official_replay_credit": 0, "snapshot_wall_seconds": 60}

CHUNK_BYTES = 3072
INDEXED_CONSOLE_CONTRACT = {"schema": "aaec-complete-native-console-v1", "chunk_bytes": 3072, "maximum_file_bytes": 67108864, "maximum_total_file_bytes": 134217728, "maximum_journal_bytes": 268435456, "maximum_files": 256, "journal_build_seconds": 240, "mandatory_files": ["SOURCE_PREFLIGHT.json", "METADATA_RECEIPT.json", "canonical_verify/START.json", "canonical_verify/receipt.json", "canonical_verify/stdout.log", "canonical_verify/stderr.log", "complete_build/config.json", "complete_build/INSTALL.json", "complete_build/BUILD_START.json", "complete_build/CAPTURE_RECEIPT.json", "complete_build/build.stdout.log", "complete_build/build.stderr.log", "COMPLETE_BUILD_CAPTURE_BINDING.json", "verification_report.json", "ACCEPTANCE_BINDING.json", "PARTIAL_BUILD_BINDING.json", "partial_build/INSTALL.json", "partial_build/START.json", "partial_build/stdout.raw", "partial_build/stderr.raw", "COMPLETE_BUILD_CAPTURE_SETUP.json", "canonical_verify/CHILD.json", "complete_build/injection/sitecustomize.py", "SOURCE_BUILD_BEFORE.json", "SOURCE_BUILD_AFTER.json", "native_output/ExistingRankCertificateApplied.olean", "native_output/ExistingRankCertificateApplied.trace"], "proof_inventory_source": "verification_report.json: endpoint_audits[PROJECT].requested and observed_axioms", "proof_inventory_binding": "ACCEPTANCE_BINDING.json: endpoint_axioms, per-module endpoint_axioms, endpoint_scope and allowed_axioms checks", "success_and_failure_original_streams": True, "archive_only_for_mandatory": False, "scope": "Complete original native stdout/stderr/receipts, complete returned Lake build text, and raw canonical selected proof inventories. Missing, changed, oversized or time-limited evidence fails the console gate. No original rerun or raw artifact admission. The two complete closure-source build snapshots are mandatory and remain subject to the same console limits. The exact selected ExistingRankCertificateApplied .olean and .trace bytes are additionally mandatory complete indexed files; original native receipt, report and replay-ledger bindings remain separately required. This transport grants no raw artifact or binary reuse admission."}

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
    require(m["schema"] == "p196-late-frontier-fifty-hosted-v1", "Manifest schema")
    require(m["modules"] == MODULES and m["project"] == PROJECT and m["branch"] == BRANCH, "Scope drift")
    require(m["diagnostic_capture"] == CAPTURE_CONTRACT, "Complete-build capture contract changed")
    require(m["indexed_console_capture"] == INDEXED_CONSOLE_CONTRACT, "Indexed-console capture contract changed")
    require(m["partial_progress_capture"] == PARTIAL_CAPTURE_CONTRACT, "Partial-build capture contract changed")
    require(m["fresh_source_build"] == FRESH_SOURCE_CONTRACT, "Fresh-source contract changed")
    require(m["protection_baseline"]["commit"] == "32591a78f937b59f75947d88daf87b527ba96045"
            and m["protection_baseline"]["tree"] == "b55392cf76524a6bf50cbf395d5cfd1d9ca350b6"
            and len(m["protection_baseline"]["files"]) == 417
            and all(m["baseline_files"].get(rel) == row
                    for rel, row in m["protection_baseline"]["files"].items()),
            "Original protection baseline changed")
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
    observer = PACKAGE / "complete_build_capture.py"
    require(observer.is_file() and not observer.is_symlink()
            and observer.stat().st_size == CAPTURE_OBSERVER_BYTES, "Observer syntax input changed")
    observer_raw = observer.read_bytes()
    require(len(observer_raw) == CAPTURE_OBSERVER_BYTES
            and hashlib.sha256(observer_raw).hexdigest() == CAPTURE_OBSERVER_SHA256,
            "Observer syntax input digest changed")
    compile(observer_raw, str(observer), "exec", dont_inherit=True, optimize=0)
    require(command(["git", "status", "--porcelain", "--untracked-files=all"]) == "", "Input checkout is not clean")
    subprocess.run(["git", "merge-base", "--is-ancestor", m["baseline_commit"], "HEAD"], cwd=ROOT, check=True)
    require(m["baseline_commit"] == m["source_context_carrier"]["commit"]
            and m["baseline_tree"] == m["source_context_carrier"]["tree"],
            "Source comparison carrier changed")
    require(command(["git", "rev-parse", m["baseline_commit"] + "^{tree}"]) == m["baseline_tree"],
            "Source comparison tree changed")
    subprocess.run(["git", "merge-base", "--is-ancestor",
                    m["protection_baseline"]["commit"], "HEAD"], cwd=ROOT, check=True)
    require(command(["git", "rev-parse", m["protection_baseline"]["commit"] + "^{tree}"])
            == m["protection_baseline"]["tree"], "Original protection tree changed")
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
        "capture_syntax": {"status": "PASS", "observer_sha256": CAPTURE_OBSERVER_SHA256,
            "observer_code_executed": False, "helper_parsed_from_exact_pinned_source": True},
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
    partial_directory = OUT / "partial_build"
    require(partial_directory == partial_directory.resolve(), "Partial-build directory is not canonical")
    partial_directory.mkdir(mode=0o700, parents=False, exist_ok=False)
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
        "partial_output_directory": str(partial_directory),
        "partial_progress_capture": PARTIAL_CAPTURE_CONTRACT,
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

def inspect_partial_build_capture(setup, native):
    """Bind a separate raw copy or interrupted prefix; never admit proofs."""
    begun = time.monotonic()
    deadline = begun + 30.0
    record_limit = 65536
    native_receipt_limit = 1048576
    stream_limit = 67108864
    total_limit = 134217728
    floor_bytes = 188743680
    observer_sha = "9e6a05cd12d3959e4f5b2e87b36141986970be3370008f3c6f6dedb56df575e9"
    verifier_sha = "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
    expected_modules = ["P196.UniformCapGluing.RightPhaseEightyFivePrefix44691418Cut","P196.UniformCapGluing.RightPhaseEightyFivePrefix44691418SeventhLower","P196.UniformCapGluing.RightPhaseEightyFivePrefix446914SixthOptions","P196.UniformCapGluing.RightPhaseEightyFivePrefix446914WidthSeven","P196.UniformCapGluing.RightPhaseEightyFourPrefix20010Cut","P196.UniformCapGluing.RightPhaseEightyFourPrefix2009Fifth91718Cut","P196.UniformCapGluing.RightPhaseEightyFourPrefix223Cut","P196.UniformCapGluing.RightPhaseEightyFourPrefix2245Fifth14To17Cut","P196.UniformCapGluing.RightPhaseEightyFourPrefix2245Fifth5To8Cut","P196.UniformCapGluing.RightPhaseEightyFourPrefix2245Fifth918Carries","P196.UniformCapGluing.RightPhaseEightyFourPrefix2245Fifth918SixthSelection","P196.UniformCapGluing.RightPhaseEightyFourPrefix2246FifthCases","P196.UniformCapGluing.RightPhaseEightyFourPrefix224SmallFourthCut","P196.UniformCapGluing.RightPhaseEightyOnePrefix1616111289NoOneSixth","P196.UniformCapGluing.RightPhaseEightyPrefix817121899NoOneFifth","P196.UniformCapGluing.RightPhaseEightySevenPrefix1616125Cut","P196.UniformCapGluing.RightPhaseEightySixPrefix881399Sixth121617Cut","P196.UniformCapGluing.RightPhaseEightySixPrefix881399SixthSmallCut","P196.UniformCapGluing.RightPhaseEightySixPrefix88139Fifth1011Cut","P196.UniformCapGluing.RightPhaseEightySixPrefix88139FifthSmallCut","P196.UniformCapGluing.RightPhaseNinetyThreePrefix1616Third1415Cut","P196.UniformCapGluing.RightPhaseNinetyThreePrefix161710FourthSmallCut","P196.UniformCapGluing.RightPhaseNinetyThreePrefix161718FourthCut","P196.UniformCapGluing.RightPhaseNinetyThreeThirdNineCuts","P196.UniformCapGluing.RightPhaseNinetyTwoHeadTenFifteenCut","P196.UniformCapGluing.RightPhaseNinetyTwoPrefix890899Cuts","P196.UniformCapGluing.RightPhaseNinetyTwoPrefix891Cut","P196.UniformCapGluing.RightPhaseNinetyTwoPrefix899CarryCut","P196.UniformCapGluing.RightPhaseNinetyTwoPrefix899FourthSelection","P196.UniformCapGluing.RightPhaseSeventyEightPrefix22149ZeroLatch","P196.UniformCapGluing.RightPhaseSeventyEightPrefix269189SixthDescent","P196.UniformCapGluing.RightPhaseSeventyFourPrefix817414912SeventhBound","P196.UniformCapGluing.RightPhaseSeventySevenFifthNineSixthSelection","P196.UniformCapGluing.RightPhaseSeventySixPrefix14591179ZeroLatch","P196.UniformCapGluing.RightPhaseSeventySixPrefix145911Fifth77HighCut","P196.UniformCapGluing.RightPhaseSeventySixPrefix145911FifthNineForcedBranch","P196.UniformCapGluing.RightPhaseSeventySixPrefix145911FifthNineRefinement","P196.UniformCapGluing.RightPhaseSeventySixPrefix145911FifthNineStrip","P196.UniformCapGluing.RightPhaseSeventySixPrefix147161NineNext","P196.UniformCapGluing.RightPhaseSeventySixPrefix147161NineZero80","P196.UniformCapGluing.RightPhaseSeventySixPrefix147161NineZero81","P196.UniformCapGluing.RightPhaseSeventyThreePrefix481269ExtremeSeventhBound","P196.UniformCapGluing.RightPhaseSeventyThreePrefix481269OneFifthNine","P196.UniformCapGluing.RightPhaseSeventyThreePrefix481269OneFifthPullback","P196.UniformCapGluing.RightPhaseSeventyThreePrefix481269SixthSeventyEightBound","P196.UniformCapGluing.RightPhaseSeventyThreePrefix481269SixthSeventyEightFourteenBound","P196.UniformCapGluing.RightVariablePrefixWindow","P196.UniformCapPrefixGraph.ExistingRankCertificateApplied","P196.UniformCapPrefixGraph.ExistingRankCertificateCore","P196.UniformCapPrefixGraph.ExistingRankCertificateKinds"]
    contract = {
        "schema": "aaec-partial-build-progress-v1",
        "maximum_stream_bytes": stream_limit,
        "maximum_total_bytes": total_limit,
        "minimum_free_bytes": floor_bytes,
        "method": "copy_exact_original_os_read_result_for_selected_Popen_communicate",
        "completed_return_gate_required": True,
        "partial_prefix_is_acceptance": False,
    }
    checks = {}
    files = {}
    source_files = {}
    errors = []
    records = {}
    seen = {}
    raw_identities = {}
    incomplete_reads = {}
    descriptors = []
    root_fd = None
    out_fd = None
    partial_fd = None
    end_exists = None
    input_commit = os.environ.get("GITHUB_SHA")
    output = Path(OUT)
    root = Path(ROOT)
    missing = set()

    def guard_time():
        if time.monotonic() > deadline:
            raise RuntimeError("Partial-build inspection deadline exceeded")

    def insist(condition, message):
        if not condition:
            raise RuntimeError(message)

    def check(name, condition):
        checks[name] = bool(condition)
        return checks[name]

    def note(name, exc):
        checks[name] = False
        message = type(exc).__name__ + ": " + str(exc)
        errors.append((name + ": " + message)[:1024])

    def integer(value, minimum=0):
        return type(value) is int and minimum <= value < 2**63

    def hex_digest(value, size=64):
        return type(value) is str and len(value) == size and all(
            c in "0123456789abcdef" for c in value)

    def identity_shape(value, maximum):
        return (type(value) is dict and set(value) == {"sha256", "bytes"}
                and hex_digest(value.get("sha256"))
                and integer(value.get("bytes")) and value["bytes"] <= maximum)

    def same_contract(value):
        return (type(value) is dict and set(value) == set(contract)
                and all(type(value[key]) is type(expected) and value[key] == expected
                        for key, expected in contract.items()))

    def stat_identity(info):
        return (info.st_dev, info.st_ino, info.st_mode, info.st_uid,
                info.st_nlink, info.st_size, info.st_mtime_ns, info.st_ctime_ns)

    def directory_identity(info):
        return (info.st_dev, info.st_ino, info.st_mode, info.st_uid)

    def open_directory(path):
        guard_time()
        insist(path.is_absolute() and str(path) == os.path.abspath(str(path))
               and len(path.parts) <= 64 and ".." not in path.parts,
               "Noncanonical directory path")
        fd = os.open("/", os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
        try:
            for component in path.parts[1:]:
                guard_time()
                next_fd = os.open(component, os.O_RDONLY | os.O_DIRECTORY |
                                  os.O_NOFOLLOW, dir_fd=fd)
                os.close(fd)
                fd = next_fd
            info = os.fstat(fd)
            insist((info.st_mode & 0o170000) == 0o040000,
                   "Expected a regular directory")
            guard_time()
            descriptors.append(fd)
            return fd
        except Exception:
            os.close(fd)
            raise

    def open_parent(base_fd, relative):
        parts = relative.split("/")
        insist(parts and len(parts) <= 8 and all(
            p and p not in (".", "..") for p in parts),
            "Invalid owned relative path")
        fd = os.dup(base_fd)
        try:
            for component in parts[:-1]:
                guard_time()
                next_fd = os.open(component, os.O_RDONLY | os.O_DIRECTORY |
                                  os.O_NOFOLLOW, dir_fd=fd)
                os.close(fd)
                fd = next_fd
            return fd, parts[-1]
        except Exception:
            os.close(fd)
            raise

    def read_file(base_fd, relative, maximum, keep, destination):
        guard_time()
        parent_fd, name = open_parent(base_fd, relative)
        fd = None
        size = 0
        digest = hashlib.sha256()
        chunks = [] if keep else None
        try:
            before = os.stat(name, dir_fd=parent_fd, follow_symlinks=False)
            insist((before.st_mode & 0o170000) == 0o100000
                   and before.st_uid == os.geteuid() and before.st_nlink == 1
                   and 0 <= before.st_size <= maximum,
                   "Expected a bounded owned regular non-symlink file: " + relative)
            fd = os.open(name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK,
                         dir_fd=parent_fd)
            opened = os.fstat(fd)
            insist(stat_identity(opened) == stat_identity(before),
                   "File replaced before reading: " + relative)
            while True:
                guard_time()
                block = os.read(fd, min(131072, maximum - size + 1))
                guard_time()
                if not block:
                    break
                insist(size + len(block) <= maximum,
                       "File exceeded bound while reading: " + relative)
                digest.update(block)
                size += len(block)
                if keep:
                    chunks.append(block)
            after = os.fstat(fd)
            path_after = os.stat(name, dir_fd=parent_fd, follow_symlinks=False)
            insist(size == opened.st_size
                   and stat_identity(after) == stat_identity(opened)
                   and stat_identity(path_after) == stat_identity(opened),
                   "File changed during reading: " + relative)
            guard_time()
            row = {"sha256": digest.hexdigest(), "bytes": size}
            destination[relative] = row
            seen[(base_fd, relative)] = stat_identity(opened)
            return b"".join(chunks) if keep else row
        except Exception:
            if not keep and size:
                incomplete_reads[relative] = {
                    "prefix_bytes_hashed": size, "prefix_sha256": digest.hexdigest(),
                    "whole_file_identity_established": False,
                    "usable_for_acceptance": False,
                }
            raise
        finally:
            if fd is not None:
                os.close(fd)
            os.close(parent_fd)

    def unique_object(pairs):
        value = {}
        for key, item in pairs:
            if key in value:
                raise ValueError("Duplicate JSON object key")
            value[key] = item
        return value

    def invalid_constant(value):
        raise ValueError("Nonfinite JSON value: " + value)

    def read_record(relative, optional=False):
        try:
            maximum = (native_receipt_limit
                       if relative == "canonical_verify/receipt.json" else record_limit)
            raw = read_file(out_fd, relative, maximum, True, files)
            guard_time()
            value = json.loads(raw, object_pairs_hook=unique_object,
                               parse_constant=invalid_constant)
            insist(type(value) is dict, "Expected a JSON object: " + relative)
            guard_time()
            records[relative] = value
            checks["read:" + relative] = True
            return value
        except FileNotFoundError as exc:
            missing.add(relative)
            if not optional:
                note("read:" + relative, exc)
        except Exception as exc:
            note("read:" + relative, exc)
        return None

    def inspect(label, action):
        try:
            guard_time()
            action()
            guard_time()
        except Exception as exc:
            note(label, exc)

    try:
        check("exact_input_commit", hex_digest(input_commit, 40))
        insist(checks["exact_input_commit"], "Missing or invalid GITHUB_SHA")
        root_fd = open_directory(root)
        out_fd = open_directory(output)
        output_info = os.fstat(out_fd)
        insist(output_info.st_uid == os.geteuid(), "Output directory is not owned")
        temporary = Path(os.environ["RUNNER_TEMP"])
        temporary_fd = open_directory(temporary)
        insist(temporary != output and temporary in output.parents,
               "Output is outside the declared runner temporary directory")
        check("owned_output_directory", True)
        partial_path = output / "partial_build"
        partial_fd = os.open("partial_build", os.O_RDONLY | os.O_DIRECTORY |
                             os.O_NOFOLLOW, dir_fd=out_fd)
        descriptors.append(partial_fd)
        partial_info = os.fstat(partial_fd)
        insist(partial_info.st_uid == os.geteuid()
               and directory_identity(partial_info) == directory_identity(
                   os.stat("partial_build", dir_fd=out_fd, follow_symlinks=False)),
               "Partial output directory binding changed")
        check("exact_owned_partial_directory", True)
        names = set()
        with os.scandir(partial_fd) as entries:
            for entry in entries:
                guard_time()
                names.add(entry.name)
                insist(len(names) <= 6, "Unexpected extra partial output files")
        allowed_names = {"INSTALL.json", "START.json", "END.json", "ERROR.json",
                         "stdout.raw", "stderr.raw"}
        check("partial_directory_names", names <= allowed_names)
        end_exists = "END.json" in names
        check("partial_start_files_present",
              {"INSTALL.json", "START.json", "stdout.raw", "stderr.raw"} <= names)

        # Raw prefix retention proceeds before parsing possibly absent records.
        for stream_name in ("stdout", "stderr"):
            relative = "partial_build/" + stream_name + ".raw"
            try:
                raw_identities[stream_name] = read_file(
                    out_fd, relative, stream_limit, False, files)
                checks["raw_file:" + stream_name] = True
            except Exception as exc:
                note("raw_file:" + stream_name, exc)
        check("raw_stream_total_bound", sum(
            row["bytes"] for row in raw_identities.values()) <= total_limit)

        setup_record = read_record("COMPLETE_BUILD_CAPTURE_SETUP.json")
        config = read_record("complete_build/config.json")
        native_record = read_record("canonical_verify/receipt.json")
        native_start = read_record("canonical_verify/START.json")
        native_child = read_record("canonical_verify/CHILD.json")
        original_install = read_record("complete_build/INSTALL.json")
        original_start = read_record("complete_build/BUILD_START.json")
        install = read_record("partial_build/INSTALL.json")
        start = read_record("partial_build/START.json")
        end = read_record("partial_build/END.json", optional=True)
        copy_error = read_record("partial_build/ERROR.json", optional=True)
        complete = read_record("complete_build/CAPTURE_RECEIPT.json", optional=True)
        completed_error = read_record("complete_build/CAPTURE_ERROR.json", optional=True)

        check("setup_argument_exact_original",
              type(setup_record) is dict and
              (setup is None or type(setup) is dict and setup == setup_record))
        check("native_argument_exact_original",
              type(native_record) is dict and
              (native is None or type(native) is dict and native == native_record))
        check("no_partial_error_record", "ERROR.json" not in names)
        check("no_completed_capture_error_record",
              "complete_build/CAPTURE_ERROR.json" in missing)
        if copy_error is not None:
            check("partial_error_record_shape",
                  copy_error.get("status") == "FAILED_OR_INCOMPLETE"
                  and type(copy_error.get("error")) is str
                  and copy_error.get("native_result_not_modified") is True
                  and copy_error.get("partial_prefix_is_acceptance") is False)

        def setup_checks():
            insist(type(setup_record) is dict and type(config) is dict,
                   "Original setup or config record is absent")
            insist(type(setup_record.get("config")) is dict,
                   "Setup config must be an object")
            check("setup_schema", setup_record.get("schema") ==
                  "aaec-complete-build-capture-setup-v1")
            check("setup_owned_directory",
                  setup_record.get("directory") == str(output / "complete_build"))
            check("exact_config_bytes",
                  setup_record["config"] == config
                  and files["complete_build/config.json"]["sha256"] ==
                  setup_record.get("config_sha256"))
            check("unchanged_setup_flags",
                  setup_record.get("canonical_verifier_bytes_changed") is False
                  and setup_record.get("canonical_verifier_argv_changed") is False
                  and setup_record.get("resource_limits_changed") is False)
            check("exact_config_schema_input",
                  config.get("schema") == "aaec-complete-build-capture-v1"
                  and config.get("input_commit") == input_commit)
            check("exact_repository_and_owned_paths",
                  config.get("repository_root") == str(root)
                  and config.get("verifier") == str(root / "tools/verify.py")
                  and config.get("lean_directory") == str(root / "lean")
                  and config.get("output_directory") == str(output / "complete_build")
                  and config.get("partial_output_directory") == str(partial_path))
            check("exact_partial_contract", same_contract(config.get("partial_progress_capture")))
            check("exact_observer_verifier_bindings",
                  config.get("observer_sha256") == observer_sha
                  and setup_record.get("copied_observer_sha256") == observer_sha
                  and config.get("verifier_sha256") == verifier_sha)
            check("exact_canonical_verifier_arguments", config.get("verifier_argv") == [
                "tools/verify.py", "--changed",
                "54e70ea332a4cdcb2d5255a009c43102316c7aee",
                "--report-json", str(output / "verification_report.json")])
            check("exact_selected_build_arguments",
                  config.get("build_argv") == ["lake", "build", *expected_modules])
            check("exact_capture_boundary", type(config.get("build_line")) is int
                  and config["build_line"] == 307
                  and type(config.get("capture_line")) is int
                  and config["capture_line"] == 308
                  and config.get("expected_build_line") ==
                  '    r = subprocess.run(["lake", "build", *sorted(targets or [])], cwd=LEAN, capture_output=True, text=True)'
                  and config.get("expected_capture_line") ==
                  'sys.stdout.write(r.stdout[-4000:]); sys.stderr.write(r.stderr[-4000:])')
            copied = read_file(out_fd, "complete_build/injection/sitecustomize.py",
                               record_limit, False, files)
            check("exact_observer_copy", copied["sha256"] == observer_sha
                  and copied["bytes"] == 20371)
            verifier = read_file(root_fd, "tools/verify.py", record_limit,
                                 True, source_files)
            check("exact_canonical_verifier_source",
                  source_files["tools/verify.py"]["sha256"] == verifier_sha
                  and source_files["tools/verify.py"]["bytes"] == 26746)
            guard_time()
            lines = verifier.decode("utf-8").splitlines()
            check("exact_canonical_source_lines",
                  len(lines) >= 308 and lines[306] == config.get("expected_build_line")
                  and lines[307] == config.get("expected_capture_line"))

        inspect("setup_source_bindings", setup_checks)

        def original_checks():
            insist(type(config) is dict and type(native_record) is dict
                   and type(native_start) is dict and type(native_child) is dict
                   and type(original_install) is dict and type(original_start) is dict,
                   "Original native/build records are absent")
            resources = native_start.get("resources")
            insist(type(resources) is dict, "Native resources must be an object")
            affinity = resources.get("affinity")
            check("native_original_command",
                  native_start.get("status") == "RUNNING"
                  and native_start.get("argv") == ["python3", "-B", *config["verifier_argv"]]
                  and native_start.get("cwd") == str(root))
            check("native_original_fixed_resources",
                  type(affinity) is list and len(affinity) == 1
                  and integer(affinity[0])
                  and type(resources.get("address_space_bytes_per_process")) is int
                  and resources["address_space_bytes_per_process"] == 8589934592
                  and type(resources.get("cpu_seconds")) is int
                  and resources["cpu_seconds"] == 1200
                  and type(resources.get("whole_invocation_wall_seconds")) is int
                  and resources["whole_invocation_wall_seconds"] == 1200
                  and type(native_start.get("free_bytes")) is dict
                  and set(native_start["free_bytes"]) == {str(root), str(output.parent)}
                  and len(native_start["free_bytes"]) == 2
                  and all(integer(value, floor_bytes)
                          for value in native_start["free_bytes"].values()))
            check("native_original_receipt",
                  native_record.get("status") in ("PASS", "FAILED_OR_INCOMPLETE")
                  and type(native_record.get("native_returncode")) is int
                  and hex_digest(native_record.get("stdout_sha256"))
                  and hex_digest(native_record.get("stderr_sha256")))
            check("native_original_process",
                  integer(native_child.get("pid"), 1)
                  and integer(native_child.get("process_group"), 1)
                  and native_child["process_group"] == native_child["pid"])
            check("original_install_binding",
                  original_install.get("status") == "INSTALLED"
                  and original_install.get("input_commit") == input_commit
                  and original_install.get("observer_sha256") == observer_sha
                  and original_install.get("verifier_sha256") == verifier_sha
                  and original_install.get("argv") == config["verifier_argv"]
                  and integer(original_install.get("pid"), 1)
                  and original_install["pid"] == native_child["pid"])
            check("original_build_start_binding",
                  original_start.get("argv") == config["build_argv"]
                  and original_start.get("cwd") == config["lean_directory"]
                  and type(original_start.get("verifier_line")) is int
                  and original_start["verifier_line"] == 307
                  and original_start.get("native_command_not_modified") is True)

        inspect("original_native_build_bindings", original_checks)

        def partial_checks():
            insist(type(config) is dict and type(setup_record) is dict
                   and type(install) is dict and type(start) is dict
                   and type(original_install) is dict,
                   "Partial installation/start or source records are absent")
            check("partial_install_binding",
                  install.get("status") == "INSTALLED"
                  and install.get("input_commit") == input_commit
                  and install.get("observer_sha256") == observer_sha
                  and install.get("config_sha256") == setup_record["config_sha256"]
                  and same_contract(install.get("contract"))
                  and install.get("python_version") == original_install.get("python_version")
                  and type(install.get("python_version")) is str
                  and bool(install["python_version"]))
            check("partial_install_source_receipt",
                  identity_shape(install.get("subprocess_source"), 262144)
                  and install["subprocess_source"]["bytes"] > 0)
            check("partial_install_semantics",
                  install.get("method_replacement") == "communicate forwarding wrapper"
                  and install.get("command_arguments_changed") is False
                  and install.get("read_return_bytes_changed") is False)
            check("partial_start_binding",
                  start.get("schema") == contract["schema"]
                  and start.get("input_commit") == input_commit
                  and start.get("config_sha256") == setup_record["config_sha256"]
                  and start.get("observer_sha256") == observer_sha
                  and start.get("verifier_sha256") == verifier_sha
                  and start.get("argv") == config["build_argv"]
                  and start.get("cwd") == config["lean_directory"]
                  and same_contract(start.get("contract"))
                  and start.get("native_command_not_modified") is True)
            check("partial_original_process_and_pipes",
                  integer(start.get("writer_pid"), 1)
                  and integer(start.get("build_pid"), 1)
                  and start["writer_pid"] == original_install.get("pid")
                  and start["writer_pid"] != start["build_pid"]
                  and integer(start.get("stdout_pipe_fd"))
                  and integer(start.get("stderr_pipe_fd"))
                  and start["stdout_pipe_fd"] != start["stderr_pipe_fd"])
            check("partial_prefix_semantics",
                  start.get("stream_semantics") ==
                  "Raw prefixes copied after original os.read returns. A killed build has no completeness claim.")

        inspect("partial_start_bindings", partial_checks)

        def completion_checks():
            insist(type(config) is dict and type(setup_record) is dict
                   and type(end) is dict and type(complete) is dict,
                   "END or original completed-return receipt is absent")
            check("complete_raw_copy_receipt",
                  end.get("schema") == contract["schema"]
                  and end.get("status") == "COMPLETE_RAW_COPY"
                  and end.get("complete_live_copy") is True
                  and end.get("communicate_returned") is True
                  and end.get("error") is None
                  and type(end.get("returncode")) is int)
            check("end_source_bindings",
                  end.get("input_commit") == input_commit
                  and end.get("config_sha256") == setup_record["config_sha256"]
                  and end.get("argv") == config["build_argv"]
                  and end.get("cwd") == config["lean_directory"])
            check("end_acceptance_limits",
                  end.get("completed_return_capture_still_required") is True
                  and end.get("native_result_not_modified") is True
                  and end.get("partial_prefix_is_acceptance") is False)
            check("original_completed_return_binding",
                  complete.get("status") == "COMPLETE"
                  and complete.get("complete") is True
                  and complete.get("input_commit") == input_commit
                  and complete.get("config_sha256") == setup_record["config_sha256"]
                  and complete.get("observer_sha256") == observer_sha
                  and complete.get("verifier_sha256") == verifier_sha
                  and complete.get("build_argv") == config["build_argv"]
                  and complete.get("cwd") == config["lean_directory"]
                  and type(complete.get("subprocess_count")) is int
                  and complete["subprocess_count"] == 1
                  and type(complete.get("returncode")) is int
                  and complete["returncode"] == end["returncode"]
                  and complete.get("native_result_not_modified") is True)
            streams = end.get("streams")
            returned = end.get("returned_text_utf8")
            insist(type(streams) is dict and set(streams) == {"stdout", "stderr"}
                   and type(returned) is dict and set(returned) == {"stdout", "stderr"},
                   "Complete stream maps must contain both original streams")
            for stream_name in ("stdout", "stderr"):
                row = streams[stream_name]
                insist(type(row) is dict, "Stream row must be an object")
                check("complete_raw_identity:" + stream_name,
                      stream_name in raw_identities
                      and row.get("sha256") == raw_identities[stream_name]["sha256"]
                      and type(row.get("bytes")) is int
                      and row["bytes"] == raw_identities[stream_name]["bytes"]
                      and integer(row.get("reads"), 1)
                      and row.get("eof") is True
                      and row.get("matches_original_communicate_raw_buffer") is True)
                check("complete_raw_text_mode:" + stream_name,
                      type(row.get("encoding")) is str
                      and 0 < len(row["encoding"]) <= 128
                      and row.get("errors") == "strict")
                check("returned_text_identity:" + stream_name,
                      identity_shape(returned[stream_name], stream_limit)
                      and returned[stream_name] == complete.get(stream_name))
            check("returned_text_total_bound",
                  sum(returned[name]["bytes"] for name in ("stdout", "stderr")) <= total_limit)

        inspect("complete_raw_copy_bindings", completion_checks)
        try:
            guard_time()
            fs = os.fstatvfs(out_fd)
            check("unchanged_free_space_floor", fs.f_bavail * fs.f_frsize >= floor_bytes)
            for (base_fd, relative), identity in seen.items():
                guard_time()
                parent_fd, name = open_parent(base_fd, relative)
                try:
                    info = os.stat(name, dir_fd=parent_fd, follow_symlinks=False)
                    insist(stat_identity(info) == identity,
                           "Evidence file changed before binding: " + relative)
                finally:
                    os.close(parent_fd)
            final_names = set()
            with os.scandir(partial_fd) as entries:
                for entry in entries:
                    guard_time()
                    final_names.add(entry.name)
                    insist(len(final_names) <= 6, "Partial output directory gained extra files")
            check("partial_directory_membership_stable", final_names == names)
            check("all_read_file_identities_stable", True)
            insist(directory_identity(os.fstat(partial_fd)) ==
                   directory_identity(os.stat("partial_build", dir_fd=out_fd,
                                              follow_symlinks=False)),
                   "Partial directory was replaced")
            insist(directory_identity(os.fstat(out_fd)) == directory_identity(output.lstat())
                   and not output.is_symlink(), "Owned output directory was replaced")
            check("owned_directories_stable", True)
            guard_time()
        except Exception as exc:
            note("final_evidence_identity_check", exc)
    except Exception as exc:
        note("inspection", exc)

    complete_ok = (bool(checks) and all(checks.values()) and not errors
                   and end_exists is True
                   and set(raw_identities) == {"stdout", "stderr"})
    if complete_ok:
        status = "PASS"
    elif end_exists is False and raw_identities:
        status = "PARTIAL_PREFIX_ONLY"
    else:
        status = "FAILED_OR_INCOMPLETE"
    failed_names = [name for name, passed in checks.items() if not passed]
    if failed_names:
        errors.append("Failed checks: " + ", ".join(failed_names)[:4096])
    result = {
        "schema": "aaec-partial-build-binding-v1",
        "status": status,
        "input_commit": input_commit,
        "usable_for_acceptance": False,
        "files": files,
        "checks": checks,
        "error": "; ".join(errors)[:8192] if errors else None,
        "native_receipt_sha256": files.get("canonical_verify/receipt.json", {}).get("sha256"),
        "original_setup_sha256": files.get("COMPLETE_BUILD_CAPTURE_SETUP.json", {}).get("sha256"),
        "source_files": source_files,
        "raw_stream_identities": raw_identities,
        "incomplete_inspection_reads": incomplete_reads,
        "raw_scope": "COMPLETE_RAW_COPY" if complete_ok else "PARTIAL_PREFIX_ONLY",
        "complete_live_copy": complete_ok,
        "completed_return_gate_still_required": True,
        "original_build_returncode": records.get("complete_build/CAPTURE_RECEIPT.json", {}).get("returncode"),
        "native_returncode": records.get("canonical_verify/receipt.json", {}).get("native_returncode"),
        "native_and_build_returncodes_have_distinct_scope": True,
        "fallback_setup_requested": setup is None,
        "fallback_native_requested": native is None,
        "inspection_deadline_seconds": 30,
        "inspection_seconds": time.monotonic() - begun,
        "limits": contract,
        "new_process_invocations": 0,
        "complete_build_files_written": 0,
        "canonical_verifier_changed": False,
        "native_resource_limits_changed": False,
    }
    try:
        insist(out_fd is not None, "No safe owned directory for the binding")
        insist(directory_identity(os.fstat(out_fd)) == directory_identity(output.lstat())
               and not output.is_symlink(), "Output directory changed before writing binding")
        encoded = (json.dumps(result, indent=2, sort_keys=True) + "\n").encode("utf-8")
        insist(len(encoded) <= record_limit, "Partial-build binding exceeds record bound")
        fd = os.open("PARTIAL_BUILD_BINDING.json", os.O_WRONLY | os.O_CREAT |
                     os.O_EXCL | os.O_NOFOLLOW, 0o600, dir_fd=out_fd)
        try:
            offset = 0
            while offset < len(encoded):
                amount = os.write(fd, encoded[offset:])
                insist(amount > 0, "Partial-build binding write made no progress")
                offset += amount
            os.fsync(fd)
            insist(os.fstat(fd).st_size == len(encoded), "Partial-build binding short write")
        finally:
            os.close(fd)
    finally:
        for fd in reversed(descriptors):
            os.close(fd)
    return result

def source_build_snapshot(m, stage):
    require(stage in ("before", "after"), "Invalid closure-source snapshot stage")
    started = time.monotonic()
    manifest_hash = digest(MANIFEST)
    require(m["fresh_source_build"] == FRESH_SOURCE_CONTRACT, "Fresh-source contract changed")
    contexts = m["source_dependencies"]
    closure = m["closure_source_files"]
    context_names = [row["module"] for row in contexts]
    require(len(context_names) == 120 and len(set(context_names)) == 120
            and not (set(context_names) & set(MODULES))
            and len(closure) == 170 and set(closure) == set(context_names) | set(MODULES),
            "Exact closure-source inventory changed")
    expected_rows = {row["module"]: row for row in contexts}
    for module in MODULES:
        expected_rows[module] = m["selected_source_records"][module]
    build = ROOT / FRESH_SOURCE_CONTRACT["project_build_directory"]
    ledger = ROOT / FRESH_SOURCE_CONTRACT["project_replay_ledger"]
    checks = {
        "exact_inventory": len(MODULES) == 50 and len(contexts) == 120 and len(closure) == 170,
        "project_lake_not_symlink": not (ROOT / "lean/.lake").is_symlink(),
        "cache_restore_not_reported": os.environ.get("AAEC_CACHE_MATCHED_KEY", "") == "",
    }
    records = {}
    for module in sorted(closure):
        row = closure[module]
        expected = expected_rows[module]
        source_path = "lean/" + module.replace(".", "/") + ".lean"
        require(row["path"] == source_path
                and all(row[key] == expected[key] for key in ("path", "git_blob", "sha256", "bytes")),
                "Closure source identity metadata changed: " + module)
        path = ROOT / source_path
        source_regular = path.is_file() and not path.is_symlink()
        source_size = path.stat().st_size if source_regular else None
        source_hash = digest(path) if source_regular and source_size == row["bytes"] else None
        object_path = build / "lib/lean" / (module.replace(".", "/") + ".olean")
        object_regular = object_path.is_file() and not object_path.is_symlink()
        object_size = object_path.stat().st_size if object_regular else None
        records[module] = {
            "source": {"path": source_path, "expected_sha256": row["sha256"],
                "observed_sha256": source_hash, "expected_bytes": row["bytes"],
                "observed_bytes": source_size, "regular": source_regular,
                "unchanged": source_regular and source_size == row["bytes"] and source_hash == row["sha256"]},
            "object": {"path": str(object_path.relative_to(ROOT)), "regular": object_regular,
                "bytes": object_size, "present": object_path.exists() or object_path.is_symlink(),
                "binary_identity_or_reuse_admitted": False},
        }
        if time.monotonic() - started > FRESH_SOURCE_CONTRACT["snapshot_wall_seconds"]:
            break
    checks["complete_source_snapshot"] = set(records) == set(closure)
    checks["all_source_bytes_exact"] = checks["complete_source_snapshot"] and all(
        row["source"]["unchanged"] for row in records.values())
    if stage == "before":
        checks["project_build_directory_absent"] = not build.exists() and not build.is_symlink()
        checks["project_replay_ledger_absent"] = not ledger.exists() and not ledger.is_symlink()
        checks["all_closure_objects_absent"] = checks["complete_source_snapshot"] and all(
            not row["object"]["present"] for row in records.values())
    else:
        checks["project_build_directory_regular"] = build.is_dir() and not build.is_symlink()
        checks["all_closure_objects_built"] = checks["complete_source_snapshot"] and all(
            row["object"]["regular"] and row["object"]["bytes"] > 0 for row in records.values())
    elapsed = time.monotonic() - started
    checks["snapshot_within_bound"] = elapsed <= FRESH_SOURCE_CONTRACT["snapshot_wall_seconds"]
    value = {"schema": "aaec-closure-source-build-snapshot-v1", "stage": stage,
        "status": "PASS" if all(checks.values()) else "FAILED_OR_INCOMPLETE",
        "input_commit": os.environ["GITHUB_SHA"], "manifest_sha256": manifest_hash,
        "comparison_baseline_commit": m["baseline_commit"],
        "protection_baseline_commit": m["protection_baseline"]["commit"],
        "selected_module_count": len(MODULES), "context_module_count": len(contexts),
        "closure_module_count": len(closure), "records": records, "checks": checks,
        "elapsed_seconds": elapsed, "snapshot_bound_is_cooperative": True,
        "build_directory_existed": build.exists() or build.is_symlink(),
        "replay_ledger_existed": ledger.exists() or ledger.is_symlink(),
        "project_cache_restored": False, "binary_reuse_admitted": False,
        "files_deleted": 0, "native_or_replay_calls_from_snapshot": 0}
    write_json("SOURCE_BUILD_" + stage.upper() + ".json", value)
    return value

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
    source_before = source_build_snapshot(m, "before")
    require(source_before["status"] == "PASS", "Project source build state is not fresh; preserve it and stop")
    native = bounded("canonical_verify", argv, env)
    source_after = source_build_snapshot(m, "after")
    partial_binding = inspect_partial_build_capture(capture_setup, native)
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
        "closure_sources_built_from_fresh_state": source_before["status"] == "PASS"
            and source_after["status"] == "PASS"
            and source_before["closure_module_count"] == source_after["closure_module_count"] == 170
            and len(source_before["records"]) == len(source_after["records"]) == 170,
        "partial_original_build_progress_copy": partial_binding.get("status") == "PASS"
            and partial_binding.get("usable_for_acceptance") is False,
        "canonical_pass": report.get("status") == "passed" and not report.get("errors"),
        "changed_mode": report.get("mode") == "changed" and report.get("base") == m["baseline_commit"],
        "exact_input_head": report.get("source_commit") == os.environ["GITHUB_SHA"],
        "fifty_selected_modules": report.get("requested_build_modules") == sorted(MODULES),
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
        "scope": "Fifty selected canonical modules and120 unchanged compiled-source contexts; all170 closure sources build from source, with zero imported binary reuse or repeated mathematical credit",
        "input_commit": os.environ["GITHUB_SHA"], "baseline_commit": m["baseline_commit"],
        "modules": MODULES, "module_bindings": module_bindings,
        "fresh_replays": replay.get("requested_replay_count"),
        "accepted_unchanged_replays": replay.get("accepted_unchanged_count"),
        "endpoint_axioms": axioms, "checks": checks,
        "fresh_source_build": {"contract": FRESH_SOURCE_CONTRACT,
            "before_status": source_before["status"], "after_status": source_after["status"],
            "closure_source_modules": 170, "selected_official_fresh_replays": len(MODULES),
            "context_official_replay_credit": 0, "binary_reuse_admitted": False},
        "fresh_source_build_receipts": {name: {"sha256": digest(OUT / name),
            "bytes": (OUT / name).stat().st_size}
            for name in ("SOURCE_BUILD_BEFORE.json", "SOURCE_BUILD_AFTER.json")},
        "complete_build_capture": capture_binding,
        "complete_build_capture_binding_sha256": digest(OUT / "COMPLETE_BUILD_CAPTURE_BINDING.json"),
        "partial_build_capture": partial_binding,
        "partial_build_capture_binding_sha256": digest(OUT / "PARTIAL_BUILD_BINDING.json"),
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
                     "complete_build/CAPTURE_ERROR.json", "partial_build/END.json",
                     "partial_build/ERROR.json", "kernel-replay-ok.before.json",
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
    if not (OUT / "PARTIAL_BUILD_BINDING.json").exists():
        inspect_partial_build_capture(None, None)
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
    partial_capture = binding.get("partial_build_capture", {})
    partial_names = {"partial_build/" + x for x in ("INSTALL.json", "START.json",
        "END.json", "stdout.raw", "stderr.raw")}
    capture_names = {"complete_build/" + x for x in ("config.json", "injection/sitecustomize.py",
        "INSTALL.json", "BUILD_START.json", "CAPTURE_RECEIPT.json", "build.stdout.log", "build.stderr.log")}
    final_checks = {
        "all_control_and_source_pins_unchanged": final_integrity,
        "accepted_binding": binding.get("status") == "PASS",
        "fresh_source_build_receipts_preserved": binding.get("fresh_source_build", {}).get("contract")
            == FRESH_SOURCE_CONTRACT
            and set(binding.get("fresh_source_build_receipts", {}))
                == {"SOURCE_BUILD_BEFORE.json", "SOURCE_BUILD_AFTER.json"}
            and all((OUT / rel).is_file() and not (OUT / rel).is_symlink()
                and (OUT / rel).stat().st_size == row.get("bytes")
                and digest(OUT / rel) == row.get("sha256")
                for rel, row in binding.get("fresh_source_build_receipts", {}).items()),
        "partial_build_capture_binding_unchanged": (OUT / "PARTIAL_BUILD_BINDING.json").is_file() and
            not (OUT / "PARTIAL_BUILD_BINDING.json").is_symlink() and
            digest(OUT / "PARTIAL_BUILD_BINDING.json") == binding.get("partial_build_capture_binding_sha256"),
        "partial_build_capture_preserved": partial_capture.get("status") == "PASS" and
            partial_capture.get("usable_for_acceptance") is False and
            partial_names <= set(partial_capture.get("files", {})) and
            not (OUT / "partial_build/ERROR.json").exists() and
            all((OUT / rel).is_file() and not (OUT / rel).is_symlink() and
                (OUT / rel).stat().st_size == row.get("bytes") and digest(OUT / rel) == row.get("sha256")
                for rel, row in partial_capture.get("files", {}).items()),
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
                 "COMPLETE_BUILD_CAPTURE_BINDING.json", "PARTIAL_BUILD_BINDING.json",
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

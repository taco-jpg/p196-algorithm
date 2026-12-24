"""Publish authenticated accepted50 evidence after metadata-only maintenance.
No compiler, Lake, kernel checker, or canonical verifier is invoked here.
"""
import hashlib, json, os, re, subprocess, sys, time
from pathlib import Path

REPO = Path.cwd().resolve()
ROOT = Path(os.environ["GATE_ROOT"])
CONFIG_BYTES = (ROOT / "INPUTS.json").read_bytes()
CFG = json.loads(CONFIG_BYTES)
assert hashlib.sha256(CONFIG_BYTES).hexdigest() == os.environ["INPUTS_SHA256"]
assert CFG["ready"] is True and CFG["mode"] == "publication-only"
SOURCE = CFG["original_source_commit"]
RETENTION = Path(CFG["retention_root"])
REPORT = Path(CFG["original_report"])
OUT = Path(CFG["publication_report"])
TEMP = Path(os.environ["RUNNER_TEMP"]).resolve()
AUDIT_ROOT = Path("/tmp/p196_frontier_accepted50_51635424665")
GIT_OPTIONS = ["-c", "core.packedGitWindowSize=16m", "-c", "core.packedGitLimit=64m"]

def need(condition, message):
    if not condition:
        raise RuntimeError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def read_json(path):
    return json.loads(Path(path).read_bytes())

def write_json(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")

def git(*args, check=True):
    return subprocess.run(["git"] + GIT_OPTIONS + list(args),
                          check=check, capture_output=True)

def git_bytes(ref, path):
    return git("show", ref + ":" + path).stdout

def check_bytes(path, pin):
    raw = Path(path).read_bytes()
    need(len(raw) == pin["bytes"] and sha(raw) == pin["sha256"],
         "File identity differs: " + str(path))
    return raw

def guard(initial=True):
    current = git("rev-parse", "HEAD").stdout.decode().strip()
    need(current == os.environ["GITHUB_SHA"], "Checkout source differs")
    need(os.environ["GITHUB_REF_NAME"] == CFG["branch"], "Temporary CI branch differs")
    need(git_bytes(current, (ROOT / "INPUTS.json").as_posix()) == CONFIG_BYTES,
         "Configuration differs from current Git source")
    for name, pin in CFG["support_files"].items():
        path = ROOT / name
        raw = check_bytes(path, pin)
        need(raw == git_bytes(current, path.as_posix()), "Support file is dirty")
    for name in ("lean", "tools"):
        need(git("rev-parse", "HEAD:" + name).stdout ==
             git("rev-parse", SOURCE + ":" + name).stdout,
             "Mathematical or canonical-tool tree changed: " + name)
    for path in CFG["protected_paths"]:
        old = git("show", SOURCE + ":" + path, check=False)
        if old.returncode:
            need(not Path(path).exists(), "Previously absent protected path appeared")
        else:
            need(Path(path).is_file() and Path(path).read_bytes() == old.stdout,
                 "Protected file changed: " + path)
    for path, pin in (CFG["metadata_repairs"].items() if initial else []):
        check_bytes(path, pin)
    need(not Path("lean/.lake").exists() and not Path("lean/.lake").is_symlink(),
         "Publication recovery must not install or modify a Lean cache")
    need(TEMP.is_absolute() and TEMP != REPO and not TEMP.is_relative_to(REPO),
         "Evidence temporary directory must be outside the checkout")
    return current

def historical_commits():
    commits = set(CFG["historical_commits"])
    for name in git("ls-files", "-z").stdout.decode().split("\0"):
        if name and Path(name).name == "source_manifest.json":
            manifest = read_json(name)
            source = manifest.get("verified_source_commit") or manifest.get("source_commit")
            if source is not None:
                need(isinstance(source, str) and re.fullmatch(r"[0-9a-f]{40}", source),
                     "Invalid pinned source manifest commit")
                commits.add(source)
    for commit in sorted(commits):
        if git("cat-file", "-e", commit + "^{commit}", check=False).returncode:
            subprocess.run(["git"] + GIT_OPTIONS +
                           ["fetch", "--no-tags", "--depth=1", "origin", commit], check=True)
    return sorted(commits)

def original_evidence():
    for path, pin in CFG["retained_evidence"].items():
        check_bytes(RETENTION / path, pin)
    run = read_json(RETENTION / "evidence/original-run.json")
    jobs = read_json(RETENTION / "evidence/original-jobs.json")["jobs"]
    job = next(j for j in jobs if j["id"] == CFG["original_job_id"])
    need(run["id"] == CFG["original_run_id"] and run["head_sha"] == SOURCE
         and run["status"] == "completed" and run["conclusion"] == "failure",
         "Original run outcome differs")
    need(job["run_id"] == run["id"]
         and job["status"] == "completed" and job["conclusion"] == "failure",
         "Original job outcome differs")
    steps = {s["number"]: s for s in job["steps"]}
    need([s["number"] for s in job["steps"] if s["conclusion"] == "failure"] == [28],
         "Original failure was not confined to later maintenance")
    for number, name in CFG["original_success_steps"].items():
        step = steps[int(number)]
        need(step["name"] == name and step["conclusion"] == "success",
             "Original successful proof/resource/artifact stage differs")
    original = json.loads(git_bytes(SOURCE, CFG["original_config_path"]))
    need(sha(git_bytes(SOURCE, CFG["original_config_path"])) == CFG["original_config_sha256"],
         "Original source configuration differs")
    v = read_json(RETENTION / "receipts/verification.json")
    bound = read_json(RETENTION / "receipts/cache-binding.json")
    resource = read_json(RETENTION / "receipts/resource-monitor.json")
    need(v["status"] == "passed" and v["source_commit"] == SOURCE and not v["errors"],
         "Original canonical acceptance differs")
    need(v["verification_script_sha256"] == sha(Path("tools/verify.py").read_bytes()),
         "Canonical verifier source changed")
    need(set(v["requested_build_modules"]) == set(bound["modules"])
         and len(bound["modules"]) == 50 and len(v["endpoint_audits"]) == 19,
         "Original selected coverage differs")
    replay = v["phases"]["kernel_replay"]
    need(replay["accepted_unchanged_count"] == 40 and replay["requested_replay_count"] == 10
         and len(replay["accepted_module_keys"]) == 50
         and v["phases"]["axioms"]["endpoint_entries_checked"] == 133,
         "Original replay or endpoint coverage differs")
    need(resource["status"] == "passed" and not resource["violations"]
         and resource["source_commit"] == SOURCE,
         "Original resource acceptance differs")
    return original, v, bound, resource

def authenticate_archives():
    need(not AUDIT_ROOT.exists() and not AUDIT_ROOT.is_symlink(),
         "The dedicated original-audit output directory must be absent")
    need(not AUDIT_ROOT.is_relative_to(REPO), "Audit directory overlaps checkout")
    AUDIT_ROOT.mkdir()
    completed = subprocess.run(
        ["python3", str(RETENTION / "reassemble.py"), "--output", str(AUDIT_ROOT)],
        capture_output=True, text=True, timeout=120)
    (TEMP / "w20-accepted50-byte-restore.log").write_text(completed.stdout + completed.stderr)
    need(completed.returncode == 0, "Original archive byte restoration failed")
    intake = read_json(RETENTION / "evidence/INTAKE.json")
    write_json(AUDIT_ROOT / "DOWNLOADS.json", intake["archive_pins"])
    checked = subprocess.run(["python3", str(RETENTION / "evidence/audit_intake.py")],
                             capture_output=True, text=True, timeout=120)
    (TEMP / "w20-accepted50-original-audit.log").write_text(checked.stdout + checked.stderr)
    need(checked.returncode == 0, "Original independent byte/key audit failed")
    for name in ("INTAKE.json", "actual-ledger.json", "all87-object-keys.json"):
        preserved = RETENTION / ("evidence/" + name if name == "INTAKE.json" else name)
        need((AUDIT_ROOT / name).read_bytes() == preserved.read_bytes(),
             "Reauthenticated original output differs: " + name)
    write_json(TEMP / "w20-accepted50-authentication.json",
               {"status": "original-bytes-and-selected-keys-authenticated",
                "source_commit": SOURCE, "run_id": CFG["original_run_id"],
                "audit_source_sha256": sha((RETENTION / "evidence/audit_intake.py").read_bytes()),
                "retention_commit": CFG["retention_commit"],
                "cache_installed": False, "ledger_modified": False,
                "new_lean_invocations": []})

def regenerate_reports():
    cfg, receipt, _, _ = original_evidence()
    replay = receipt["phases"]["kernel_replay"]
    require = need
    start, end = "<!-- w20-predecessor-integration:start -->", "<!-- w20-predecessor-integration:end -->"
    report_prefix = Path(cfg["output_report"]).relative_to("reports").as_posix()
    report_links = []
    for label, filename in (("Canonical receipt", "verification.json"),
                            ("Source manifest", "source_manifest.json"),
                            ("Actual cache binding", "cache-binding.json")):
        report_links.append("[" + label + "]" + "(" + report_prefix + "/" + filename + ")")
    for name in cfg["projects"]:
        path = Path("reports", name + ".md")
        text = path.read_text()
        if name in cfg["pending_projects"]:
            require(len(re.findall(r"^(?:Status:|UNCOMPILED:)", text, flags=re.M)) == 1,
                    "Pending report must have exactly one explicit status line: " + name)
            text = re.sub(r"^(?:Status:|UNCOMPILED:).*$", "Status: LEAN-VERIFIED for the registered endpoints and their stated hypotheses.", text, count=1, flags=re.M)
            text = re.sub(r"^# Source-only:\s*", "# ", text, count=1, flags=re.I)
        require(len(re.findall(r"^Status:", text, flags=re.M)) == 1,
                "Preserve exactly one report Status line: " + name)
        if start in text:
            require(end in text, "Incomplete prior integration report block.")
            before, rest = text.split(start, 1)
            _, after = rest.split(end, 1)
            text = before.rstrip() + "\n" + after.lstrip("\n")
        block = (start + "\n\n## Canonical predecessor integration\n\nVerification: source `" + receipt["source_commit"]
                 + "` against main `" + receipt["base"] + "` passed the unchanged canonical gate for " + str(cfg["counts"]["total"]["modules"]) + " selected modules, "
                 + str(cfg["counts"]["total"]["projects"]) + " groups and " + str(cfg["counts"]["total"]["endpoints"]) + " endpoints. "
                 + str(replay["accepted_unchanged_count"]) + " modules reused exact previously accepted object keys; " + str(replay["requested_replay_count"])
                 + " received fresh official replay. The37 prior module keys remain byte-identical. Their original mathematical run remains a whole-run failure followed by a separately successful maintenance publication. Thirteen additional selected source modules supply the additional28 endpoints; the independently accepted MovingNineTail leaf is retained with its actual saved object, ledger and resource provenance. The two Ports modules retain the exact keys authenticated by their original passed canonical receipt and actual objects; their original serialized ledger was unavailable and is not claimed to have been archived. Their later maintenance failure remains explicit. Two unchanged peer dependencies retain their exact original accepted object keys; no replay-ledger entries were synthesized for them. Current recognized compilation/replay invocations ran under one worker and6GiB virtual memory. Known prior-plus-failed-attempt-plus-current per-module costs satisfied the1200-second resource bound. The exact failed run51629277338 remains failed; its seven compiled fresh objects were restored as unaccepted and received their first official replays here, while three missing objects were built after the two reviewed proof-body repairs. All84 matching restored object identities and their measured failed-attempt costs were retained. Costs from failed sources without reusable objects remain separate history. Ports prior costs are conservative32-second and17-second bounds from the original complete log; that historical run used an8GiB limit, and its exact per-module replay time and replay RSS remain unknown. Two historical exact-key reuses retain explicitly unresolved earlier cost and received no new invocation; no zero lifetime cost is claimed. The predecessor-five no16 endpoint retains its explicit fourth-coordinate lower-bound premise. The unconditional endpoints remain limited to their exact stated bounds. All registered hypotheses remain explicit. No cap witness or P196 resolution is asserted.\n\n"
                 + " · ".join(report_links) + "\n\n" + end + "\n")
        path.write_text(text.rstrip() + "\n\n" + block)

def report_updates(final):
    label = "passed" if final else "pending"
    start = "<!-- accepted50-publication:start -->"
    end = "<!-- accepted50-publication:end -->"
    cfg, _, _, _ = original_evidence()
    for name in cfg["projects"]:
        path = Path("reports", name + ".md")
        text = path.read_text()
        need(len(re.findall(r"^Status:", text, flags=re.M)) == 1,
             "Expected one canonical report status: " + name)
        if start in text:
            need(text.count(start) == text.count(end) == 1,
                 "Malformed accepted50 publication block")
            before, tail = text.split(start, 1)
            _, after = tail.split(end, 1)
            text = before.rstrip() + "\n" + after.lstrip("\n")
        block = (
            start + "\n\n## Original accepted50 evidence and metadata recovery\n\n"
            "The original source a7842ebfc74bd383b390c66d07fd2092c1526cfc passed "
            "the unchanged canonical mathematical gate for 50 modules, 19 groups, "
            "and 133 endpoints, with 40 prior accepted-key reuses and 10 first official "
            "replays. Its resource gate also passed. Original run 51635424665 remains "
            "a whole-run failure because the later Ports checkpoint report-path audit "
            "failed. This separate publication-only maintenance is " + label + ". "
            "No Lean compilation, kernel replay, or verifier run is repeated here.\n\n"
            "The report's canonical integration text was regenerated with the exact "
            "original report formatter and authenticated raw receipts, because the "
            "original artifact did not include the generated Markdown reports. "
            "All original proof, resource, archive, and serialized-ledger bytes are "
            "preserved separately. The full87 closure keeps its original pre-acceptance "
            "partial-artifact label. No cap witness or P196 resolution is asserted.\n\n"
            "[Original canonical receipt](research/W20PredecessorIntegration/verification.json) · "
            "[Original resources](research/W20PredecessorIntegration/resource-monitor.json) · "
            "[Publication recovery](research/W20Accepted50Publication/publication.json)\n\n"
            + end + "\n")
        path.write_text(text.rstrip() + "\n\n" + block)

def mathematical_record():
    original, receipt, bound, resources = original_evidence()
    objects = read_json(RETENTION / "all87-object-keys.json")
    costs = bound["current_object_resource_costs"]
    keymap = receipt["phases"]["kernel_replay"]["accepted_module_keys"]
    resource_pin = dict(CFG["retained_evidence"]["receipts/resource-monitor.json"])
    resource_pin.update({"source_commit": SOURCE, "run_id": CFG["original_run_id"],
                         "job_id": CFG["original_job_id"],
                         "retention_commit": CFG["retention_commit"],
                         "path": (RETENTION / "receipts/resource-monitor.json").as_posix()})
    prior = {}
    for module, key in keymap.items():
        observation = objects[module]
        cost = costs[module]
        need(observation["actual_object_key"] == key == cost["actual_accepted_key"],
             "Object-bound resource key differs")
        prior[module] = {
            "module": module, "accepted_key": key,
            "olean_sha256": observation["olean_sha256"],
            "trace_sha256": observation["trace_sha256"],
            "compile_replay_seconds": cost["known_same_object_compile_replay_seconds"],
            "earlier_historical_cost_unknown": cost["earlier_historical_cost_unknown"],
            "resource_receipt_pin": resource_pin,
            "original_cost_breakdown": cost,
            "zero_lifetime_cost_inferred": False}
    return {
        "original_run": {"run_id": CFG["original_run_id"], "run_attempt": 1,
                         "job_id": CFG["original_job_id"], "source_commit": SOURCE,
                         "status": "completed", "conclusion": "failure",
                         "mathematical_stages": "success",
                         "canonical_mathematics": "passed", "resource_gate": "passed",
                         "later_failed_step": 28},
        "raw_receipts": {name: CFG["retained_evidence"]["receipts/" + name]
                         for name in CFG["raw_receipt_names"]},
        "accepted_module_keys": keymap,
        "current_object_resource_costs": costs,
        "prior_resource": prior,
        "counts": {"modules": 50, "projects": 19, "endpoints": 133,
                   "prior_keys_reused": 40, "first_official_replays": 10},
        "retention_commit": CFG["retention_commit"],
        "retention_root": RETENTION.as_posix(),
        "actual_serialized_ledger_sha256":
            CFG["retained_evidence"]["actual-ledger.json"]["sha256"],
        "source_registry_unchanged": True,
        "new_lean_invocations": [],
        "whole_original_run_reclassified": False}

def prepare():
    current = guard()
    fetched = historical_commits()
    original_evidence()
    authenticate_archives()
    REPORT.mkdir(parents=True, exist_ok=True)
    for name in CFG["raw_receipt_names"]:
        (REPORT / name).write_bytes((RETENTION / "receipts" / name).read_bytes())
    result = mathematical_record()
    result.update({"publication_source_commit": current,
                   "historical_commits_fetched": fetched,
                   "report_formatter_source_sha256": CFG["report_formatter_source_sha256"],
                   "markdown_reports_regenerated_from_original_formatter": True})
    write_json(OUT / "prepare.json", result)
    write_json(OUT / "publication.json", {
        "schema": "w20-original-math-publication-recovery-v1",
        "status": "maintenance-pending", "source_commit": current,
        "original_run": result["original_run"],
        "source_registry_unchanged": True, "new_lean_invocations": []})
    regenerate_reports()
    report_updates(False)
    print("Original accepted50 bytes and mathematical evidence authenticated; maintenance only.")

def maintenance(final):
    label = "final" if final else "first"
    commands = CFG["final_maintenance_commands"] if final else CFG["maintenance_commands"]
    log = TEMP / ("w20-accepted50-maintenance-" + label + ".log")
    record = {"stage": label, "commands": commands, "results": [], "status": "running"}
    target = log.with_suffix(".json")
    with log.open("w") as stream:
        for command in commands:
            stream.write("+ " + " ".join(command) + "\n")
            stream.flush()
            started = time.monotonic()
            completed = subprocess.run(command, stdout=subprocess.PIPE,
                                       stderr=subprocess.STDOUT, text=True, timeout=600)
            stream.write(completed.stdout)
            stream.flush()
            print(completed.stdout, end="", flush=True)
            record["results"].append({"command": command, "returncode": completed.returncode,
                                      "elapsed_seconds": time.monotonic() - started})
            if completed.returncode:
                record["status"] = "failed"
                record["log_sha256"] = sha(log.read_bytes())
                write_json(target, record)
                raise SystemExit(completed.returncode)
    record["status"] = "passed"
    record["log_sha256"] = sha(log.read_bytes())
    write_json(target, record)

def checked_maintenance(final):
    label = "final" if final else "first"
    commands = CFG["final_maintenance_commands"] if final else CFG["maintenance_commands"]
    log = TEMP / ("w20-accepted50-maintenance-" + label + ".log")
    result = read_json(log.with_suffix(".json"))
    need(result["status"] == "passed" and result["commands"] == commands
         and [row["command"] for row in result["results"]] == commands
         and all(row["returncode"] == 0 for row in result["results"])
         and result["log_sha256"] == sha(log.read_bytes()),
         "Required maintenance did not pass with the recorded commands")
    return result

def finalize():
    current = guard(False)
    prepared = read_json(OUT / "prepare.json")
    result = mathematical_record()
    need(prepared["publication_source_commit"] == current
         and prepared["accepted_module_keys"] == result["accepted_module_keys"]
         and prepared["current_object_resource_costs"] == result["current_object_resource_costs"]
         and prepared["prior_resource"] == result["prior_resource"],
         "Original mathematical evidence changed during publication")
    for name in CFG["raw_receipt_names"]:
        need((REPORT / name).read_bytes() == (RETENTION / "receipts" / name).read_bytes(),
             "Original raw receipt changed during maintenance")
    first = checked_maintenance(False)
    receipt = dict(result)
    receipt.update({
        "schema": "w20-original-math-publication-recovery-v1",
        "status": "maintenance-passed-original-math-preserved",
        "source_commit": current, "run_id": int(os.environ["GITHUB_RUN_ID"]),
        "run_attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
        "workflow": CFG["workflow"], "branch": CFG["branch"],
        "workflow_sha256": sha(Path(CFG["workflow"]).read_bytes()),
        "publication_script_sha256": sha((ROOT / "publication.py").read_bytes()),
        "inputs_sha256": sha(CONFIG_BYTES),
        "maintenance_commands": CFG["maintenance_commands"],
        "maintenance_results": first,
        "final_maintenance_commands": CFG["final_maintenance_commands"],
        "final_checks_required_before_publish": True,
        "publication_run_must_finish_successfully_for_reuse": True,
        "markdown_reports_regenerated_from_original_formatter": True,
        "report_formatter_source_sha256": CFG["report_formatter_source_sha256"],
        "archived_generated_markdown_claimed": False,
        "source_registry_unchanged": True, "new_lean_invocations": []})
    write_json(OUT / "publication.json", receipt)
    report_updates(True)
    print("Original accepted50 evidence retained; final maintenance validation follows.")

def publish():
    guard(False)
    checked_maintenance(True)
    receipt = read_json(OUT / "publication.json")
    need(receipt["status"] == "maintenance-passed-original-math-preserved",
         "Publication receipt is not ready")
    sys.path.insert(0, str(Path("tools").resolve()))
    from research_catalog import OUTPUTS
    original, _, _, _ = original_evidence()
    explicit = {(REPORT / name).as_posix() for name in CFG["raw_receipt_names"]}
    explicit |= {(OUT / name).as_posix() for name in ("prepare.json", "publication.json")}
    explicit |= {"reports/" + name + ".md" for name in original["projects"]}
    allowed = set(OUTPUTS) | {"docs/audit/checkpoint_audit.json",
                             "docs/audit/frozen_source_map.tsv"} | explicit
    for raw in git("status", "--porcelain", "--untracked-files=all", "-z").stdout.split(b"\0"):
        if raw:
            need(os.fsdecode(raw[3:]) in allowed,
                 "Unexpected publication working-tree change: " + os.fsdecode(raw))
    remote = git("ls-remote", "origin", "refs/heads/" + CFG["branch"]).stdout.decode().split()
    need(remote and remote[0] == os.environ["GITHUB_SHA"],
         "Temporary CI branch advanced; do not overwrite another contribution")
    git("config", "user.name", "github-actions[bot]")
    git("config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
    git("add", "--", *sorted(allowed))
    need(git("diff", "--cached", "--quiet", check=False).returncode == 1,
         "No publication evidence staged")
    staged = git("diff", "--cached", "--name-only").stdout.decode().splitlines()
    need(set(staged) <= allowed, "Unexpected staged publication path")
    git("commit", "-m", "Publish accepted50 evidence after metadata-only recovery [skip ci]")
    git("push", "origin", "HEAD:refs/heads/" + CFG["branch"])

if __name__ == "__main__":
    commands = {"prepare": prepare, "maintenance-first": lambda: maintenance(False),
                "finalize": finalize, "maintenance-final": lambda: maintenance(True),
                "publish": publish}
    need(len(sys.argv) == 2 and sys.argv[1] in commands,
         "Expected prepare|maintenance-first|finalize|maintenance-final|publish")
    commands[sys.argv[1]]()

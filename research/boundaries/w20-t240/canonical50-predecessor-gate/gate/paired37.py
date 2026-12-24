"""Authenticate original mathematical acceptance and separate maintenance recovery."""
import hashlib, json, os, re, runpy, subprocess, sys, tarfile
from pathlib import Path, PurePosixPath

HELPER_SHA256 = "b703aa6a160943c4c89d4a3d96ba636bb88287dce37cb9c04f6670709c4375a1"
ORIGINAL_SOURCE = "ccbf3ecfc80499ac180441c4b80ec8a8f921669d"
ORIGINAL_RUN = 51600787017
ORIGINAL_JOB = 159488750553
ORIGINAL_BRANCH = "research/494839-w20-downstream"
ORIGINAL_WORKFLOW = ".github/workflows/research-w20-downstream.yml"
RECOVERY_WORKFLOW = ".github/workflows/research-w20-publication.yml"
RETENTION_COMMIT = "ea894c51dddef0d651339c0dc5fbcb84a637d9d3"
RETENTION_ROOT = "research/checkpoints/494839-w20-temporal-cuts/accepted37"
EXPECTED_STEPS = {
  12: ("Run unchanged canonical selection under per-file resource supervision", "success"),
  17: ("Require exact selected coverage and per-file resource acceptance", "success"),
  18: ("Package accepted owned outputs and the actual saved ledger", "success"),
  19: ("Upload immutable compact accepted current build artifact", "success"),
  20: ("Record immutable accepted current artifact identity", "success"),
  21: ("Regenerate current14-output catalog and verify complete retained evidence", "failure"),
  22: ("Preserve successful evidence on the owned research branch", "skipped"),
  23: ("Preserve complete gate evidence even after failure", "success"),
}

def need(condition, message):
    if not condition:
        raise AssertionError(message)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def sha(path):
    return digest(Path(path).read_bytes())

def json_read(path):
    return json.loads(Path(path).read_bytes())

def write_json(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name("." + path.name + ".tmp-" + str(os.getpid()))
    created = False
    try:
        with temporary.open("x") as stream:
            created = True
            stream.write(json.dumps(value, indent=2, sort_keys=True) + "\n")
        os.replace(temporary, path)
    finally:
        if created and temporary.exists():
            temporary.unlink()

def settings():
    root = Path(os.environ["GATE_ROOT"])
    raw = (root / "INPUTS.json").read_bytes()
    need(digest(raw) == os.environ["INPUTS_SHA256"], "INPUTS hash differs")
    cfg = json.loads(raw)
    need(cfg["ready"] is True, "Unactivated configuration")
    accepted, paired = cfg["accepted37"], cfg["accepted37_publication"]
    need(accepted["source_commit"] == ORIGINAL_SOURCE and accepted["run_id"] == ORIGINAL_RUN,
         "Original mathematical run differs")
    need(paired["original_job_id"] == ORIGINAL_JOB, "Original job differs")
    need(paired["retained_commit"] == RETENTION_COMMIT
         and paired["retained_root"] == RETENTION_ROOT, "Immutable retention differs")
    need(accepted["branch"] == ORIGINAL_BRANCH and accepted["workflow"] == ORIGINAL_WORKFLOW,
         "Original branch/workflow differs")
    helper = root / paired["helper_path"]
    need(sha(helper) == HELPER_SHA256, "Original helper bytes changed")
    return cfg, paired, runpy.run_path(str(helper))

def git_bytes(commit, path):
    need(re.fullmatch(r"[0-9a-f]{40}", commit) is not None, "Invalid immutable commit")
    parts = PurePosixPath(path)
    need(not parts.is_absolute() and ".." not in parts.parts, "Invalid Git path")
    return subprocess.check_output(["git", "show", commit + ":" + path])

def fetch_commit(commit):
    need(re.fullmatch(r"[0-9a-f]{40}", commit) is not None, "Invalid immutable commit")
    if subprocess.run(["git", "cat-file", "-e", commit + "^{commit}"],
                      stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode:
        subprocess.run(["git", "fetch", "--no-tags", "origin", commit], check=True)
    need(subprocess.check_output(["git", "rev-parse", commit + "^{commit}"], text=True).strip()
         == commit, "Fetched commit differs")

def checked_retained(name, pin):
    data = git_bytes(RETENTION_COMMIT, RETENTION_ROOT + "/" + name)
    need(len(data) == pin["bytes"] and digest(data) == pin["sha256"],
         "Retained bytes differ: " + name)
    blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    need(blob == pin["git_blob"], "Retained Git identity differs: " + name)
    return data

def materialize_original():
    cfg, paired, helper = settings()
    fetch_commit(RETENTION_COMMIT)
    report = Path(cfg["accepted37"]["report"])
    report.mkdir(parents=True, exist_ok=True)
    for name, pin in cfg["accepted37"]["files"].items():
        data = checked_retained(name, pin)
        target = report / name
        need(not target.is_symlink(), "Receipt path is a symlink")
        if target.exists():
            need(target.read_bytes() == data, "Existing original receipt differs: " + name)
        else:
            target.write_bytes(data)
    return helper["evidence"]()

def current_sources(receipt, manifest, binding):
    need(Path("lean/lean-toolchain").read_text().strip() == receipt["toolchain"],
         "Toolchain differs")
    need(sha("tools/verify.py") == receipt["verification_script_sha256"],
         "Canonical verifier differs")
    need(sha("tools/lean_source.py") == receipt["verification_support_sha256"]["lean_source.py"],
         "Canonical parser differs")
    for path, pin in manifest["source_files"].items():
        need(Path(path).is_file() and not Path(path).is_symlink()
             and sha(path) == pin["sha256"] and Path(path).stat().st_size == pin["bytes"],
             "Accepted source differs: " + path)
    for project, entry in binding["projects"].items():
        need(json_read("lean/registry.d/" + project + ".json") == {project: entry},
             "Selected registry differs: " + project)
    for module, fingerprint in binding["current_import_closure_sha256"].items():
        path = Path("lean", *module.split(".")).with_suffix(".lean")
        need(path.is_file() and sha(path) == fingerprint, "Import source differs: " + module)

def original_run(helper, record):
    repo = os.environ["GITHUB_REPOSITORY"]
    run = helper["api"]("/repos/" + repo + "/actions/runs/" + str(ORIGINAL_RUN))
    need(run["status"] == "completed" and run["conclusion"] == "failure",
         "Original failure must remain explicit")
    need(run["head_sha"] == ORIGINAL_SOURCE and run["head_branch"] == ORIGINAL_BRANCH
         and run["run_attempt"] == record["run_attempt"] == 1 and run["event"] == "push"
         and run["path"].split("@", 1)[0] == ORIGINAL_WORKFLOW, "Original run identity differs")
    jobs = helper["api"]("/repos/" + repo + "/actions/runs/" + str(ORIGINAL_RUN)
                         + "/jobs?per_page=100")["jobs"]
    matches = [job for job in jobs if job["id"] == ORIGINAL_JOB]
    need(len(matches) == 1, "Original job missing or duplicated")
    job = matches[0]
    need(job["status"] == "completed" and job["conclusion"] == "failure",
         "Original job status differs")
    steps = {step["number"]: step for step in job["steps"]}
    need(sorted(n for n, step in steps.items() if step["conclusion"] == "failure") == [21],
         "Failure was not confined to maintenance")
    for n, (name, conclusion) in EXPECTED_STEPS.items():
        step = steps[n]
        need(step["name"] == name and step["status"] == "completed"
             and step["conclusion"] == conclusion, "Original accepted-stage evidence differs")
    return {"run_id": ORIGINAL_RUN, "job_id": ORIGINAL_JOB, "source_commit": ORIGINAL_SOURCE,
            "conclusion": "failure", "mathematical_stages": "success",
            "failure_stage": "post-acceptance repository maintenance",
            "steps": [steps[n] for n in sorted(EXPECTED_STEPS)]}

def prior_resources(receipt, source, binding):
    cfg, _, _ = settings()
    path = Path(cfg["accepted37"]["report"]) / "resource-monitor.json"
    measured = json_read(path)["module_totals_seconds"]
    result = {}
    for module, obj in source["objects"].items():
        old = binding["current_object_resource_costs"][module]
        value = measured.get(module, 0)
        need(old["actual_accepted_key"] == obj["accepted_key"]
             and old["recognized_current_compile_replay_seconds"] == value,
             "Object-bound resource receipt differs")
        need(0 <= value <= 1200, "Original resource budget exceeded")
        historic = old["same_as_authenticated_historical_key"]
        need(module in measured or historic, "Missing new-object resource measurement")
        result[module] = {
            "accepted_key": obj["accepted_key"], "olean_sha256": obj["olean_sha256"],
            "trace_sha256": obj["trace_sha256"], "compile_replay_seconds": value,
            "source_commit": ORIGINAL_SOURCE, "run_id": ORIGINAL_RUN,
            "resource_receipt": cfg["accepted37"]["files"]["resource-monitor.json"],
            "cost_scope": "original-run-only", "historical_object_reused": historic,
            "earlier_historical_cost_unknown": module not in measured,
        }
    return result

def verify_original_archive(source, helper):
    cfg, paired, _ = settings()
    archive_bytes = checked_retained("lake.tar.zst", paired["archive"])
    ledger_bytes = checked_retained("kernel-replay-ledger.json", paired["ledger"])
    need(digest(archive_bytes) == source["archive_sha256"]
         and len(archive_bytes) == source["archive_bytes"], "Original archive differs")
    temporary_root = Path(os.environ["RUNNER_TEMP"]).resolve()
    directory = temporary_root / "w20-paired37-original"
    need(not directory.is_symlink(), "Temporary archive directory redirects")
    directory.mkdir(parents=True, exist_ok=True)
    archive = directory / "lake.tar.zst"
    need(not archive.is_symlink(), "Archive path redirects")
    if archive.exists():
        need(archive.read_bytes() == archive_bytes, "Existing archive differs")
    else:
        archive.write_bytes(archive_bytes)
    manifest = helper["compact_manifest"](source)
    collected, seen = {}, set()
    with subprocess.Popen(["zstd", "-d", "-c", str(archive)], stdout=subprocess.PIPE) as process:
        try:
            with tarfile.open(fileobj=process.stdout, mode="r|") as packed:
                for member in packed:
                    name = PurePosixPath(member.name)
                    need(not name.is_absolute() and ".." not in name.parts
                         and name.as_posix() == member.name, "Unsafe archive member")
                    need(member.isfile() and member.name not in seen
                         and member.name in manifest["files"], "Unexpected archive member")
                    pin = manifest["files"][member.name]
                    need(member.size == pin["bytes"], "Archive member size differs")
                    stream = packed.extractfile(member)
                    need(stream is not None, "Unreadable archive member")
                    with stream:
                        data = stream.read()
                    need(len(data) == pin["bytes"] and digest(data) == pin["sha256"],
                         "Archive member bytes differ")
                    seen.add(member.name)
                    if member.name == manifest["ledger"] or member.name.endswith((".olean", ".trace")):
                        collected[member.name] = data
        finally:
            process.stdout.close()
        need(process.wait() == 0, "Archive decompression failed")
    need(seen == set(manifest["files"]), "Archive membership differs")
    need(collected[manifest["ledger"]] == ledger_bytes, "Retained actual ledger differs")
    ledger = json.loads(ledger_bytes)
    for module, obj in source["objects"].items():
        stem = ".lake/build/lib/lean/" + module.replace(".", "/")
        olean, trace = collected[stem + ".olean"], collected.get(stem + ".trace")
        key = hashlib.sha256(source["toolchain"].encode() + olean + (trace or b"")).hexdigest()
        need(digest(olean) == obj["olean_sha256"]
             and (digest(trace) if trace is not None else None) == obj["trace_sha256"],
             "Original object bytes differ")
        need(key == obj["accepted_key"] == ledger.get(module), "Actual saved ledger key differs")
    for name in ["artifact-source.json"] + sorted(source["evidence_sha256"]):
        data = Path(cfg["accepted37"]["report"], name).read_bytes()
        target = directory / name
        need(not target.is_symlink(), "Temporary receipt redirects")
        target.write_bytes(data)
    return directory, {
        "archive": paired["archive"], "ledger": paired["ledger"],
        "regular_members_checked": len(seen), "actual_keys_checked": len(source["objects"]),
        "ledger_entries": len(ledger), "ledger_modified": False,
    }

def authenticate_math():
    cfg, paired, helper = settings()
    receipt, manifest, binding, record, source = helper["evidence"]()
    current_sources(receipt, manifest, binding)
    original = original_run(helper, record)
    directory, archive = verify_original_archive(source, helper)
    return {"schema": 1, "status": "original-mathematical-acceptance-authenticated",
            "original_run": original, "modules": sorted(source["objects"]),
            "projects": sorted(binding["projects"]), "endpoint_count": 105,
            "accepted_module_keys": receipt["phases"]["kernel_replay"]["accepted_module_keys"],
            "prior_resource": prior_resources(receipt, source, binding),
            "raw_receipts": cfg["accepted37"]["files"], "archive": archive,
            "retained_commit": RETENTION_COMMIT, "retained_root": RETENTION_ROOT,
            "no_new_lean_invocation": True}, directory

def authenticate_recovery():
    cfg, paired, helper = settings()
    recovery = paired["recovery"]
    need(recovery["ready"] is True, "Publication recovery is not yet accepted")
    fetch_commit(recovery["receipt_commit"])
    raw = git_bytes(recovery["receipt_commit"], recovery["receipt_path"])
    pin = recovery["receipt"]
    need(len(raw) == pin["bytes"] and digest(raw) == pin["sha256"], "Recovery receipt differs")
    record = json.loads(raw)
    need(record["schema"] == "w20-original-math-publication-recovery-v1"
         and record["status"] == "maintenance-passed-original-math-preserved",
         "Recovery receipt status differs")
    need(record["source_commit"] == recovery["source_commit"]
         and record["run_id"] == recovery["run_id"] and record["run_attempt"] == recovery["run_attempt"],
         "Recovery run receipt differs")
    need(record["original_run"]["source_commit"] == ORIGINAL_SOURCE
         and record["original_run"]["run_id"] == ORIGINAL_RUN
         and record["original_run"]["conclusion"] == "failure"
         and record["original_run"]["mathematical_stages"] == "success",
         "Original failure was relabeled")
    need(record["raw_receipts"] == cfg["accepted37"]["files"]
         and record["new_lean_invocations"] == []
         and record["source_registry_unchanged"] is True,
         "Recovery changed mathematical evidence")
    need(record["workflow"] == RECOVERY_WORKFLOW, "Recovery workflow differs")
    need(record["maintenance_commands"] == paired["maintenance_commands"],
         "Recovery maintenance commands differ")
    repo = os.environ["GITHUB_REPOSITORY"]
    run = helper["api"]("/repos/" + repo + "/actions/runs/" + str(recovery["run_id"]))
    need(run["status"] == "completed" and run["conclusion"] == "success",
         "Separate maintenance recovery has not succeeded")
    need(run["head_sha"] == recovery["source_commit"]
         and run["head_branch"] == ORIGINAL_BRANCH and run["run_attempt"] == recovery["run_attempt"]
         and run["path"].split("@", 1)[0] == RECOVERY_WORKFLOW and run["event"] == "push",
         "Recovery workflow identity differs")
    workflow = git_bytes(recovery["source_commit"], RECOVERY_WORKFLOW)
    need(digest(workflow) == recovery["workflow_sha256"], "Recovery workflow bytes differ")
    parents = subprocess.check_output(["git", "rev-list", "--parents", "-n", "1",
                                      recovery["receipt_commit"]], text=True).split()
    need(parents == [recovery["receipt_commit"], recovery["source_commit"]],
         "Recovery publication commit does not directly follow its source")
    return record

def provenance():
    result, _ = authenticate_math()
    recovery = authenticate_recovery()
    need(result["accepted_module_keys"] == recovery["accepted_module_keys"]
         and result["prior_resource"] == recovery["prior_resource"],
         "Recovery mathematical/object/resource identity differs")
    result["status"] = "paired-mathematical-and-maintenance-provenance-authenticated"
    result["publication_recovery"] = settings()[1]["recovery"]
    return result

def plan():
    materialize_original()
    result = provenance()
    directory = Path(os.environ["RUNNER_TEMP"]).resolve() / "w20-paired37-original"
    write_json(Path(os.environ["RUNNER_TEMP"], "w20-paired37-provenance.json"), result)
    settings()[2]["output"](required="true", directory=str(directory))
    print("Original failed run and successful separate publication are both authenticated.")

def install(directory):
    result = provenance()
    expected = Path(os.environ["RUNNER_TEMP"]).resolve() / "w20-paired37-original"
    need(Path(directory).resolve() == expected and not Path(directory).is_symlink(),
         "Intake directory differs from authenticated materialization")
    helper = settings()[2]
    helper["install"](str(expected))
    result["status"] = "paired-accepted37-intake-complete"
    result["actual_helper_intake"] = json_read(Path(os.environ["RUNNER_TEMP"],
                                                   "w20-accepted37-cache-intake.json"))
    write_json(Path(os.environ["RUNNER_TEMP"], "w20-paired37-cache-intake.json"), result)

if __name__ == "__main__":
    if sys.argv[1:] == ["plan"]:
        plan()
    elif len(sys.argv) == 3 and sys.argv[1] == "install":
        install(sys.argv[2])
    else:
        raise SystemExit("usage: paired37.py plan | install DIRECTORY")

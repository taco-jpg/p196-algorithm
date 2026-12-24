#!/usr/bin/env python3
"""Isolated canonical MovingNineTail verification and authentic evidence preservation."""
import hashlib, importlib.util, json, os, pathlib, runpy, shutil, subprocess, sys, tarfile, time, urllib.request

ROOT = pathlib.Path.cwd().resolve()
GATE = pathlib.Path(__file__).resolve().parent
EVIDENCE = pathlib.Path(os.environ["RUNNER_TEMP"]) / "w20-nine"
CFG_PATH = GATE / "INPUTS.json"
CFG = json.loads(CFG_PATH.read_text())
MODULE = CFG["module"]

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def filehash(path):
    return digest(path.read_bytes())

def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)

def write_json(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")

def load_json(path):
    return json.loads(path.read_text())

def source_guard():
    assert CFG["schema"] == "p196.moving-nine-canonical.v1"
    assert CFG["repository"] == os.environ["GITHUB_REPOSITORY"]
    assert CFG["branch"] == os.environ["GITHUB_REF_NAME"]
    assert filehash(CFG_PATH) == os.environ["INPUTS_SHA256"]
    assert CFG_PATH.read_bytes() == git("show", "HEAD:" + str(CFG_PATH.relative_to(ROOT)))
    commit = git("rev-parse", "HEAD").decode().strip()
    assert commit == os.environ["GITHUB_SHA"]
    assert CFG["limits"] == {"memory_bytes": 6442450944, "invocation_seconds": 1200,
                              "module_seconds": 1200, "lean_workers": 1,
                              "replay_workers": 1, "replay_batch": 1}
    assert sorted(CFG["allowed_axioms"]) == ["Classical.choice", "Quot.sound", "propext"]
    for relative in CFG["protected_paths"]:
        base = subprocess.run(["git", "show", CFG["base"] + ":" + relative],
                              cwd=ROOT, capture_output=True)
        path = ROOT / relative
        if base.returncode:
            assert not path.exists(), relative
        else:
            assert path.read_bytes() == base.stdout, relative
    for relative, item in CFG["source_files"].items():
        path = ROOT / relative
        assert filehash(path) == item["sha256"], relative
        assert path.read_bytes() == git("show", "HEAD:" + relative), relative
    for name, item in CFG["support_files"].items():
        path = GATE / name
        assert filehash(path) == item["sha256"], name
        assert path.read_bytes() == git("show", "HEAD:" + str(path.relative_to(ROOT))), name
    for module, item in CFG["dependencies"].items():
        path = ROOT / item["path"]
        assert filehash(path) == item["sha256"], module
        assert path.read_bytes() == git("show", CFG["base"] + ":" + item["path"]), module
    sys.path.insert(0, str(ROOT / "tools"))
    import research_catalog
    from lean_source import imports as source_imports
    pending = list(source_imports((ROOT / ("lean/" + MODULE.replace(".", "/") + ".lean")).read_text()))
    found = set()
    while pending:
        module = pending.pop()
        if not module.startswith("P196.") or module in found:
            continue
        found.add(module)
        path = ROOT / ("lean/" + module.replace(".", "/") + ".lean")
        assert path.is_file(), module
        pending.extend(source_imports(path.read_text()))
    assert found == set(CFG["dependencies"]), sorted(found)
    changed = git("diff", "--name-only", "--no-renames", CFG["base"], "HEAD").decode().splitlines()
    allowed = set(CFG["source_files"]) | {CFG["workflow"], CFG["report"]}
    allowed.update(research_catalog.OUTPUTS)
    for path in changed:
        assert path in allowed or path.startswith(str(GATE.parent.relative_to(ROOT)) + "/") or path.startswith(CFG["receipt_root"] + "/"), path
    EVIDENCE.mkdir(parents=True, exist_ok=True)
    return commit

def helper_api(history):
    helper = GATE / "w20_accepted_cache.py"
    assert filehash(helper) == CFG["support_files"][helper.name]["sha256"]
    os.chdir(history)
    try:
        return runpy.run_path(str(helper))
    finally:
        os.chdir(ROOT)

def plan():
    commit = source_guard()
    history = pathlib.Path(os.environ["RUNNER_TEMP"]) / "w20-nine-history"
    assert not history.exists()
    assert not (ROOT / "lean/.lake").exists()
    subprocess.run(["git", "worktree", "add", "--detach", str(history),
                    CFG["history"]["receipt_commit"]], cwd=ROOT, check=True)
    assert not (history / "lean/.lake").exists()
    api = helper_api(history)
    os.chdir(history)
    try:
        receipt, manifest, binding, record, source = api["evidence"]()
        h = CFG["history"]
        assert record["artifact_id"] == h["artifact_id"] and record["run_id"] == h["run_id"]
        assert record["source_commit"] == h["source_commit"]
        assert str(record["artifact_digest"]).removeprefix("sha256:") == h["artifact_digest"]
        assert source["archive_sha256"] == h["archive_sha256"]
        api["plan"]()
    finally:
        os.chdir(ROOT)
    write_json(EVIDENCE / "plan.json", {"source_commit": commit, "history": str(history),
                "inputs_sha256": filehash(CFG_PATH), "historical": CFG["history"]})

def object_info(module):
    lake = ROOT / "lean/.lake"
    stem = lake / "build/lib/lean" / module.replace(".", "/")
    result = {}
    for suffix in (".olean", ".ilean", ".trace"):
        path = stem.with_name(stem.name + suffix)
        assert path.is_file() and path.resolve().is_relative_to(lake.resolve()), str(path)
        result[suffix] = {"sha256": filehash(path), "bytes": path.stat().st_size}
    h = hashlib.sha256((ROOT / "lean/lean-toolchain").read_text().strip().encode())
    h.update(stem.with_name(stem.name + ".olean").read_bytes())
    h.update(stem.with_name(stem.name + ".trace").read_bytes())
    result["computed_key"] = h.hexdigest()
    return result

def install():
    commit = source_guard()
    plan_data = load_json(EVIDENCE / "plan.json")
    assert plan_data["source_commit"] == commit
    history = pathlib.Path(plan_data["history"])
    api = helper_api(history)
    os.chdir(history)
    try:
        installer = api["install"]
        installer(str(pathlib.Path(os.environ["RUNNER_TEMP"]) / "w20-nine-download"))
    finally:
        os.chdir(ROOT)
    source, destination = history / "lean/.lake", ROOT / "lean/.lake"
    assert source.is_dir() and not source.is_symlink() and not destination.exists()
    assert source.stat().st_dev == destination.parent.stat().st_dev
    source.rename(destination)
    ledger_path = destination / "kernel-replay-ok.json"
    assert ledger_path.is_file() and not ledger_path.is_symlink()
    ledger = load_json(ledger_path)
    assert MODULE not in ledger
    for sub in ("build/lib/lean", "build/ir"):
        stem = destination / sub / MODULE.replace(".", "/")
        assert not list(stem.parent.glob(stem.name + ".*")), str(stem)
    dependencies = {}
    for module, item in CFG["dependencies"].items():
        assert (history / item["path"]).read_bytes() == (ROOT / item["path"]).read_bytes(), module
        record = object_info(module)
        assert ledger.get(module) == record["computed_key"], module
        record["actual_saved_ledger_key"] = ledger[module]
        record["source_sha256"] = item["sha256"]
        dependencies[module] = record
    shutil.copyfile(ledger_path, EVIDENCE / "ledger-before.json")
    intake = pathlib.Path(os.environ["RUNNER_TEMP"]) / "w20-main-cache-intake.json"
    assert intake.is_file()
    shutil.copyfile(intake, EVIDENCE / "historical-intake.json")
    write_json(EVIDENCE / "inputs.json", {"status": "AUTHENTICATED_HISTORICAL_DEPENDENCIES",
        "source_commit": commit, "module": MODULE, "source_files": CFG["source_files"],
        "dependencies": dependencies, "actual_ledger_sha256": filehash(ledger_path),
        "history": CFG["history"], "helper_sha256": CFG["support_files"]["w20_accepted_cache.py"]["sha256"]})

def accept():
    commit = source_guard()
    inputs = load_json(EVIDENCE / "inputs.json")
    receipt = load_json(EVIDENCE / "verification.json")
    runtime = load_json(EVIDENCE / "resource.json")
    exits = load_json(EVIDENCE / "canonical-exit.json")
    assert exits["monitor_wrapper_exit"] == exits["logging_exit"] == 0
    assert exits["output_persistence_complete"] and exits["log_sha256"] == filehash(EVIDENCE / "canonical.log")
    command = ["python3", "tools/verify.py", "--changed", CFG["base"], "--report-json",
               str(EVIDENCE / "verification.json")]
    assert inputs["source_commit"] == receipt["source_commit"] == runtime["source_commit"] == commit
    assert receipt["status"] == "passed" and receipt["errors"] == []
    assert receipt["mode"] == "changed" and receipt["base"] == CFG["base"]
    assert receipt["toolchain"] == "leanprover/lean4:v4.19.0"
    assert receipt["verification_script_sha256"] == filehash(ROOT / "tools/verify.py")
    assert receipt["verification_support_sha256"]["lean_source.py"] == filehash(ROOT / "tools/lean_source.py")
    assert receipt["requested_build_modules"] == [MODULE]
    assert receipt["requested_audit_projects"] == [CFG["project"]]
    assert sorted(receipt["allowed_axioms"]) == CFG["allowed_axioms"]
    assert receipt["source_modules_sha256"][MODULE] == CFG["source_files"]["lean/" + MODULE.replace(".", "/") + ".lean"]["sha256"]
    for name in ("rules", "build", "kernel_replay", "axioms"):
        assert receipt["phases"][name]["status"] == "passed", name
    build = receipt["phases"]["build"]
    replay = receipt["phases"]["kernel_replay"]
    assert build["returncode"] == 0 and build["selected_module_count"] == 1
    assert replay["module_count"] == replay["requested_replay_count"] == replay["batch_size"] == 1
    assert replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
    assert replay["errors"] == []
    assert receipt["phases"]["axioms"]["endpoint_entries_checked"] == 2
    audit = receipt["endpoint_audits"][CFG["project"]]
    assert audit["requested"] == CFG["endpoints"]
    assert set(audit["observed_axioms"]) == set(CFG["endpoints"])
    assert all(set(values) <= set(CFG["allowed_axioms"]) for values in audit["observed_axioms"].values())
    assert runtime["status"] == "passed" and runtime["canonical_returncode"] == 0
    assert runtime["violations"] == [] and runtime["command"] == command
    assert runtime["monitor_sha256"] == CFG["support_files"]["resource_monitor.py"]["sha256"]
    assert runtime["canonical_verifier_sha256"] == filehash(ROOT / "tools/verify.py")
    assert runtime["invocation_limit_seconds"] == runtime["module_limit_seconds"] == 1200
    assert runtime["memory_limit_bytes"] == 6442450944
    assert runtime["worker_environment"] == {"LEAN_NUM_THREADS": "1", "KERNEL_REPLAY_JOBS": "1",
        "KERNEL_REPLAY_BATCH_SIZE": "1", "KERNEL_REPLAY_CHUNK_SIZE": "1"}
    assert all(0 <= value < 1200 for value in runtime["module_totals_seconds"].values())
    target_invocations = [x for x in runtime["invocations"] if x.get("module") == MODULE]
    assert {"compile", "replay"} <= {x["kind"] for x in target_invocations}
    assert all(x["end_boot_seconds"] is not None for x in target_invocations)
    assert 0 < runtime["module_totals_seconds"][MODULE] < 1200
    ledger = load_json(ROOT / "lean/.lake/kernel-replay-ok.json")
    actual = object_info(MODULE)
    assert ledger.get(MODULE) == actual["computed_key"]
    assert replay["accepted_module_keys"] == {MODULE: ledger[MODULE]}
    for module, old in inputs["dependencies"].items():
        now = object_info(module)
        assert {key: old[key] for key in now} == now, module
        assert ledger.get(module) == old["actual_saved_ledger_key"], module
    acceptance = {"schema": "p196.moving-nine-acceptance.v1", "status": "passed",
        "source_commit": commit, "base": CFG["base"], "module": MODULE,
        "source_sha256": receipt["source_modules_sha256"][MODULE],
        "object": actual, "actual_saved_ledger_key": ledger[MODULE],
        "canonical_receipt_sha256": filehash(EVIDENCE / "verification.json"),
        "resource_receipt_sha256": filehash(EVIDENCE / "resource.json"),
        "module_compile_replay_seconds": runtime["module_totals_seconds"][MODULE],
        "endpoints": audit, "dependencies": inputs["dependencies"],
        "scope": "Changed-only canonical verification of one new module and two endpoints. No P196 decision."}
    write_json(EVIDENCE / "acceptance.json", acceptance)
    print(json.dumps(acceptance, sort_keys=True))

def package():
    commit = source_guard()
    bundle = EVIDENCE / "bundle"
    assert not bundle.exists()
    bundle.mkdir()
    raw_sources = bundle / "sources"
    source_hashes = {}
    for relative in list(CFG["source_files"]) + [x["path"] for x in CFG["dependencies"].values()]:
        src = ROOT / relative
        dst = raw_sources / relative
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dst)
        source_hashes[relative] = {"sha256": filehash(dst), "bytes": dst.stat().st_size}
    shutil.copyfile(CFG_PATH, bundle / "configuration.json")
    for name in CFG["support_files"]:
        shutil.copyfile(GATE / name, bundle / name)
    evidence_hashes, missing = {}, []
    for name in ("plan.json", "historical-intake.json", "inputs.json", "ledger-before.json",
                 "verification.json", "resource.json", "acceptance.json", "canonical.log",
                 "canonical-exit.json"):
        src = EVIDENCE / name
        if src.is_file():
            shutil.copyfile(src, bundle / name)
            evidence_hashes[name] = {"sha256": filehash(src), "bytes": src.stat().st_size}
        else:
            missing.append(name)
    members = {}
    lake = ROOT / "lean/.lake"
    authenticated = (EVIDENCE / "inputs.json").is_file()
    if authenticated:
        for module in [MODULE] + sorted(CFG["dependencies"]):
            for sub in ("build/lib/lean", "build/ir"):
                stem = lake / sub / module.replace(".", "/")
                for path in sorted(stem.parent.glob(stem.name + ".*")):
                    real = path.resolve(strict=True)
                    assert real.is_relative_to(lake.resolve()) and real.is_file(), str(path)
                    relative = str(path.relative_to(ROOT / "lean"))
                    members[relative] = {"sha256": filehash(real), "bytes": real.stat().st_size}
        ledger = lake / "kernel-replay-ok.json"
        if ledger.is_file():
            assert not ledger.is_symlink()
            members[".lake/kernel-replay-ok.json"] = {"sha256": filehash(ledger), "bytes": ledger.stat().st_size}
    archive = bundle / "accepted-or-partial-objects.tar.gz"
    with tarfile.open(archive, "w:gz", dereference=True) as tar:
        for relative in sorted(members):
            tar.add(ROOT / "lean" / relative, arcname=relative, recursive=False)
    with tarfile.open(archive, "r:gz") as tar:
        entries = tar.getmembers()
        assert len(entries) == len(members) and {x.name for x in entries} == set(members)
        for entry in entries:
            assert entry.isfile()
            raw = tar.extractfile(entry).read()
            assert digest(raw) == members[entry.name]["sha256"] and len(raw) == members[entry.name]["bytes"]
    for relative, item in members.items():
        assert filehash(ROOT / "lean" / relative) == item["sha256"]
    for relative, item in source_hashes.items():
        assert filehash(ROOT / relative) == item["sha256"]
    accepted = load_json(EVIDENCE / "acceptance.json") if (EVIDENCE / "acceptance.json").is_file() else None
    manifest = {"schema": "p196.moving-nine-output-bundle.v1",
        "status": "accepted" if accepted and accepted["status"] == "passed" else "partial-no-acceptance",
        "source_commit": commit, "run_id": int(os.environ["GITHUB_RUN_ID"]),
        "run_attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
        "inputs_sha256": filehash(CFG_PATH), "configuration_file": "configuration.json",
        "sources": source_hashes, "source_files": source_hashes,
        "evidence": evidence_hashes, "missing_evidence": missing,
        "archive": {"name": archive.name, "sha256": filehash(archive), "bytes": archive.stat().st_size,
                    "members": members},
        "acceptance": accepted,
        "limits": "Missing acceptance or resource evidence grants no replay or resource credit. The ledger is copied unchanged; no key is manufactured."}
    write_json(bundle / "manifest.json", manifest)
    artifact_paths = [str(p.relative_to(bundle)).casefold() for p in bundle.rglob("*") if p.is_file()]
    assert len(artifact_paths) == len(set(artifact_paths)), "Case-insensitive artifact path collision"
    print(json.dumps({"bundle_status": manifest["status"], "members": len(members),
                      "archive_sha256": manifest["archive"]["sha256"]}, sort_keys=True))

def publish():
    commit = source_guard()
    accepted = load_json(EVIDENCE / "acceptance.json")
    manifest = load_json(EVIDENCE / "bundle/manifest.json")
    assert accepted["status"] == "passed" and manifest["status"] == "accepted"
    assert accepted["source_commit"] == manifest["source_commit"] == commit
    artifact_name = "w20-nine-tail-" + os.environ["GITHUB_RUN_ID"] + "-" + os.environ["GITHUB_RUN_ATTEMPT"]
    url = "https://api.github.com/repos/" + CFG["repository"] + "/actions/runs/" + os.environ["GITHUB_RUN_ID"] + "/artifacts"
    artifact = None
    for attempt in range(6):
        request = urllib.request.Request(url, headers={"Authorization": "Bearer " + os.environ["GITHUB_TOKEN"],
            "Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28"})
        with urllib.request.urlopen(request, timeout=30) as response:
            rows = json.load(response)["artifacts"]
        matches = [x for x in rows if x["name"] == artifact_name and not x["expired"]]
        if matches:
            assert len(matches) == 1
            artifact = matches[0]
            break
        time.sleep(5)
    assert artifact is not None
    assert artifact["workflow_run"]["head_sha"] == commit
    record = {"schema": "p196.moving-nine-artifact.v1", "source_commit": commit,
        "run_id": int(os.environ["GITHUB_RUN_ID"]), "run_attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
        "artifact_id": artifact["id"], "artifact_name": artifact_name, "artifact_digest": artifact["digest"],
        "artifact_size_in_bytes": artifact["size_in_bytes"],
        "archive_sha256": manifest["archive"]["sha256"],
        "manifest_sha256": filehash(EVIDENCE / "bundle/manifest.json"),
        "canonical_receipt_sha256": filehash(EVIDENCE / "verification.json"),
        "resource_receipt_sha256": filehash(EVIDENCE / "resource.json"),
        "actual_ledger_key": accepted["actual_saved_ledger_key"]}
    destination = ROOT / CFG["receipt_root"]
    destination.mkdir(parents=True, exist_ok=True)
    for name in ("verification.json", "resource.json", "acceptance.json", "inputs.json", "canonical-exit.json"):
        shutil.copyfile(EVIDENCE / name, destination / name)
    shutil.copyfile(EVIDENCE / "bundle/manifest.json", destination / "manifest.json")
    write_json(destination / "artifact.json", record)
    report = ROOT / CFG["report"]
    raw = report.read_text()
    assert raw.count("Status:") == 1
    lines = raw.splitlines()
    lines = ["Status: LEAN-VERIFIED; changed-only canonical build, official replay and two standard-axiom audits at " + commit + "."
             if line.startswith("Status:") else line for line in lines]
    report.write_text("\n".join(lines) + "\n")
    for command in (["python3", "tools/research_catalog.py", "--write"],
                    ["python3", "tools/research_catalog.py", "--check"],
                    ["python3", "tools/check_references.py", "--check"],
                    ["python3", "tools/audit_checkpoints.py", "--check"],
                    ["python3", "tools/audit_preservation.py", "--check"]):
        subprocess.run(command, cwd=ROOT, check=True)
    sys.path.insert(0, str(ROOT / "tools"))
    import research_catalog
    explicit = [CFG["report"]] + [str(p.relative_to(ROOT)) for p in destination.iterdir() if p.is_file()]
    subprocess.run(["git", "add", "--"] + explicit + list(research_catalog.OUTPUTS), cwd=ROOT, check=True)
    staged = git("diff", "--cached", "--name-only").decode().splitlines()
    assert set(staged) <= set(explicit) | set(research_catalog.OUTPUTS)
    remote = git("ls-remote", "--heads", "origin", CFG["branch"]).decode().split()
    assert remote and remote[0] == commit, "Branch moved; immutable artifact remains available."
    subprocess.run(["git", "config", "user.name", "github-actions[bot]"], cwd=ROOT, check=True)
    subprocess.run(["git", "config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com"], cwd=ROOT, check=True)
    subprocess.run(["git", "commit", "-m", "Verify isolated MovingNineTail canonical leaf [skip ci]"], cwd=ROOT, check=True)
    subprocess.run(["git", "push", "origin", "HEAD:refs/heads/" + CFG["branch"]], cwd=ROOT, check=True)
    print(json.dumps(record, sort_keys=True))

if __name__ == "__main__":
    if len(sys.argv) != 2 or sys.argv[1] not in {"plan", "install", "accept", "package", "publish"}:
        raise SystemExit("Expected plan, install, accept, package or publish")
    globals()[sys.argv[1]]()

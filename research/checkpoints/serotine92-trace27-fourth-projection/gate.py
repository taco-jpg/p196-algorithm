#!/usr/bin/env python3
"""Complete one strict imported audit using the original successful build and replay."""
import argparse, hashlib, json, os, pathlib, re, resource, shutil, signal, subprocess, tarfile, time, traceback

ROOT = pathlib.Path(__file__).resolve().parents[3]
LEAN = ROOT / "lean"
HERE = pathlib.Path(__file__).resolve().parent
OUT = pathlib.Path(os.environ["RUNNER_TEMP"]) / "r92-trace27-fourth-projection-evidence"
OUT.mkdir(parents=True, exist_ok=True)
WORK = OUT / "native-source"
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
IMPORTS = json.loads((HERE / "accepted-imports.json").read_text())
CARRIER = IMPORTS["carrier"]
DEPS = IMPORTS["lake"]
BASE_BARE_DEPS = IMPORTS["bare"]
RETAINED = IMPORTS["retained_scalar"]
AUDIT_CARRIER = IMPORTS["audit_only_carrier"]
BARE_DEPS = {**BASE_BARE_DEPS, RETAINED["module"]: RETAINED}
LEDGER_SHA = IMPORTS["ledger"]["sha256"]
PRIOR_TARGET = "P196.Actual196NongrowthAdjacency.OuterElevenResidualComposition"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def save(name, data):
    path = OUT / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")

def config():
    c = json.loads((HERE / "gate-config.json").read_text())
    assert c["schema"] == 1 and c["ready"] is True
    assert IMPORTS["schema"] == 1 and IMPORTS["ready"] is True
    assert sha((HERE / "accepted-imports.json").read_bytes()) == c["accepted_imports_sha256"]
    assert len(DEPS) == 14 and len(BARE_DEPS) == 6 and not set(DEPS) & set(BARE_DEPS)
    assert c["verification_route"] == "offline-direct-native" and c["active_source_integration"] is False
    assert c["audit_only"] is True
    assert c["base_commit"] == os.environ["BASE_COMMIT"] == CARRIER["commit"]
    assert len(c["modules"]) == 1 and len(set(c["modules"])) == 1
    assert set(c["sources"]) == set(c["modules"])
    assert not set(c["modules"]) & (set(DEPS) | set(BARE_DEPS))
    assert all(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9.]*", m) for m in c["modules"])
    assert c["endpoint_count"] == 1 and len(c["endpoints"]) == len(set(c["endpoints"])) == 1
    assert all(len(c["sources"][m]["endpoints"]) == 1 for m in c["modules"])
    assert c["endpoints"] == [n for m in c["modules"] for n in c["sources"][m]["endpoints"]]
    assert all(n.startswith(c["sources"][m]["declaration_namespace"] + ".")
               for m in c["modules"] for n in c["sources"][m]["endpoints"])
    assert [n for a in c["imported_audits"] for n in a["endpoints"]] == c["endpoints"]
    previous = set(DEPS) | set(BARE_DEPS) | {"Std"}
    for module in c["modules"]:
        assert set(c["sources"][module]["direct_imports"]) <= previous
        previous.add(module)
    return c

def source_path(module):
    return LEAN / (module.replace(".", "/") + ".lean")

def mbase(module):
    return LEAN / ".lake/build/lib/lean" / module.replace(".", "/")

def key(module):
    p = mbase(module)
    if not p.with_suffix(".olean").is_file():
        return None
    h = hashlib.sha256((LEAN / "lean-toolchain").read_text().strip().encode())
    h.update(p.with_suffix(".olean").read_bytes())
    if p.with_suffix(".trace").is_file():
        h.update(p.with_suffix(".trace").read_bytes())
    return h.hexdigest()

def run(name, command, cwd=ROOT, timeout=1200, echo=True, check=True, env=None):
    child_env = dict(os.environ)
    child_env.update(env or {})
    rec = {"command": command, "cwd": str(cwd), "started_at": time.time()}
    rec.update(LEAN_PATH=child_env.get("LEAN_PATH"), LEAN_SYSROOT=child_env.get("LEAN_SYSROOT"),
               LEAN_NUM_THREADS=child_env.get("LEAN_NUM_THREADS"))
    save(name + ".started.json", rec)
    log = OUT / (name + ".log")
    start = time.monotonic()
    timed = False
    publication = {"publication-source-head", "publication-stage", "publication-commit",
                   "publication-committed-head", "publication-remote-head", "publication-push"}
    phase = "publication" if name in publication else (
        "metadata" if name.startswith(("publication-", "poststate-")) or name == "canonical-snapshot-fetch" else "native")
    limits = {"native": 30 * 60, "metadata": 40 * 60, "publication": 45 * 60}
    began = float(os.environ.get("R92_JOB_STARTED_AT", rec["started_at"]))
    remaining = began + limits[phase] - time.time()
    timeout = min(timeout, max(0.01, remaining))
    rec.update(deadline_phase=phase, effective_timeout_seconds=timeout)
    try:
        if remaining <= 0:
            log.write_bytes(b"Shared execution deadline reached; cleanup time reserved.\n")
            raise RuntimeError(phase + " deadline reached; preserve available evidence")
        with log.open("wb") as stream:
            process = subprocess.Popen(command, cwd=cwd, stdout=stream,
                                       stderr=subprocess.STDOUT, start_new_session=True, env=child_env)
            try:
                code = process.wait(timeout=timeout)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                code = process.wait()
                timed = True
        output = log.read_bytes()
        rec.update(returncode=code, timeout=timed,
                   elapsed_seconds=time.monotonic() - start, log_sha256=sha(output),
                   cumulative_child_maxrss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
        save(name + ".json", rec)
        if echo:
            print(output.decode(errors="replace"), flush=True)
        print(json.dumps({"stage": name, **rec}), flush=True)
        if check and (code != 0 or timed):
            raise RuntimeError(name + " failed; original output preserved")
        return output.decode(errors="replace")
    except BaseException as error:
        if not (OUT / (name + ".json")).exists():
            rec.update(exception=repr(error), elapsed_seconds=time.monotonic() - start,
                       log_sha256=sha(log.read_bytes()) if log.exists() else None)
            save(name + ".json", rec)
        raise

def capture(name, command, cwd=ROOT, timeout=60, check=True):
    run(name, command, cwd=cwd, timeout=timeout, echo=False, check=check)
    return (OUT / (name + ".log")).read_bytes()

def fetch_base():
    run("comparison-base-fetch", ["git", "fetch", "--no-tags", "--depth=1", "origin",
                                  os.environ["BASE_COMMIT"]], timeout=180)

def install():
    run("install-toolchain-manager", ["bash", "-e", "-o", "pipefail", "-c",
        'curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none\n'
        'echo "$HOME/.elan/bin" >> "$GITHUB_PATH"'], timeout=300)

def sources_unchanged():
    for module, expected in {**DEPS, **BARE_DEPS}.items():
        path = source_path(module)
        if path.exists():
            assert sha(path.read_bytes()) == expected["source_sha256"], module

def imports_unchanged():
    sources_unchanged()
    intake = json.loads((OUT / "import-intake.json").read_text())
    assert intake["status"] == "passed" and intake["intake_completed"] is True
    assert len(intake["restored_files"]) == 105
    for module, expected in {**DEPS, **BARE_DEPS}.items():
        path = OUT / "accepted-sources" / (module.replace(".", "/") + ".lean")
        assert path.stat().st_size == expected["source_bytes"]
        assert sha(path.read_bytes()) == expected["source_sha256"], module
        assert source_path(module).exists() == intake["active_source_presence"][module]
        obj = mbase(module).with_suffix(".olean")
        assert obj.stat().st_size == expected["object_bytes"] and sha(obj.read_bytes()) == expected["object_sha256"]
        if module in DEPS:
            trace = mbase(module).with_suffix(".trace")
            assert trace.stat().st_size == expected["trace_bytes"] and sha(trace.read_bytes()) == expected["trace_sha256"]
            assert key(module) == expected["key"], module
        else:
            for ext in [".trace", ".olean.hash", ".ilean", ".ilean.hash"]:
                assert not mbase(module).with_suffix(ext).exists(), "No synthetic bare companion"
    for name, expected in intake["restored_files"].items():
        data = (ROOT / name).read_bytes()
        assert len(data) == expected["bytes"] and sha(data) == expected["sha256"], name
    ledger = (LEAN / ".lake/kernel-replay-ok.json").read_bytes()
    assert len(ledger) == IMPORTS["ledger"]["bytes"] and sha(ledger) == LEDGER_SHA

def preflight():
    c = config()
    sources_unchanged()
    sys_path = str(ROOT / "tools")
    import sys
    sys.path.insert(0, sys_path)
    from lean_source import banned_matches, meta_matches, strip
    pins = [c["sources"][m] for m in c["modules"]] + c["imported_audits"]
    for commit in sorted({p["original_source_commit"] for p in pins}):
        assert re.fullmatch(r"[0-9a-f]{40}", commit)
        run("original-source-fetch-" + commit[:12],
            ["git", "fetch", "--no-tags", "--depth=1", "origin", commit], timeout=180)
    for module in c["modules"]:
        pin = c["sources"][module]
        assert not source_path(module).exists(), "Offline consumer must remain excluded"
        path = HERE / (module.rsplit(".", 1)[-1] + ".lean.txt")
        source = path.read_bytes()
        assert len(source) == pin["source_bytes"] and sha(source) == pin["source_sha256"], module
        assert re.findall(r"(?m)^import\s+([A-Za-z_][A-Za-z_0-9.]*)\s*$", source.decode()) == pin["direct_imports"]
        assert set(pin["direct_imports"]) <= set(DEPS) | set(BARE_DEPS) | set(c["modules"]) | {"Std"}
        clean = strip(source.decode())
        assert not list(banned_matches(clean)) and not list(meta_matches(clean)), module
        locator = pin["original_source_commit"] + ":" + pin["original_source_path"]
        suffix = module.rsplit(".", 1)[-1]
        original = capture("original-source-show-" + suffix, ["git", "show", locator])
        blob = capture("original-source-blob-" + suffix, ["git", "rev-parse", locator]).decode().strip()
        assert source == original and blob == pin["original_source_blob"]
        native_source = WORK / (module.replace(".", "/") + ".lean")
        native_source.parent.mkdir(parents=True, exist_ok=True)
        native_source.write_bytes(source)
    for index, pin in enumerate(c["imported_audits"]):
        path = (HERE / pin["path"]).resolve()
        assert HERE in path.parents
        source = path.read_bytes()
        assert len(source) == pin["bytes"] and sha(source) == pin["sha256"]
        clean = strip(source.decode())
        assert not list(banned_matches(clean)) and not list(meta_matches(clean))
        locator = pin["original_source_commit"] + ":" + pin["original_source_path"]
        assert source == capture("original-audit-show-" + str(index), ["git", "show", locator])
        assert capture("original-audit-blob-" + str(index), ["git", "rev-parse", locator]).decode().strip() == pin["original_source_blob"]
    protected = ["tools/verify.py", "tools/lean_source.py", "lean/lean-toolchain",
                 "lean/lakefile.toml", "lean/lake-manifest.json", "lean/registry.json",
                 ".github/workflows/verify.yml",
                 "research/checkpoints/serotine92-incoming-predecessor-prefix/fetch_snapshot_refs.py"]
    for path in protected:
        name = "protected-" + path.replace("/", "_")
        original = capture(name, ["git", "show", c["base_commit"] + ":" + path], check=False)
        result = json.loads((OUT / (name + ".json")).read_text())
        if result["returncode"] == 0:
            assert (ROOT / path).read_bytes() == original, path
        else:
            assert not (ROOT / path).exists(), path
    changed = capture("lean-change-scope",
        ["git", "diff", "--name-only", c["base_commit"], "HEAD", "--", "lean/"]).decode().splitlines()
    assert changed == [], "Offline archive must not change active Lean files or registries"
    assert (LEAN / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.19.0"
    assert "LEAN4CHECKER" not in os.environ
    save("preflight.json", {"status": "passed", "config": c,
         "config_sha256": sha((HERE / "gate-config.json").read_bytes()),
         "active_source_integration": False, "p196": "UNRESOLVED"})

def checked_original_stage(original, expected, prefix=""):
    name = prefix + expected["name"]
    raw, log = original[name + ".json"], original[name + ".log"]
    assert {"bytes": len(raw), "sha256": sha(raw)} == expected["receipt"]
    assert {"bytes": len(log), "sha256": sha(log)} == expected["log"]
    receipt = json.loads(raw)
    assert receipt["returncode"] == 0 and receipt["timeout"] is False
    assert receipt["log_sha256"] == sha(log)
    for field in ["command", "cwd", "LEAN_PATH", "LEAN_SYSROOT", "LEAN_NUM_THREADS"]:
        assert receipt[field] == expected[field], (name, field)

def restore():
    c = config()
    carrier = AUDIT_CARRIER
    capsule = ROOT / carrier["path"]
    blob = capture("original-build-replay-capsule-blob",
        ["git", "rev-parse", "HEAD:" + carrier["path"]]).decode().strip()
    assert blob == carrier["git_blob_sha1"]
    payload = capsule.read_bytes()
    assert len(payload) == carrier["bytes"] and sha(payload) == carrier["sha256"]
    shutil.copy2(capsule, OUT / "accepted-build-replay-original.tar.gz")
    with tarfile.open(capsule, "r:gz") as archive:
        members = archive.getmembers()
        assert all(m.isfile() for m in members)
        assert len({m.name for m in members}) == len(members)
        named = {m.name: m for m in members}
        manifest_raw = archive.extractfile(named["SHA256SUMS.json"]).read()
        assert sha(manifest_raw) == carrier["manifest_sha256"]
        records = json.loads(manifest_raw)
        assert len(records) == carrier["payload_record_count"] == 311
        assert set(named) == set(records) | {"SHA256SUMS.json"}
        original = {}
        for name, record in records.items():
            path = pathlib.PurePosixPath(name)
            assert not path.is_absolute() and ".." not in path.parts and path.as_posix() == name
            data = archive.extractfile(named[name]).read()
            assert len(data) == record["bytes"] and sha(data) == record["sha256"], name
            original[name] = data
    assert "acceptance.json" not in original, "Original strict audit remains failed"
    assert sha(original["native-module-results.json"]) == carrier["native_results_sha256"]
    assert sha(original["offline-verification.json"]) == carrier["offline_report_sha256"]
    previous = json.loads(original["offline-verification.json"])
    results = json.loads(original["native-module-results.json"])
    module = carrier["module"]
    assert c["modules"] == previous["failures"] == [module]
    assert previous["status"] == "failed" and previous["source_commit"] == carrier["source_commit"]
    assert previous["verification_route"] == "offline-direct-native"
    assert previous["active_source_integration"] is False and previous["canonical_active_acceptance"] is False
    assert previous["strict_build_count"] == previous["fresh_official_replay_count"] == 1
    assert previous["imported_type_axiom_audit_count"] == 0
    assert previous["dependency_compilations"] == previous["dependency_replays"] == 0
    assert previous["retained_scalar_fresh_builds"] == previous["retained_scalar_fresh_replays"] == previous["retained_scalar_fresh_audits"] == 0
    assert previous["ledger_manually_changed"] is False and previous["original_ledger_sha256"] == LEDGER_SHA
    assert previous["module_results"] == results and set(results) == {module}
    row = results[module]
    assert row["status"] == "replayed-pending-type-audit"
    assert row["strict_build"] == row["same_object_official_replay"] == "passed"
    assert row["endpoints"] == c["endpoints"]
    assert row["source_sha256"] == carrier["source_sha256"] == c["sources"][module]["source_sha256"]
    assert row["object_sha256"] == carrier["object_sha256"] and row["object_bytes"] == carrier["object_bytes"]
    assert "imported_type_axiom_audit" not in row and "axioms" not in row
    assert len(carrier["stages"]) == 2
    for stage in carrier["stages"]:
        checked_original_stage(original, stage)
    identity = json.loads(original["official-checker-identity.json"])
    assert identity["source_commit"] == CHECKER_COMMIT
    assert identity["executable_sha256"] == "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
    assert identity["fresh_clone"] is True and identity["tracked_tree_clean"] is True
    assert identity["toolchain"] == "leanprover/lean4:v4.19.0"
    post = json.loads(original["poststate-verify.json"])
    assert post["status"] == "passed" and post["failures"] == []
    prior_intake = json.loads(original["import-intake.json"])
    assert prior_intake["status"] == "passed" and prior_intake["intake_completed"] is True
    assert len(prior_intake["restored_files"]) == 104
    assert sha(original["accepted-residual-acceptance.json"]) == CARRIER["acceptance_sha256"]
    residual = json.loads(original["accepted-residual-acceptance.json"])
    assert residual["status"] == "passed" and residual["reused_import_keys"] == {m: p["key"] for m, p in DEPS.items()}
    assert sha(original["accepted-scalar-native-module-results.json"]) == RETAINED["native_results_sha256"]
    scalar = json.loads(original["accepted-scalar-native-module-results.json"])[RETAINED["module"]]
    assert scalar == prior_intake["retained_scalar"]["original_result"]
    assert scalar["status"] == "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"
    assert scalar["source_sha256"] == RETAINED["source_sha256"] and scalar["object_sha256"] == RETAINED["object_sha256"]
    assert scalar["endpoints"] == RETAINED["endpoints"]
    assert all(set(a) <= ALLOWED for a in scalar["axioms"].values())
    for stage in RETAINED["stages"]:
        checked_original_stage(original, stage, "accepted-scalar-receipts/")
    ledger = original["actual-kernel-replay-ok.json"]
    assert ledger == original["original-kernel-replay-ok.json"]
    assert len(ledger) == IMPORTS["ledger"]["bytes"] == 636 and sha(ledger) == LEDGER_SHA
    restored, presence = {}, {}
    for old_module, expected in {**DEPS, **BARE_DEPS}.items():
        stem = old_module.replace(".", "/")
        source = original["accepted-sources/" + stem + ".lean"]
        assert len(source) == expected["source_bytes"] and sha(source) == expected["source_sha256"]
        destination = OUT / "accepted-sources" / (stem + ".lean")
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(source)
        presence[old_module] = source_path(old_module).exists()
        if presence[old_module]:
            assert source_path(old_module).read_bytes() == source
    for name, expected in prior_intake["restored_files"].items():
        data = original["actual-files/" + name]
        assert {"bytes": len(data), "sha256": sha(data)} == expected
        target = ROOT / name
        assert not target.exists(), "No import overwrite"
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        restored[name] = expected
    source = original[carrier["source_member"]]
    assert len(source) == carrier["source_bytes"] and sha(source) == carrier["source_sha256"]
    assert (WORK / (module.replace(".", "/") + ".lean")).read_bytes() == source
    name = "lean/.lake/build/lib/lean/" + module.replace(".", "/") + ".olean"
    obj = original["actual-files/" + name]
    assert len(obj) == carrier["object_bytes"] and sha(obj) == carrier["object_sha256"]
    target = ROOT / name
    assert not target.exists()
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(obj)
    restored[name] = {"bytes": len(obj), "sha256": sha(obj)}
    assert len(restored) == 105 and not mbase(module).with_suffix(".trace").exists()
    ledger_path = LEAN / ".lake/kernel-replay-ok.json"
    assert not ledger_path.exists() and module not in json.loads(ledger)
    ledger_path.write_bytes(ledger)
    (OUT / "original-kernel-replay-ok.json").write_bytes(ledger)
    for name, data in original.items():
        if name.startswith(("accepted-scalar-", "accepted-residual-")) and not name.endswith((".tar.gz", "SHA256SUMS.json")):
            destination = OUT / name
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(data)
    for name in ["native-module-results.json", "offline-verification.json", "official-checker-identity.json",
                 "import-intake.json", "poststate-verify.json", "verification.json"]:
        (OUT / ("accepted-physical-" + name)).write_bytes(original[name])
    names = ["native-ImportedAudit.lean"]
    for stage in carrier["stages"]:
        names += [stage["name"] + ext for ext in [".json", ".log", ".started.json"]]
    names += ["native-audit-ImportedAudit.lean" + ext for ext in [".json", ".log", ".started.json"]]
    for name in names:
        destination = OUT / "accepted-physical-receipts" / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(original[name])
    save("import-intake.json", {"status": "passed", "intake_completed": True,
        "carrier": carrier, "validated_members": 311, "restored_files": restored,
        "active_source_presence": presence, "reused_lake_modules": list(DEPS),
        "reused_bare_modules": list(BARE_DEPS), "retained_target_result": row,
        "original_ledger_sha256": LEDGER_SHA, "ledger_manually_changed": False,
        "old_modules_built": [], "old_modules_replayed": [], "new_mathematical_credit": 0})
    imports_unchanged()

def axiom_audit(pin, lean_bin, native_env):
    destination = OUT / ("native-" + pin["path"].removesuffix(".txt"))
    shutil.copyfile(HERE / pin["path"], destination)
    assert sha(destination.read_bytes()) == pin["sha256"]
    raw = run("native-audit-" + pathlib.Path(pin["path"]).stem,
              [lean_bin, "-DwarningAsError=true", "-j1", str(destination)],
              cwd=WORK, env=native_env)
    rows = [(n, re.findall(r"[A-Za-z_][A-Za-z_0-9.]*", axioms))
            for n, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", raw)]
    rows += [(n, []) for n in re.findall(r"'([^']+)' does not depend on any axioms", raw)]
    assert len(rows) == len(pin["endpoints"]) and len(dict(rows)) == len(rows)
    observed = dict(rows)
    assert set(observed) == set(pin["endpoints"])
    assert all(set(a) <= ALLOWED for a in observed.values())
    return observed

def verify():
    c = config()
    imports_unchanged()
    assert json.loads((OUT / "import-intake.json").read_text())["intake_completed"] is True
    assert c["modules"] == [AUDIT_CARRIER["module"]]
    assert sha(mbase(c["modules"][0]).with_suffix(".olean").read_bytes()) == AUDIT_CARRIER["object_sha256"]
    run("canonical-archive-verifier", ["python3", "tools/verify.py", "--changed",
        c["base_commit"], "--report-json", str(OUT / "verification.json")])
    report = json.loads((OUT / "verification.json").read_text())
    head = capture("verified-source-head", ["git", "rev-parse", "HEAD"]).decode().strip()
    assert report["status"] == "passed" and report["errors"] == [] and report["mode"] == "changed"
    assert report["base"] == c["base_commit"] and report["source_commit"] == head
    assert report["requested_build_modules"] == [] and report["requested_audit_projects"] == []
    assert report["phases"]["build"]["selected_module_count"] == 0
    assert report["phases"]["kernel_replay"]["module_count"] == 0
    assert report["phases"]["kernel_replay"]["requested_replay_count"] == 0
    assert report["phases"]["kernel_replay"]["incomplete_count"] == 0
    assert report["phases"]["axioms"]["endpoint_entries_checked"] == 0
    imports_unchanged()
    lean_bin = capture("native-lean-location", ["lake", "env", "which", "lean"], cwd=LEAN).decode().strip()
    assert pathlib.Path(lean_bin).is_absolute() and pathlib.Path(lean_bin).is_file()
    version = capture("native-lean-version", [lean_bin, "--version"]).decode().strip()
    assert "version 4.19.0" in version
    sysroot = capture("native-lean-sysroot", [lean_bin, "--print-prefix"]).decode().strip()
    assert pathlib.Path(sysroot).is_absolute() and (pathlib.Path(sysroot) / "lib/lean/Init.olean").is_file()
    native_env = {"LEAN_PATH": str(LEAN / ".lake/build/lib/lean"), "LEAN_NUM_THREADS": "1",
                  "LEAN_SYSROOT": sysroot, "PATH": str(pathlib.Path(lean_bin).parent) + os.pathsep + os.environ.get("PATH", "")}
    module = c["modules"][0]
    pin = c["sources"][module]
    source = WORK / (module.replace(".", "/") + ".lean")
    obj = mbase(module).with_suffix(".olean")
    intake = json.loads((OUT / "import-intake.json").read_text())
    row = dict(intake["retained_target_result"])
    row.pop("failure", None)
    row.update(strict_build_origin="retained-original-success",
        same_object_official_replay_origin="retained-original-success",
        original_build_replay_source_commit=AUDIT_CARRIER["source_commit"],
        original_build_replay_evidence_commit=AUDIT_CARRIER["commit"],
        strict_build_fresh=False, same_object_official_replay_fresh=False)
    failures = []
    try:
        assert sha(source.read_bytes()) == pin["source_sha256"] == AUDIT_CARRIER["source_sha256"]
        assert sha(obj.read_bytes()) == AUDIT_CARRIER["object_sha256"]
        assert len(c["imported_audits"]) == 1
        row["axioms"] = axiom_audit(c["imported_audits"][0], lean_bin, native_env)
        assert sha(obj.read_bytes()) == AUDIT_CARRIER["object_sha256"]
        assert sha(source.read_bytes()) == pin["source_sha256"]
        assert not mbase(module).with_suffix(".trace").exists()
        imports_unchanged()
        row["imported_type_axiom_audit"] = "passed"
        row["imported_type_axiom_audit_fresh"] = True
        row["status"] = "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"
    except BaseException as error:
        row["failure"] = repr(error)
        (OUT / "failure-strict-imported-audit.log").write_text(traceback.format_exc())
        failures.append(module)
    results = {module: row}
    save("native-module-results.json", results)
    imports_unchanged()
    native = {"status": "passed" if not failures else "failed", "source_commit": head,
        "verification_route": "offline-direct-native", "active_source_integration": False,
        "canonical_active_acceptance": False, "canonical_archive_report": "verification.json",
        "module_results": results, "failures": failures,
        "strict_build_count": 0, "fresh_official_replay_count": 0,
        "reused_target_strict_build_count": 1, "reused_target_official_replay_count": 1,
        "imported_type_axiom_audit_count": len(row.get("axioms", {})),
        "original_build_replay_evidence_commit": AUDIT_CARRIER["commit"],
        "original_build_replay_source_commit": AUDIT_CARRIER["source_commit"],
        "official_checker_identity": "accepted-physical-official-checker-identity.json",
        "official_checker_rebuilt": False,
        "ledger_manually_changed": False, "original_ledger_sha256": LEDGER_SHA,
        "dependency_compilations": 0, "dependency_replays": 0,
        "retained_scalar_evidence_commit": RETAINED["carrier"]["commit"],
        "retained_scalar_original_result": "accepted-scalar-native-module-results.json",
        "retained_scalar_fresh_builds": 0, "retained_scalar_fresh_replays": 0,
        "retained_scalar_fresh_audits": 0, "p196": "UNRESOLVED"}
    save("offline-verification.json", native)
    if failures:
        raise RuntimeError("Strict imported audit failure preserved")
    assert native["imported_type_axiom_audit_count"] == 1
    assert set(row["axioms"]) == set(c["endpoints"])
    save("acceptance.json", {**native, "endpoints": c["endpoints"], "axioms": row["axioms"],
        "source_modules_sha256": {module: pin["source_sha256"]},
        "original_source_commits": {module: pin["original_source_commit"]},
        "reused_import_keys": {m: key(m) for m in DEPS},
        "reused_bare_objects": {m: p["object_sha256"] for m, p in BARE_DEPS.items()},
        "mathematical_author": c["mathematical_author"], "source_api_reviewer": c["source_api_reviewer"],
        "native_executor": c["native_executor"]})

def poststate(stage):
    observations = {}
    failures = []
    for module, expected in {**DEPS, **BARE_DEPS}.items():
        source = OUT / "accepted-sources" / (module.replace(".", "/") + ".lean")
        obj = mbase(module).with_suffix(".olean")
        observed = {"source_sha256": sha(source.read_bytes()) if source.exists() else None,
                    "object_sha256": sha(obj.read_bytes()) if obj.exists() else None}
        if module in DEPS:
            observed["key"] = key(module)
        observations[module] = observed
        if any(observed[field] != expected[field] for field in observed):
            failures.append(module)
    try:
        imports_unchanged()
    except BaseException as error:
        failures.append("Import or ledger poststate: " + repr(error))
    checker = LEAN / ".lake/lean4checker"
    checker_state = {"present": checker.exists(), "original_build_replay_evidence_commit": AUDIT_CARRIER["commit"],
                     "fresh_checker_required": False}
    if checker.exists():
        try:
            checker_state["head"] = capture("poststate-" + stage + "-checker-head",
                ["git", "rev-parse", "HEAD"], cwd=checker).decode().strip()
            capture("poststate-" + stage + "-checker-clean",
                    ["git", "diff", "--exit-code", "HEAD", "--"], cwd=checker)
            checker_state["tracked_tree_clean"] = True
            if checker_state["head"] != CHECKER_COMMIT:
                failures.append("Checker commit mismatch")
        except BaseException as error:
            checker_state["error"] = repr(error)
            failures.append("Checker poststate incomplete")
    save("poststate-" + stage + ".json", {"status": "passed" if not failures else "mismatch-or-incomplete",
         "dependencies": observations, "checker": checker_state, "failures": failures,
         "original_command_failure_preserved": True})
    if failures and (OUT / "acceptance.json").exists():
        shutil.move(OUT / "acceptance.json", OUT / "rejected-provisional-acceptance.json")
    return not failures

def fetch_snapshots():
    run("canonical-snapshot-fetch", ["python3", "research/checkpoints/serotine92-incoming-predecessor-prefix/fetch_snapshot_refs.py"], timeout=900)

def collect():
    try:
        c = json.loads((HERE / "gate-config.json").read_text())
    except Exception:
        c = {}
    modules = list(DEPS) + list(BARE_DEPS) + [
        m for m in c.get("modules", []) if re.fullmatch(r"[A-Za-z_][A-Za-z_0-9.]*", m)]
    paths = []
    for module in modules:
        p = mbase(module)
        ir = LEAN / ".lake/build/ir" / module.replace(".", "/")
        paths += [source_path(module)] + list(p.parent.glob(p.name + ".*")) + list(ir.parent.glob(ir.name + ".*"))
    paths += [HERE / "gate.py", HERE / "persist.py", HERE / "gate-config.json",
              HERE / "accepted-imports.json",
              ROOT / ".github/workflows/research-r92-trace27-fourth-projection.yml",
              ROOT / "tools/verify.py", ROOT / "tools/lean_source.py", LEAN / "lean-toolchain",
              ROOT / "research/checkpoints/serotine92-incoming-predecessor-prefix/fetch_snapshot_refs.py"]
    paths += [HERE / (m.rsplit(".", 1)[-1] + ".lean.txt") for m in c.get("modules", [])]
    paths += [HERE / a["path"] for a in c.get("imported_audits", [])]
    for path in paths:
        if path.is_file():
            destination = OUT / "actual-files" / path.relative_to(ROOT)
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(path, destination)
    ledger = LEAN / ".lake/kernel-replay-ok.json"
    if ledger.exists():
        shutil.copy2(ledger, OUT / "actual-kernel-replay-ok.json")
    checksum_file = OUT / "SHA256SUMS.json"
    save("SHA256SUMS.json", {str(p.relative_to(OUT)): {"sha256": sha(p.read_bytes()), "bytes": p.stat().st_size}
         for p in sorted(OUT.rglob("*")) if p.is_file() and p != checksum_file})
    print(json.dumps({"evidence_directory": str(OUT), "acceptance_present": (OUT / "acceptance.json").exists(),
                     "verification_route": "offline-direct-native", "active_source_integration": False}), flush=True)

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("stage", choices=["fetch_base", "install", "preflight", "restore", "verify", "fetch_snapshots", "collect"])
    arguments = parser.parse_args()
    stage_succeeded = False
    try:
        globals()[arguments.stage]()
        stage_succeeded = True
    except BaseException as error:
        (OUT / ("failure-" + arguments.stage + ".log")).write_text(traceback.format_exc())
        save("failure-" + arguments.stage + ".json", {"stage": arguments.stage,
             "exception": repr(error), "status": "failed", "p196": "UNRESOLVED"})
        raise
    finally:
        if arguments.stage in {"restore", "verify"}:
            post_ok = False
            try:
                post_ok = poststate(arguments.stage)
            except BaseException as error:
                save("poststate-" + arguments.stage + ".json",
                     {"status": "incomplete", "exception": repr(error), "original_command_failure_preserved": True})
            if stage_succeeded and not post_ok:
                if (OUT / "acceptance.json").exists():
                    shutil.move(OUT / "acceptance.json", OUT / "rejected-provisional-acceptance.json")
                save("failure-" + arguments.stage + "-poststate.json",
                     {"status": "failed", "reason": "Poststate mismatch or incomplete comparison"})
                raise RuntimeError("Poststate comparison failed; actual evidence preserved")

#!/usr/bin/env python3
"""Verify the remaining Physical endpoint while reusing the accepted Scalar object."""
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
    assert len(intake["restored_files"]) == 104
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

def restore_retained_scalar(restored, presence):
    pin = RETAINED
    module = pin["module"]
    carrier = pin["carrier"]
    capsule = ROOT / carrier["path"]
    blob = capture("retained-scalar-capsule-blob",
        ["git", "rev-parse", "HEAD:" + carrier["path"]]).decode().strip()
    assert blob == carrier["git_blob_sha1"]
    payload = capsule.read_bytes()
    assert len(payload) == carrier["bytes"] and sha(payload) == carrier["sha256"]
    shutil.copy2(capsule, OUT / "accepted-scalar-original.tar.gz")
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
    assert "acceptance.json" not in original, "Preserve the honest failed aggregate"
    assert sha(original["native-module-results.json"]) == pin["native_results_sha256"]
    assert sha(original["offline-verification.json"]) == pin["offline_report_sha256"]
    results = json.loads(original["native-module-results.json"])
    previous = json.loads(original["offline-verification.json"])
    assert previous["status"] == "failed" and previous["source_commit"] == carrier["source_commit"]
    assert previous["verification_route"] == "offline-direct-native"
    assert previous["active_source_integration"] is False and previous["canonical_active_acceptance"] is False
    assert previous["failures"] == config()["modules"]
    assert previous["strict_build_count"] == previous["fresh_official_replay_count"] == previous["imported_type_axiom_audit_count"] == 1
    assert previous["dependency_compilations"] == previous["dependency_replays"] == 0
    assert previous["ledger_manually_changed"] is False and previous["original_ledger_sha256"] == LEDGER_SHA
    assert previous["module_results"] == results
    assert set(results) == {module, *config()["modules"]}
    row = results[module]
    assert row["status"] == "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"
    assert row["strict_build"] == row["same_object_official_replay"] == row["imported_type_axiom_audit"] == "passed"
    assert row["source_sha256"] == pin["source_sha256"]
    assert row["object_sha256"] == pin["object_sha256"] and row["object_bytes"] == pin["object_bytes"]
    assert row["endpoints"] == pin["endpoints"] and len(pin["endpoints"]) == 1
    assert set(row["axioms"]) == set(pin["endpoints"])
    assert all(set(a) <= ALLOWED for a in row["axioms"].values())
    assert len(pin["stages"]) == 3
    receipt_names = []
    for expected in pin["stages"]:
        name = expected["name"]
        raw = original[name + ".json"]
        log = original[name + ".log"]
        assert {"bytes": len(raw), "sha256": sha(raw)} == expected["receipt"]
        assert {"bytes": len(log), "sha256": sha(log)} == expected["log"]
        receipt = json.loads(raw)
        assert receipt["returncode"] == 0 and receipt["timeout"] is False
        assert receipt["log_sha256"] == sha(log)
        for field in ["command", "cwd", "LEAN_PATH", "LEAN_SYSROOT", "LEAN_NUM_THREADS"]:
            assert receipt[field] == expected[field], (name, field)
        receipt_names += [name + ".json", name + ".log", name + ".started.json"]
    audit_raw = original[pin["audit_member"]]
    assert len(audit_raw) == pin["audit_bytes"] and sha(audit_raw) == pin["audit_sha256"]
    audit_log = original["native-audit-ImportedAuditScalar.lean.log"].decode()
    audited = [(n, re.findall(r"[A-Za-z_][A-Za-z_0-9.]*", axioms))
               for n, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", audit_log)]
    assert len(audited) == 1 and dict(audited) == row["axioms"]
    identity = json.loads(original["official-checker-identity.json"])
    assert identity["source_commit"] == CHECKER_COMMIT
    assert identity["executable_sha256"] == "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
    assert identity["fresh_clone"] is True and identity["tracked_tree_clean"] is True
    assert identity["toolchain"] == "leanprover/lean4:v4.19.0"
    post = json.loads(original["poststate-verify.json"])
    assert post["status"] == "passed" and post["failures"] == []
    old_intake = json.loads(original["import-intake.json"])
    assert old_intake["status"] == "passed" and old_intake["intake_completed"] is True
    assert old_intake["restored_files"] == restored and len(restored) == 103
    ledger = original["actual-kernel-replay-ok.json"]
    assert ledger == original["original-kernel-replay-ok.json"]
    assert len(ledger) == IMPORTS["ledger"]["bytes"] and sha(ledger) == LEDGER_SHA
    source = original[pin["source_member"]]
    assert len(source) == pin["source_bytes"] and sha(source) == pin["source_sha256"]
    target = OUT / "accepted-sources" / (module.replace(".", "/") + ".lean")
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(source)
    presence[module] = source_path(module).exists()
    if presence[module]:
        assert source_path(module).read_bytes() == source
    name = "lean/.lake/build/lib/lean/" + module.replace(".", "/") + ".olean"
    obj = original["actual-files/" + name]
    assert len(obj) == pin["object_bytes"] and sha(obj) == pin["object_sha256"]
    destination = ROOT / name
    assert not destination.exists(), "No accepted Scalar overwrite"
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(obj)
    restored[name] = {"bytes": len(obj), "sha256": sha(obj)}
    assert len(restored) == 104
    for suffix in [".trace", ".olean.hash", ".ilean", ".ilean.hash"]:
        assert not mbase(module).with_suffix(suffix).exists(), "No synthetic Scalar companion"
    for name in ["native-module-results.json", "offline-verification.json",
                 "official-checker-identity.json", "import-intake.json", "poststate-verify.json"]:
        (OUT / ("accepted-scalar-" + name)).write_bytes(original[name])
    for name in receipt_names + [pin["audit_member"]]:
        path = OUT / "accepted-scalar-receipts" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(original[name])
    return {"module": module, "carrier": carrier, "original_result": row,
            "native_results_sha256": pin["native_results_sha256"],
            "restored_object_sha256": pin["object_sha256"],
            "fresh_builds": 0, "fresh_replays": 0, "fresh_audits": 0}

def restore():
    c = config()
    capsule = ROOT / CARRIER["path"]
    blob = capture("accepted-capsule-blob", ["git", "rev-parse", "HEAD:" + CARRIER["path"]]).decode().strip()
    assert blob == CARRIER["git_blob_sha1"]
    payload = capsule.read_bytes()
    assert len(payload) == CARRIER["bytes"] and sha(payload) == CARRIER["sha256"]
    # Preserve the complete actual earlier native evidence as an unchanged archive.
    shutil.copy2(capsule, OUT / "accepted-residual-original.tar.gz")
    with tarfile.open(capsule, "r:gz") as archive:
        members = archive.getmembers()
        assert all(m.isfile() for m in members)
        assert len({m.name for m in members}) == len(members)
        named = {m.name: m for m in members}
        manifest_raw = archive.extractfile(named["SHA256SUMS.json"]).read()
        assert sha(manifest_raw) == CARRIER["manifest_sha256"]
        records = json.loads(manifest_raw)
        assert len(records) == CARRIER["payload_record_count"] == 361
        assert set(named) == set(records) | {"SHA256SUMS.json"}
        original = {}
        for name, record in records.items():
            path = pathlib.PurePosixPath(name)
            assert not path.is_absolute() and ".." not in path.parts and path.as_posix() == name
            data = archive.extractfile(named[name]).read()
            assert len(data) == record["bytes"] and sha(data) == record["sha256"], name
            original[name] = data
    acceptance_bytes = original["acceptance.json"]
    assert sha(acceptance_bytes) == CARRIER["acceptance_sha256"]
    prior = json.loads(acceptance_bytes)
    assert prior["status"] == "passed" and prior["source_commit"] == CARRIER["source_commit"]
    assert prior["verification_route"] == "offline-direct-native" and prior["active_source_integration"] is False
    assert prior["canonical_active_acceptance"] is False and not prior["failures"]
    assert prior["strict_build_count"] == prior["fresh_official_replay_count"] == 1
    assert prior["imported_type_axiom_audit_count"] == 2
    assert prior["dependency_compilations"] == prior["dependency_replays"] == 0
    assert prior["ledger_manually_changed"] is False and prior["original_ledger_sha256"] == LEDGER_SHA
    assert prior["reused_import_keys"] == {m: p["key"] for m, p in DEPS.items()}
    assert prior["reused_bare_objects"] == {m: p["object_sha256"] for m, p in BASE_BARE_DEPS.items() if m != PRIOR_TARGET}
    assert set(prior["module_results"]) == {PRIOR_TARGET}
    result = prior["module_results"][PRIOR_TARGET]
    pin = BARE_DEPS[PRIOR_TARGET]
    assert result["status"] == "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"
    assert result["strict_build"] == result["same_object_official_replay"] == result["imported_type_axiom_audit"] == "passed"
    assert result["source_sha256"] == pin["source_sha256"]
    assert result["object_sha256"] == pin["object_sha256"] and result["object_bytes"] == pin["object_bytes"]
    assert result["endpoints"] == prior["endpoints"] == pin["endpoints"]
    assert set(result["axioms"]) == set(pin["endpoints"])
    assert all(set(a) <= ALLOWED for a in result["axioms"].values())
    old_intake = json.loads(original["import-intake.json"])
    assert old_intake["status"] == "passed" and old_intake["extra_intake_completed"] is True
    assert len(old_intake["restored_files"]) == 102
    restored = {}
    presence = {}
    for module, expected in {**DEPS, **BASE_BARE_DEPS}.items():
        stem = module.replace(".", "/")
        source = original[expected["source_member"]]
        assert len(source) == expected["source_bytes"] and sha(source) == expected["source_sha256"]
        copied = OUT / "accepted-sources" / (stem + ".lean")
        copied.parent.mkdir(parents=True, exist_ok=True)
        copied.write_bytes(source)
        presence[module] = source_path(module).exists()
        if presence[module]:
            assert source_path(module).read_bytes() == source
        paths = ["lean/.lake/build/lib/lean/" + stem + ".olean"]
        if module in DEPS:
            paths += ["lean/.lake/build/lib/lean/" + stem + ext for ext in [".ilean", ".ilean.hash", ".olean.hash", ".trace"]]
            paths += ["lean/.lake/build/ir/" + stem + ext for ext in [".c", ".c.hash"]]
        for name in paths:
            data = original["actual-files/" + name]
            actual = {"bytes": len(data), "sha256": sha(data)}
            if module != PRIOR_TARGET:
                assert old_intake["restored_files"][name] == actual
            destination = ROOT / name
            assert not destination.exists(), "No dependency overwrite: " + name
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(data)
            restored[name] = actual
    assert len(restored) == 103
    retained = restore_retained_scalar(restored, presence)
    ledger = original["actual-kernel-replay-ok.json"]
    assert ledger == original["original-kernel-replay-ok.json"]
    assert len(ledger) == IMPORTS["ledger"]["bytes"] == 636 and sha(ledger) == LEDGER_SHA
    assert all(m not in json.loads(ledger) and key(m) is None for m in c["modules"])
    ledger_path = LEAN / ".lake/kernel-replay-ok.json"
    assert not ledger_path.exists()
    ledger_path.write_bytes(ledger)
    (OUT / "original-kernel-replay-ok.json").write_bytes(ledger)
    for name in ["acceptance.json", "verification.json", "offline-verification.json",
                 "native-module-results.json", "import-intake.json", "official-checker-identity.json"]:
        (OUT / ("accepted-residual-" + name)).write_bytes(original[name])
    (OUT / "accepted-residual-SHA256SUMS.json").write_bytes(manifest_raw)
    save("import-intake.json", {"status": "passed", "intake_completed": True, "carrier": CARRIER,
        "validated_members": 361, "validated_retained_members": 311, "retained_scalar": retained,
        "restored_files": restored, "active_source_presence": presence,
        "reused_lake_modules": list(DEPS), "reused_bare_modules": list(BARE_DEPS),
        "original_ledger_sha256": LEDGER_SHA, "ledger_manually_changed": False,
        "old_modules_built": [], "old_modules_replayed": [], "new_mathematical_credit": 0})
    imports_unchanged()

def checker_clean(stage):
    directory = LEAN / ".lake/lean4checker"
    actual = capture("official-checker-head-" + stage, ["git", "rev-parse", "HEAD"],
                     cwd=directory).decode().strip()
    assert actual == CHECKER_COMMIT
    run("official-checker-clean-" + stage, ["git", "diff", "--exit-code", "HEAD", "--"],
        cwd=directory, timeout=60)
    return directory

def official_checker():
    imports_unchanged()
    assert json.loads((OUT / "import-intake.json").read_text())["intake_completed"] is True
    directory = LEAN / ".lake/lean4checker"
    assert not directory.exists(), "Official checker must be a fresh clone"
    run("official-checker-clone", ["git", "clone", "--depth", "1", "--branch", "v4.19.0",
                                  "https://github.com/leanprover/lean4checker", str(directory)],
        timeout=180)
    checker_clean("before-build")
    run("official-checker-library", ["lake", "build", "Lean4Checker"], cwd=directory)
    run("official-checker-executable", ["lake", "build", "lean4checker"], cwd=directory)
    checker_clean("after-build")
    executable = directory / ".lake/build/bin/lean4checker"
    assert executable.is_file()
    save("official-checker-identity.json", {"source_commit": CHECKER_COMMIT,
         "executable_sha256": sha(executable.read_bytes()), "fresh_clone": True,
         "tracked_tree_clean": True, "toolchain": "leanprover/lean4:v4.19.0"})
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
    assert all(key(m) is None for m in c["modules"])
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
    checker = LEAN / ".lake/lean4checker/.lake/build/bin/lean4checker"
    identity = json.loads((OUT / "official-checker-identity.json").read_text())
    assert sha(checker.read_bytes()) == identity["executable_sha256"]
    results = {}
    failures = []
    for module in c["modules"]:
        pin = c["sources"][module]
        source = WORK / (module.replace(".", "/") + ".lean")
        obj = mbase(module).with_suffix(".olean")
        row = {"module": module, "status": "incomplete", "source_sha256": pin["source_sha256"],
               "endpoints": pin["endpoints"], "native_route": "offline-direct-native"}
        results[module] = row
        try:
            for dependency in pin["direct_imports"]:
                if dependency in c["modules"]:
                    assert results.get(dependency, {}).get("status") == "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS", "New prerequisite has no actual acceptance: " + dependency
            assert sha(source.read_bytes()) == pin["source_sha256"]
            assert not obj.exists() and not mbase(module).with_suffix(".trace").exists()
            obj.parent.mkdir(parents=True, exist_ok=True)
            suffix = module.rsplit(".", 1)[-1]
            run("native-build-" + suffix,
                [lean_bin, "-DwarningAsError=true", "-j1", "-o", str(obj), str(source)],
                cwd=WORK, env=native_env)
            row["strict_build"] = "passed"
            row["object_sha256"] = sha(obj.read_bytes())
            row["object_bytes"] = obj.stat().st_size
            row["status"] = "compiled-pending-replay"
            save("native-module-results.json", results)
            imports_unchanged()
            run("native-replay-" + suffix, [str(checker), "-v", module], cwd=WORK, env=native_env)
            assert sha(obj.read_bytes()) == row["object_sha256"]
            row["same_object_official_replay"] = "passed"
            row["status"] = "replayed-pending-type-audit"
            save("native-module-results.json", results)
            pins = [a for a in c["imported_audits"] if a["endpoints"] == pin["endpoints"]]
            assert len(pins) == 1
            row["axioms"] = axiom_audit(pins[0], lean_bin, native_env)
            assert sha(obj.read_bytes()) == row["object_sha256"]
            assert sha(source.read_bytes()) == pin["source_sha256"]
            assert not mbase(module).with_suffix(".trace").exists()
            imports_unchanged()
            row["imported_type_axiom_audit"] = "passed"
            row["status"] = "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"
        except BaseException as error:
            row["failure"] = repr(error)
            (OUT / ("failure-native-" + module.rsplit(".", 1)[-1] + ".log")).write_text(traceback.format_exc())
            failures.append(module)
        save("native-module-results.json", results)
    checker_clean("after-verification")
    assert sha(checker.read_bytes()) == identity["executable_sha256"]
    imports_unchanged()
    for module, row in results.items():
        if row.get("object_sha256"):
            assert sha(mbase(module).with_suffix(".olean").read_bytes()) == row["object_sha256"]
    native = {"status": "passed" if not failures else "failed", "source_commit": head,
        "verification_route": "offline-direct-native", "active_source_integration": False,
        "canonical_active_acceptance": False, "canonical_archive_report": "verification.json",
        "module_results": results, "failures": failures,
        "strict_build_count": sum(r.get("strict_build") == "passed" for r in results.values()),
        "fresh_official_replay_count": sum(r.get("same_object_official_replay") == "passed" for r in results.values()),
        "imported_type_axiom_audit_count": sum(len(r.get("axioms", {})) for r in results.values()),
        "ledger_manually_changed": False, "original_ledger_sha256": LEDGER_SHA,
        "dependency_compilations": 0, "dependency_replays": 0,
        "retained_scalar_evidence_commit": RETAINED["carrier"]["commit"],
        "retained_scalar_original_result": "accepted-scalar-native-module-results.json",
        "retained_scalar_fresh_builds": 0, "retained_scalar_fresh_replays": 0,
        "retained_scalar_fresh_audits": 0, "p196": "UNRESOLVED"}
    save("offline-verification.json", native)
    if failures:
        raise RuntimeError("Offline native failures preserved: " + ", ".join(failures))
    assert native["strict_build_count"] == 1 and native["fresh_official_replay_count"] == 1
    assert native["imported_type_axiom_audit_count"] == 1
    observed = {name: axioms for row in results.values() for name, axioms in row["axioms"].items()}
    assert set(observed) == set(c["endpoints"])
    save("acceptance.json", {**native, "endpoints": c["endpoints"], "axioms": observed,
        "source_modules_sha256": {m: c["sources"][m]["source_sha256"] for m in c["modules"]},
        "original_source_commits": {m: c["sources"][m]["original_source_commit"] for m in c["modules"]},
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
    checker_state = {"present": checker.exists()}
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
    parser.add_argument("stage", choices=["fetch_base", "install", "preflight", "restore", "official_checker", "verify", "fetch_snapshots", "collect"])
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
        if arguments.stage in {"restore", "official_checker", "verify"}:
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

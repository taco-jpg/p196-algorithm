#!/usr/bin/env python3
"""Finite exact-control gate using frozen source and accepted Foundation bytes."""
import argparse, hashlib, json, os, pathlib, re, resource, shutil, signal, subprocess, tarfile, time, traceback

ROOT = pathlib.Path(__file__).resolve().parents[3]
LEAN = ROOT / "lean"
HERE = pathlib.Path(__file__).resolve().parent
OUT = pathlib.Path(os.environ["RUNNER_TEMP"]) / "r92-outer11-earlier-controls-evidence"
OUT.mkdir(parents=True, exist_ok=True)
FOUNDATION = "P196.Foundations.LychrelDigitSums"
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
CAPSULE_COMMIT = "37e939127d4b814595dfe62a9826050ade0133ec"
CAPSULE_REL = "research/checkpoints/serotine92-incoming-predecessor-prefix/evidence/run-51660194844-1/actual-evidence.tar.gz"
CAPSULE_BLOB = "1f70556031ef5f7113c9a85e8c8b6829f9af1c4f"
CAPSULE_SHA = "2991615f49b52ae2e53d3c7f49d2319641d8d816d97f1756b75af25c734fc8c8"
LEDGER_SHA = "b2f3bf6a3a48d9f00bc5d783cc8b966ac3ccad65f7a384a9d81942cea8c67a00"
DEPS = {
    FOUNDATION: {"source_sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57", "key": "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7"},
}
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
    assert c["base_commit"] == os.environ["BASE_COMMIT"]
    assert c["module_count"] == 2 and len(c["targets"]) == 2
    assert [m["endpoint_count"] for m in c["targets"]] == [6, 2]
    assert c["endpoint_count"] == sum(m["endpoint_count"] for m in c["targets"]) == 8
    assert len({m["module"] for m in c["targets"]}) == 2
    assert len({m["project"] for m in c["targets"]}) == 2
    endpoints = []
    for m in c["targets"]:
        assert re.fullmatch(r"[A-Za-z_][A-Za-z_0-9.]*", m["module"])
        assert re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", m["project"])
        assert len(m["endpoints"]) == m["endpoint_count"]
        assert all(n.startswith(m["module"] + ".") for n in m["endpoints"])
        endpoints.extend(m["endpoints"])
    assert len(set(endpoints)) == 8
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

def run(name, command, cwd=ROOT, timeout=1200, echo=True, check=True):
    rec = {"command": command, "cwd": str(cwd), "started_at": time.time()}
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
                                       stderr=subprocess.STDOUT, start_new_session=True)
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
    for module, expected in DEPS.items():
        assert sha(source_path(module).read_bytes()) == expected["source_sha256"], module

def imports_unchanged():
    sources_unchanged()
    intake = json.loads((OUT / "import-intake.json").read_text())
    for module, expected in DEPS.items():
        assert key(module) == expected["key"], module
    for name, expected in intake["restored_files"].items():
        data = (ROOT / name).read_bytes()
        assert len(data) == expected["bytes"] and sha(data) == expected["sha256"], name

def preflight():
    c = config()
    sources_unchanged()
    expected_changes = set()
    for m in c["targets"]:
        label = m["module"].rsplit(".", 1)[-1]
        source = source_path(m["module"]).read_bytes()
        assert len(source) == m["source_bytes"] and sha(source) == m["source_sha256"]
        assert re.findall(r"(?m)^import\s+([A-Za-z_][A-Za-z_0-9.]*)\s*$", source.decode()) == [FOUNDATION]
        assert not re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe)\b", source.decode())
        frozen = (HERE / m["checkpoint_source_path"]).resolve()
        assert HERE in frozen.parents and frozen.read_bytes() == source
        assert re.fullmatch(r"[0-9a-f]{40}", m["original_source_commit"])
        assert re.fullmatch(r"[0-9a-f]{40}", m["original_source_blob"])
        original_path = pathlib.PurePosixPath(m["original_source_path"])
        assert not original_path.is_absolute() and ".." not in original_path.parts
        run("original-source-fetch-" + label, ["git", "fetch", "--no-tags", "--depth=1", "origin",
                                             m["original_source_commit"]], timeout=180)
        locator = m["original_source_commit"] + ":" + m["original_source_path"]
        original = capture("original-source-show-" + label, ["git", "show", locator])
        blob = capture("original-source-blob-" + label, ["git", "rev-parse", locator]).decode().strip()
        assert source == original and blob == m["original_source_blob"]
        audit = (HERE / m["imported_audit_path"]).resolve()
        assert HERE in audit.parents and sha(audit.read_bytes()) == m["imported_audit_sha256"]
        assert audit.stat().st_size == m["imported_audit_bytes"]
        assert len(re.findall(r"(?m)^example\s*:", audit.read_text())) == m["endpoint_count"]
        assert re.findall(r"(?m)^#print axioms\s+(\S+)", audit.read_text()) == m["endpoints"]
        assert not re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe)\b", audit.read_text())
        audit_locator = m["original_source_commit"] + ":" + m["original_audit_path"]
        original_audit = capture("original-audit-show-" + label, ["git", "show", audit_locator])
        audit_blob = capture("original-audit-blob-" + label, ["git", "rev-parse", audit_locator]).decode().strip()
        assert audit.read_bytes() == original_audit and audit_blob == m["original_audit_blob"]
        registry_path = "lean/registry.d/" + m["project"] + ".json"
        registry = json.loads((ROOT / registry_path).read_text())
        assert set(registry) == {m["project"]}
        record = registry[m["project"]]
        assert record["id"] == m["project"]
        assert record["roots"] == [m["module"]] and record["modules"] == [m["module"]]
        assert record["endpoints"] == m["endpoints"]
        assert record["endpoint_modules"] == {name: m["module"] for name in m["endpoints"]}
        expected_changes.update([str(source_path(m["module"]).relative_to(ROOT)), registry_path])
    protected = ["tools/verify.py", "tools/lean_source.py", "lean/lean-toolchain",
                 "lean/lakefile.toml", "lean/lake-manifest.json", "lean/registry.json",
                 ".github/workflows/verify.yml",
                 "research/checkpoints/serotine92-incoming-predecessor-prefix/fetch_snapshot_refs.py"]
    for path in protected:
        name = "protected-" + path.replace("/", "_")
        original = capture(name, ["git", "show", c["base_commit"] + ":" + path], check=False)
        record = json.loads((OUT / (name + ".json")).read_text())
        if record["returncode"] == 0:
            assert (ROOT / path).read_bytes() == original, path
        else:
            assert not (ROOT / path).exists(), path
    changed = capture("lean-change-scope",
        ["git", "diff", "--name-only", c["base_commit"], "HEAD", "--", "lean/"]).decode().splitlines()
    assert set(changed) == expected_changes, changed
    assert (LEAN / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.19.0"
    assert "LEAN4CHECKER" not in os.environ
    save("preflight.json", {"status": "passed", "config": c,
                           "config_sha256": sha((HERE / "gate-config.json").read_bytes()),
                           "p196": "UNRESOLVED"})

def restore():
    c = config()
    capsule_blob = capture("import-capsule-blob",
        ["git", "rev-parse", "HEAD:" + CAPSULE_REL]).decode().strip()
    assert capsule_blob == CAPSULE_BLOB, "Unexpected original capsule Git blob"
    payload = (ROOT / CAPSULE_REL).read_bytes()
    assert len(payload) == 5577941 and sha(payload) == CAPSULE_SHA
    restored = {}
    with tarfile.open(ROOT / CAPSULE_REL, "r:gz") as archive:
        members = archive.getmembers()
        assert all(m.isfile() for m in members)
        assert len({m.name for m in members}) == len(members), "Duplicate archive member"
        named = {m.name: m for m in members}
        manifest_raw = archive.extractfile(named["SHA256SUMS.json"]).read()
        records = json.loads(manifest_raw)
        assert len(records) == 66 and set(named) == set(records) | {"SHA256SUMS.json"}
        data_by_name = {}
        for name, record in records.items():
            path = pathlib.PurePosixPath(name)
            assert not path.is_absolute() and ".." not in path.parts
            data = archive.extractfile(named[name]).read()
            assert len(data) == record["bytes"] and sha(data) == record["sha256"], name
            data_by_name[name] = data
        allowed = set()
        for module in DEPS:
            stem = module.replace(".", "/")
            allowed.update("lean/.lake/build/lib/lean/" + stem + ext
                           for ext in [".ilean", ".ilean.hash", ".olean", ".olean.hash", ".trace"])
            allowed.update("lean/.lake/build/ir/" + stem + ext for ext in [".c", ".c.hash"])
            source_name = "actual-files/" + str(source_path(module).relative_to(ROOT))
            assert source_path(module).read_bytes() == data_by_name[source_name]
        assert len(allowed) == 7
        for name in sorted(allowed):
            data = data_by_name["actual-files/" + name]
            destination = ROOT / name
            assert not destination.exists(), "Import destination must be fresh: " + name
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(data)
            restored[name] = {"bytes": len(data), "sha256": sha(data)}
        ledger_bytes = data_by_name["actual-kernel-replay-ok.json"]
        assert len(ledger_bytes) == 130 and sha(ledger_bytes) == LEDGER_SHA
        ledger = json.loads(ledger_bytes)
        assert all(m["module"] not in ledger and key(m["module"]) is None for m in c["targets"])
        ledger_path = LEAN / ".lake/kernel-replay-ok.json"
        assert not ledger_path.exists(), "Unexpected pre-existing replay ledger"
        ledger_path.write_bytes(ledger_bytes)
        (OUT / "original-kernel-replay-ok.json").write_bytes(ledger_bytes)
        # Preserve the genuine Foundation intake receipt byte-for-byte.
        # Its original seven companion records must match this exact restoration.
        foundation_bytes = data_by_name["import-intake.json"]
        foundation = json.loads(foundation_bytes)
        assert foundation["status"] == "passed"
        assert foundation["foundation_key"] == DEPS[FOUNDATION]["key"]
        assert foundation["ledger_manually_changed"] is False
        original_files = {r["path"]: {"bytes": r["bytes"], "sha256": r["sha256"]}
                          for r in foundation["restored_files"]}
        assert len(original_files) == 7 and original_files == restored
        (OUT / "original-foundation-intake.json").write_bytes(foundation_bytes)
        (OUT / "original-SHA256SUMS.json").write_bytes(manifest_raw)
    save("import-intake.json", {"status": "passed", "capsule_commit": CAPSULE_COMMIT,
         "capsule_path": CAPSULE_REL, "capsule_git_blob": capsule_blob, "capsule_sha256": CAPSULE_SHA,
         "validated_members": 66, "restored_files": restored,
         "original_ledger_sha256": LEDGER_SHA, "ledger_manually_changed": False,
         "dependency_provenance": "original-foundation-intake.json copied unchanged from original capsule import-intake.json",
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

def axiom_audit(m):
    label = m["module"].rsplit(".", 1)[-1]
    destination = OUT / ("target-imported-type-audit-" + label + ".lean")
    shutil.copyfile(HERE / m["imported_audit_path"], destination)
    raw = run("target-imported-type-audit-" + label,
              ["lake", "env", "lean", "-DwarningAsError=true", str(destination)], cwd=LEAN)
    rows = [(n, re.findall(r"[A-Za-z_][A-Za-z_0-9.]*", axioms))
            for n, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", raw)]
    rows += [(n, []) for n in re.findall(r"'([^']+)' does not depend on any axioms", raw)]
    assert len(rows) == m["endpoint_count"] and len(dict(rows)) == len(rows)
    observed = dict(rows)
    assert set(observed) == set(m["endpoints"])
    assert all(set(a) <= ALLOWED for a in observed.values())
    return observed

def verify():
    c = config()
    targets = [m["module"] for m in c["targets"]]
    imports_unchanged()
    ledger_path = LEAN / ".lake/kernel-replay-ok.json"
    assert sha(ledger_path.read_bytes()) == LEDGER_SHA
    assert all(key(target) is None for target in targets), "Targets require their first actual compilations"
    target_before = {}
    for target in targets:
        label = target.rsplit(".", 1)[-1]
        raw = run("target-build-" + label, ["lake", "build", target], cwd=LEAN, timeout=1200)
        assert not re.search(r"\bwarning:", raw), "Strict compilation emitted a warning"
        for module in DEPS:
            assert not re.search(r"(?:Built|Building)\s+" + re.escape(module) + r"(?=\s|$)", raw), module
        imports_unchanged()
        target_before[target] = key(target)
        assert target_before[target] is not None
        assert sha(ledger_path.read_bytes()) == LEDGER_SHA
    run("canonical-verifier", ["python3", "tools/verify.py", "--changed",
                              c["base_commit"], "--report-json", str(OUT / "verification.json")])
    imports_unchanged()
    assert {target: key(target) for target in targets} == target_before
    report = json.loads((OUT / "verification.json").read_text())
    head = capture("verified-source-head", ["git", "rev-parse", "HEAD"]).decode().strip()
    assert report["status"] == "passed" and not report["errors"] and report["mode"] == "changed"
    assert report["base"] == c["base_commit"] and report["source_commit"] == head
    assert all(report["source_modules_sha256"][m["module"]] == m["source_sha256"] for m in c["targets"])
    assert report["requested_build_modules"] == sorted(targets)
    assert report["requested_audit_projects"] == sorted(m["project"] for m in c["targets"])
    assert report["phases"]["rules"]["status"] == "passed" and not report["phases"]["rules"]["errors"]
    build = report["phases"]["build"]
    assert build["status"] == "passed" and build["returncode"] == 0 and build["selected_module_count"] == 2
    replay = report["phases"]["kernel_replay"]
    assert replay["status"] == "passed" and not replay["errors"] and replay["incomplete_count"] == 0
    assert replay["module_count"] == 2 and replay["requested_replay_count"] == 2
    assert replay["accepted_unchanged_count"] == 0
    assert replay["accepted_module_keys"] == target_before
    phase = report["phases"]["axioms"]
    assert phase["status"] == "passed" and not phase["errors"] and phase["endpoint_entries_checked"] == 8
    observed = {}
    module_results = {}
    for m in c["targets"]:
        target = m["module"]
        audit = report["endpoint_audits"][m["project"]]
        assert audit["requested"] == m["endpoints"]
        assert set(audit["observed_axioms"]) == set(m["endpoints"])
        assert all(set(a) <= ALLOWED for a in audit["observed_axioms"].values())
        expanded = axiom_audit(m)
        assert expanded == audit["observed_axioms"]
        observed.update(expanded)
        assert key(target) == target_before[target] and sha(source_path(target).read_bytes()) == m["source_sha256"]
        obj = mbase(target).with_suffix(".olean").read_bytes()
        trace = mbase(target).with_suffix(".trace").read_bytes()
        module_results[target] = {"source_sha256": m["source_sha256"], "source_bytes": m["source_bytes"],
            "original_source_commit": m["original_source_commit"], "object_sha256": sha(obj),
            "object_bytes": len(obj), "trace_sha256": sha(trace), "trace_bytes": len(trace),
            "accepted_key": key(target), "endpoints": m["endpoints"], "strict_build": "passed",
            "same_object_official_replay": "passed", "expanded_imported_type_axiom_audit": "passed"}
    assert len(observed) == 8
    imports_unchanged()
    checker_clean("after-verification")
    identity = json.loads((OUT / "official-checker-identity.json").read_text())
    executable = LEAN / ".lake/lean4checker/.lake/build/bin/lean4checker"
    assert sha(executable.read_bytes()) == identity["executable_sha256"]
    original_ledger = json.loads((OUT / "original-kernel-replay-ok.json").read_text())
    actual_ledger = json.loads(ledger_path.read_text())
    assert actual_ledger == {**original_ledger, **target_before}
    save("acceptance.json", {"status": "passed", "source_commit": head, "module_results": module_results,
         "target_keys": target_before, "endpoints": [n for m in c["targets"] for n in m["endpoints"]],
         "axioms": observed, "strict_build_count": 2, "fresh_official_replay_count": 2,
         "canonical_endpoint_audit_count": 8, "expanded_imported_type_audit_count": 8,
         "reused_import_keys": {module: key(module) for module in DEPS},
         "dependency_compilations": 0, "dependency_replays": 0, "ledger_manually_changed": False,
         "import_provenance_commit": CAPSULE_COMMIT,
         "mathematical_author": c["mathematical_author"], "source_api_reviewer": c["source_api_reviewer"],
         "native_executor": c["native_executor"], "p196": "UNRESOLVED"})

def poststate(stage):
    observations = {}
    failures = []
    for module, expected in DEPS.items():
        observed = {"key": key(module),
                    "source_sha256": sha(source_path(module).read_bytes()) if source_path(module).exists() else None}
        observations[module] = observed
        if observed != expected:
            failures.append(module)
    intake_path = OUT / "import-intake.json"
    companions = {}
    if intake_path.exists():
        intake = json.loads(intake_path.read_text())
        for name, expected in intake["restored_files"].items():
            path = ROOT / name
            actual = {"bytes": path.stat().st_size, "sha256": sha(path.read_bytes())} if path.exists() else None
            companions[name] = actual
            if actual != expected:
                failures.append(name)
    else:
        failures.append("Import intake did not complete")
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
         "dependencies": observations, "companions": companions, "checker": checker_state,
         "failures": failures, "original_command_failure_preserved": True})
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
    targets = c.get("targets", [])
    modules = list(DEPS) + [m["module"] for m in targets
        if re.fullmatch(r"[A-Za-z_][A-Za-z_0-9.]*", m.get("module", ""))]
    paths = []
    for module in modules:
        p = mbase(module)
        ir = LEAN / ".lake/build/ir" / module.replace(".", "/")
        paths += [source_path(module)] + list(p.parent.glob(p.name + ".*")) + list(ir.parent.glob(ir.name + ".*"))
    paths += [HERE / "gate.py", HERE / "persist.py", HERE / "gate-config.json",
              ROOT / ".github/workflows/research-r92-outer11-earlier-controls.yml",
              ROOT / "tools/verify.py", ROOT / "tools/lean_source.py", LEAN / "lean-toolchain",
              ROOT / "research/checkpoints/serotine92-incoming-predecessor-prefix/fetch_snapshot_refs.py"]
    for m in targets:
        paths += [HERE / m["checkpoint_source_path"], HERE / m["imported_audit_path"],
                  ROOT / ("lean/registry.d/" + m["project"] + ".json")]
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
    print(json.dumps({"evidence_directory": str(OUT), "acceptance_present": (OUT / "acceptance.json").exists()}), flush=True)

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

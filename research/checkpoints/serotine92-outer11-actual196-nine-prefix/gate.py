#!/usr/bin/env python3
"""Verify the frozen actual196 nine-prefix wrapper and exact zero-seven control."""
import argparse, hashlib, json, os, pathlib, re, resource, shutil, signal, subprocess, tarfile, time, traceback
import accepted_union

ROOT = pathlib.Path(__file__).resolve().parents[3]
LEAN = ROOT / "lean"
HERE = pathlib.Path(__file__).resolve().parent
OUT = pathlib.Path(os.environ["RUNNER_TEMP"]) / "r92-nine-prefix-and-control-evidence"
OUT.mkdir(parents=True, exist_ok=True)
WORK = OUT / "native-source"
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
IMPORTS = json.loads((HERE / "accepted-imports.json").read_text())
DEPS, BARE_DEPS, TRACED_DEPS = IMPORTS["lake"], IMPORTS["bare"], IMPORTS["traced"]
LEDGER_SHA = IMPORTS["ledger"]["sha256"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def save(name, data):
    path = OUT / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")

def config():
    c = json.loads((HERE / "gate-config.json").read_text())
    assert c["schema"] == IMPORTS["schema"] == 1
    assert c["ready"] is True and IMPORTS["ready"] is True
    assert sha((HERE / "accepted-imports.json").read_bytes()) == c["accepted_imports_sha256"]
    assert sha((HERE / "accepted_union.py").read_bytes()) == c["accepted_union_sha256"]
    assert c["base_commit"] == os.environ["BASE_COMMIT"] == IMPORTS["carriers"]["integrated"]["commit"]
    assert len(DEPS) == c["expected_lake_import_modules"] == 18
    assert len(BARE_DEPS) == c["expected_bare_import_modules"] == 27
    assert len(TRACED_DEPS) == c["expected_original_trace_import_modules"] == 3
    assert not set(DEPS) & set(BARE_DEPS)
    assert not (set(DEPS) | set(BARE_DEPS)) & set(TRACED_DEPS)
    assert len(DEPS) + len(BARE_DEPS) + len(TRACED_DEPS) == c["expected_import_modules"] == 48
    assert 7 * len(DEPS) + len(BARE_DEPS) + 2 * len(TRACED_DEPS) == c["expected_import_products"] == 159
    assert c["verification_route"] == "offline-direct-native" and c["active_source_integration"] is False
    assert len(c["modules"]) == 2 and len(set(c["modules"])) == 2
    assert set(c["sources"]) == set(c["modules"])
    assert not set(c["modules"]) & (set(DEPS) | set(BARE_DEPS) | set(TRACED_DEPS))
    assert all(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9.]*", m) for m in c["modules"])
    assert c["endpoint_count"] == 2 and len(c["endpoints"]) == len(set(c["endpoints"])) == 2
    assert c["endpoints"] == [n for m in c["modules"] for n in c["sources"][m]["endpoints"]]
    assert all(n.startswith(c["sources"][m]["declaration_namespace"] + ".")
               for m in c["modules"] for n in c["sources"][m]["endpoints"])
    assert [n for a in c["imported_audits"] for n in a["endpoints"]] == c["endpoints"]
    assert all(set(p["direct_imports"]) <= set(DEPS) | set(BARE_DEPS) | set(TRACED_DEPS) for p in c["sources"].values())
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

def run(name, command, cwd=ROOT, timeout=1200, echo=True, check=True, env=None, output_name=None):
    child_env = dict(os.environ)
    child_env.update(env or {})
    rec = {"command": command, "cwd": str(cwd), "started_at": time.time()}
    rec.update(LEAN_PATH=child_env.get("LEAN_PATH"), LEAN_SYSROOT=child_env.get("LEAN_SYSROOT"),
               LEAN_NUM_THREADS=child_env.get("LEAN_NUM_THREADS"))
    save(name + ".started.json", rec)
    log = OUT / (output_name or (name + ".log"))
    assert log.parent == OUT
    rec["log_path"] = log.name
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
    for module, expected in {**DEPS, **BARE_DEPS, **TRACED_DEPS}.items():
        path = source_path(module)
        if path.exists():
            assert sha(path.read_bytes()) == expected["source_sha256"], module

def imports_unchanged():
    sources_unchanged()
    intake = json.loads((OUT / "import-intake.json").read_text())
    assert intake["status"] == "passed" and intake["intake_completed"] is True
    assert len(intake["restored_files"]) == config()["expected_import_products"]
    for module, expected in {**DEPS, **BARE_DEPS, **TRACED_DEPS}.items():
        path = OUT / "accepted-sources" / (module.replace(".", "/") + ".lean")
        assert path.stat().st_size == expected["source_bytes"]
        assert sha(path.read_bytes()) == expected["source_sha256"], module
        assert source_path(module).exists() == intake["active_source_presence"][module]
        obj = mbase(module).with_suffix(".olean")
        assert obj.stat().st_size == expected["object_bytes"] and sha(obj.read_bytes()) == expected["object_sha256"]
        if module in DEPS or module in TRACED_DEPS:
            trace = mbase(module).with_suffix(".trace")
            assert trace.stat().st_size == expected["trace_bytes"] and sha(trace.read_bytes()) == expected["trace_sha256"]
            assert key(module) == expected["key"], module
        if module not in DEPS:
            extensions = [".olean.hash", ".ilean", ".ilean.hash"]
            if module not in TRACED_DEPS:
                extensions.append(".trace")
            for ext in extensions:
                assert not mbase(module).with_suffix(ext).exists(), "No synthetic companion"
            for ext in [".c", ".c.hash"]:
                assert not (LEAN / ".lake/build/ir" / module.replace(".", "/")).with_suffix(ext).exists()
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
        assert set(pin["direct_imports"]) <= set(DEPS) | set(BARE_DEPS) | set(TRACED_DEPS) | set(c["modules"]) | {"Std"}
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

def restore():
    c = config()
    intake = accepted_union.restore(ROOT, LEAN, HERE, OUT, IMPORTS, run, capture, sha, save)
    assert len(intake["restored_files"]) == c["expected_import_products"]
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
        "dependency_compilations": 0, "dependency_replays": 0, "p196": "UNRESOLVED"}
    save("offline-verification.json", native)
    if failures:
        raise RuntimeError("Offline native failures preserved: " + ", ".join(failures))
    assert native["strict_build_count"] == 2 and native["fresh_official_replay_count"] == 2
    assert native["imported_type_axiom_audit_count"] == 2
    observed = {name: axioms for row in results.values() for name, axioms in row["axioms"].items()}
    assert set(observed) == set(c["endpoints"])
    save("acceptance.json", {**native, "endpoints": c["endpoints"], "axioms": observed,
        "source_modules_sha256": {m: c["sources"][m]["source_sha256"] for m in c["modules"]},
        "original_source_commits": {m: c["sources"][m]["original_source_commit"] for m in c["modules"]},
        "reused_import_keys": {m: key(m) for m in DEPS},
        "reused_original_trace_keys": {m: key(m) for m in TRACED_DEPS},
        "reused_bare_objects": {m: p["object_sha256"] for m, p in BARE_DEPS.items()},
        "mathematical_author": c["mathematical_author"], "source_api_reviewer": c["source_api_reviewer"],
        "native_executor": c["native_executor"]})

def poststate(stage):
    observations = {}
    failures = []
    for module, expected in {**DEPS, **BARE_DEPS, **TRACED_DEPS}.items():
        source = OUT / "accepted-sources" / (module.replace(".", "/") + ".lean")
        obj = mbase(module).with_suffix(".olean")
        observed = {"source_sha256": sha(source.read_bytes()) if source.exists() else None,
                    "object_sha256": sha(obj.read_bytes()) if obj.exists() else None}
        if module in DEPS or module in TRACED_DEPS:
            observed["key"] = key(module)
        observations[module] = observed
        if any(observed[field] != expected[field] for field in observed):
            failures.append(module)
    try:
        imports_unchanged()
    except BaseException as error:
        failures.append("Import or ledger poststate: " + repr(error))
    checker = LEAN / ".lake/lean4checker"
    checker_state = {"present": checker.exists(), "fresh_checker_required": True}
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
    modules = list(DEPS) + list(BARE_DEPS) + list(TRACED_DEPS) + [
        m for m in c.get("modules", []) if re.fullmatch(r"[A-Za-z_][A-Za-z_0-9.]*", m)]
    paths = []
    for module in modules:
        p = mbase(module)
        ir = LEAN / ".lake/build/ir" / module.replace(".", "/")
        paths += [source_path(module)] + list(p.parent.glob(p.name + ".*")) + list(ir.parent.glob(ir.name + ".*"))
    paths += [HERE / "gate.py", HERE / "persist.py", HERE / "gate-config.json",
              HERE / "accepted-imports.json", HERE / "accepted_union.py",
              ROOT / ".github/workflows/research-r92-nine-prefix-and-control.yml",
              HERE / "peer-handoff.json", HERE / "accepted-neighbor-reference.json",
              HERE / "INDEPENDENT_SOURCE_TYPE_REVIEW.md", HERE / "ZERO_SEVEN_CONTROL_REVIEW.md",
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

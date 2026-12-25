#!/usr/bin/env python3
"""Finite four-module gate reusing authenticated accepted and compiled import bytes."""
import argparse, hashlib, json, os, pathlib, re, resource, shutil, signal, subprocess, tarfile, time, traceback

ROOT = pathlib.Path(__file__).resolve().parents[3]
LEAN = ROOT / "lean"
HERE = pathlib.Path(__file__).resolve().parent
OUT = pathlib.Path(os.environ["RUNNER_TEMP"]) / "r92-outer11-support-evidence"
OUT.mkdir(parents=True, exist_ok=True)
PREFIX = "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"
FOUNDATION = "P196.Foundations.LychrelDigitSums"
INCOMING = "P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix"
PHYSICAL = "P196.Actual196NongrowthAdjacency.OuterElevenSupport"
SCALAR = "P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport"
PREBUILT_MODULES = [PHYSICAL, SCALAR]
FAILED_CAPSULE_REL = "research/checkpoints/serotine92-outer11-support/evidence/run-51666697234-1/actual-evidence.tar.gz"
FAILED_CAPSULE_SHA = "49c2006fe8771ef43e3975c6aeb640d2b556a87783c89336f9769a55cf3bc332"
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
CAPSULE_COMMIT = "37e939127d4b814595dfe62a9826050ade0133ec"
CAPSULE_REL = "research/checkpoints/serotine92-incoming-predecessor-prefix/evidence/run-51660194844-1/actual-evidence.tar.gz"
CAPSULE_SHA = "2991615f49b52ae2e53d3c7f49d2319641d8d816d97f1756b75af25c734fc8c8"
LEDGER_SHA = "b2f3bf6a3a48d9f00bc5d783cc8b966ac3ccad65f7a384a9d81942cea8c67a00"
DEPS = {
    INCOMING: {"source_sha256": "f9e2424ee00c27179d752c52c7d8f779f3f9c9f6d95cbd2a34060d2eb49693f6", "key": "ca4741a42e6b873391298588f88a3cf6fcbb4bc64081b2326509496b0daa4da3"},
    FOUNDATION: {"source_sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57", "key": "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7"},
    PREFIX: {"source_sha256": "16c980f7c35972080a9e03e614b763f89082cf1f0da95492be0f5573ef62b1da", "key": "f6bfa0ed8501ca1a0ae8cf7c14e50037993b3546423deef0e2d52b317625b0a9"},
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
    assert len(c["modules"]) == 4 and len(set(c["modules"])) == 4
    assert set(c["sources"]) == set(c["modules"])
    assert all(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9.]*", m) for m in c["modules"])
    assert re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", c["project"])
    assert c["endpoint_count"] == 11 and len(c["endpoints"]) == 11
    assert len(set(c["endpoints"])) == 11
    assert c["endpoints"] == [name for m in c["modules"] for name in c["sources"][m]["endpoints"]]
    assert all(name.startswith(m + ".") for m in c["modules"] for name in c["sources"][m]["endpoints"])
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
    if (OUT / "prebuilt-progress.json").exists():
        prebuilt_unchanged()

def preflight():
    c = config()
    sources_unchanged()
    assert re.fullmatch(r"[0-9a-f]{40}", c["original_source_commit"])
    source_commits = {p.get("original_source_commit", c["original_source_commit"]) for p in c["sources"].values()}
    for commit in sorted(source_commits):
        assert re.fullmatch(r"[0-9a-f]{40}", commit)
        run("original-source-fetch-" + commit[:12],
            ["git", "fetch", "--no-tags", "--depth=1", "origin", commit], timeout=180)
    for module in c["modules"]:
        pin = c["sources"][module]
        source = source_path(module).read_bytes()
        assert len(source) == pin["source_bytes"] and sha(source) == pin["source_sha256"], module
        assert re.findall(r"(?m)^import\s+([A-Za-z_][A-Za-z_0-9.]*)\s*$", source.decode()) == pin["direct_imports"], module
        assert set(pin["direct_imports"]) <= set(DEPS) | set(c["modules"]) | {"Std"}
        assert re.fullmatch(r"[0-9a-f]{40}", pin["original_source_blob"])
        path = pathlib.PurePosixPath(pin["original_source_path"])
        assert not path.is_absolute() and ".." not in path.parts
        locator = pin.get("original_source_commit", c["original_source_commit"]) + ":" + pin["original_source_path"]
        suffix = module.rsplit(".", 1)[-1]
        original = capture("original-source-show-" + suffix, ["git", "show", locator])
        blob = capture("original-source-blob-" + suffix, ["git", "rev-parse", locator]).decode().strip()
        assert source == original and blob == pin["original_source_blob"], module
    audit = (HERE / c["imported_audit_path"]).resolve()
    assert HERE in audit.parents and sha(audit.read_bytes()) == c["imported_audit_sha256"]
    registry_path = "lean/registry.d/" + c["project"] + ".json"
    registry = json.loads((ROOT / registry_path).read_text())
    assert set(registry) == {c["project"]}
    record = registry[c["project"]]
    assert record["id"] == c["project"]
    assert record["roots"] == c["roots"] and record["modules"] == c["modules"]
    assert record["endpoints"] == c["endpoints"]
    assert record["endpoint_modules"] == {name: m for m in c["modules"] for name in c["sources"][m]["endpoints"]}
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
    expected = {str(source_path(m).relative_to(ROOT)) for m in c["modules"]} | {registry_path}
    assert set(changed) == expected, changed
    assert (LEAN / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.19.0"
    assert "LEAN4CHECKER" not in os.environ
    save("preflight.json", {"status": "passed", "config": c,
         "config_sha256": sha((HERE / "gate-config.json").read_bytes()), "p196": "UNRESOLVED"})

def restore():
    c = config()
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
        assert len(allowed) == 21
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
        assert all(m not in ledger and key(m) is None for m in c["modules"])
        assert ledger.get(INCOMING) == DEPS[INCOMING]["key"]
        ledger_path = LEAN / ".lake/kernel-replay-ok.json"
        assert not ledger_path.exists(), "Unexpected pre-existing replay ledger"
        ledger_path.write_bytes(ledger_bytes)
        (OUT / "original-kernel-replay-ok.json").write_bytes(ledger_bytes)
        # Preserve the actual original receipt byte-for-byte; no new acceptance is invented.
        dependency_bytes = data_by_name["dependency-acceptance.json"]
        dependency = json.loads(dependency_bytes)
        assert dependency["status"] == "freshly-checked-regeneration"
        assert dependency["prefix_key"] == DEPS[PREFIX]["key"]
        assert dependency["source_sha256"] == DEPS[PREFIX]["source_sha256"]
        assert dependency["new_mathematical_credit"] == 0
        assert dependency["ledger_manually_changed"] is False
        assert len(dependency["observed_axioms"]) == 16
        assert all(set(a) <= ALLOWED for a in dependency["observed_axioms"].values())
        (OUT / "dependency-acceptance.json").write_bytes(dependency_bytes)
        incoming_bytes = data_by_name["acceptance.json"]
        incoming = json.loads(incoming_bytes)
        assert incoming["status"] == "passed" and incoming["target_key"] == DEPS[INCOMING]["key"]
        assert incoming["source_sha256"] == DEPS[INCOMING]["source_sha256"]
        assert len(incoming["endpoints"]) == 6 and set(incoming["axioms"]) == set(incoming["endpoints"])
        assert all(set(a) <= ALLOWED for a in incoming["axioms"].values())
        (OUT / "incoming-acceptance.json").write_bytes(incoming_bytes)
        (OUT / "original-SHA256SUMS.json").write_bytes(manifest_raw)
    save("import-intake.json", {"status": "passed", "capsule_commit": CAPSULE_COMMIT,
         "capsule_path": CAPSULE_REL, "capsule_sha256": CAPSULE_SHA,
         "validated_members": 66, "restored_files": restored,
         "original_ledger_sha256": LEDGER_SHA, "ledger_manually_changed": False,
         "dependency_provenance": "dependency-acceptance.json and incoming-acceptance.json copied unchanged from original capsule",
         "old_modules_built": [], "old_modules_replayed": [], "new_mathematical_credit": 0})
    imports_unchanged()
    restore_compiled_progress(c)

def prebuilt_unchanged():
    receipt = json.loads((OUT / "prebuilt-progress.json").read_text())
    assert receipt["status"] == "compiled-pending-replay"
    assert receipt["modules"] == PREBUILT_MODULES
    assert set(receipt["source_modules_sha256"]) == set(PREBUILT_MODULES)
    assert set(receipt["object_trace_keys"]) == set(PREBUILT_MODULES)
    for module in PREBUILT_MODULES:
        assert sha(source_path(module).read_bytes()) == receipt["source_modules_sha256"][module]
        assert key(module) == receipt["object_trace_keys"][module]
    assert len(receipt["restored_files"]) == 14
    for name, expected in receipt["restored_files"].items():
        data = (ROOT / name).read_bytes()
        assert len(data) == expected["bytes"] and sha(data) == expected["sha256"], name

def restore_compiled_progress(c):
    payload = (ROOT / FAILED_CAPSULE_REL).read_bytes()
    assert len(payload) == 5977868 and sha(payload) == FAILED_CAPSULE_SHA
    ledger_path = LEAN / ".lake/kernel-replay-ok.json"
    assert sha(ledger_path.read_bytes()) == LEDGER_SHA
    with tarfile.open(ROOT / FAILED_CAPSULE_REL, "r:gz") as archive:
        members = archive.getmembers()
        assert all(m.isfile() for m in members)
        assert len({m.name for m in members}) == len(members)
        named = {m.name: m for m in members}
        manifest_raw = archive.extractfile(named["SHA256SUMS.json"]).read()
        records = json.loads(manifest_raw)
        assert len(records) == 180 and set(named) == set(records) | {"SHA256SUMS.json"}
        original = {}
        for name, record in records.items():
            path = pathlib.PurePosixPath(name)
            assert not path.is_absolute() and ".." not in path.parts
            data = archive.extractfile(named[name]).read()
            assert len(data) == record["bytes"] and sha(data) == record["sha256"], name
            original[name] = data
        intake = json.loads((OUT / "import-intake.json").read_text())
        for path in intake["restored_files"]:
            assert (ROOT / path).read_bytes() == original["actual-files/" + path], path
        for module in DEPS:
            path = str(source_path(module).relative_to(ROOT))
            assert source_path(module).read_bytes() == original["actual-files/" + path]
        assert original["actual-kernel-replay-ok.json"] == ledger_path.read_bytes()
        assert json.loads(original["poststate-verify.json"])["status"] == "passed"
        assert json.loads(original["prebuilt-physical-original-poststate.json"])["status"] == "passed"
        build_names = {
            PHYSICAL: "prebuilt-physical-original-build",
            SCALAR: "target-build-OuterElevenScalarSupport",
        }
        expected_objects = {
            PHYSICAL: ("5ef45cccd1477510c75a5c1cd031e2b81438f885145c3cf75d7bbb314b6f6dae",
                       "1cc2797c04841b2eb7de3abb1fa9c84888690d65fdb686cefaf1519ff8fef2b1"),
            SCALAR: ("9b6a15fda89cdb9e9cc4d673354087eb726a8507bde08a7c9a29d730fb6a839c",
                     "3206cfb53faf87133ac93af2125c57eff452f26290d000ebb6b48273c94a9a8b"),
        }
        restored = {}
        for module in PREBUILT_MODULES:
            module_source = original["actual-files/" + str(source_path(module).relative_to(ROOT))]
            assert source_path(module).read_bytes() == module_source
            assert sha(module_source) == c["sources"][module]["source_sha256"]
            build_name = build_names[module]
            build = json.loads(original[build_name + ".json"])
            assert build["command"] == ["lake", "build", module]
            assert build["returncode"] == 0 and build["timeout"] is False
            assert build["log_sha256"] == sha(original[build_name + ".log"])
            stem = module.replace(".", "/")
            allowed = {"lean/.lake/build/lib/lean/" + stem + ext
                       for ext in [".ilean", ".ilean.hash", ".olean", ".olean.hash", ".trace"]}
            allowed.update("lean/.lake/build/ir/" + stem + ext for ext in [".c", ".c.hash"])
            assert len(allowed) == 7
            for name in sorted(allowed):
                data = original["actual-files/" + name]
                destination = ROOT / name
                assert not destination.exists(), name
                destination.parent.mkdir(parents=True, exist_ok=True)
                destination.write_bytes(data)
                restored[name] = {"bytes": len(data), "sha256": sha(data)}
            assert sha(mbase(module).with_suffix(".olean").read_bytes()) == expected_objects[module][0]
            assert sha(mbase(module).with_suffix(".trace").read_bytes()) == expected_objects[module][1]
            for suffix in ["json", "log", "started.json"]:
                (OUT / ("prebuilt-original-" + module.rsplit(".", 1)[-1] + "-build." + suffix)).write_bytes(
                    original[build_name + "." + suffix])
        assert len(restored) == 14
        (OUT / "prebuilt-original-poststate.json").write_bytes(original["poststate-verify.json"])
        (OUT / "prebuilt-physical-earlier-poststate.json").write_bytes(
            original["prebuilt-physical-original-poststate.json"])
        (OUT / "prebuilt-prior-progress.json").write_bytes(original["prebuilt-progress.json"])
        (OUT / "prebuilt-original-SHA256SUMS.json").write_bytes(manifest_raw)
    assert sha(ledger_path.read_bytes()) == LEDGER_SHA
    assert all(module not in json.loads(ledger_path.read_text()) for module in PREBUILT_MODULES)
    save("prebuilt-progress.json", {"status": "compiled-pending-replay",
         "source_commit": "a97fbff58d77a3074d5680edbe4c3a0fd2528bbe",
         "failed_evidence_commit": "674b119ef189bc2e5c2cf7120c4d0c0f3f4d8979",
         "earlier_physical_evidence_commit": "2fe2d83e9784aac91b0956d78f77679e0a09d85c",
         "capsule_path": FAILED_CAPSULE_REL, "capsule_sha256": FAILED_CAPSULE_SHA,
         "validated_members": 180, "modules": PREBUILT_MODULES,
         "source_modules_sha256": {m: sha(source_path(m).read_bytes()) for m in PREBUILT_MODULES},
         "object_trace_keys": {m: key(m) for m in PREBUILT_MODULES}, "restored_files": restored,
         "native_acceptance": False, "ledger_manually_changed": False,
         "direct_rebuild_required": False, "official_replay_and_endpoint_audit_required": True})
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

def axiom_audit(c):
    destination = OUT / "target-imported-type-audit.lean"
    shutil.copyfile(HERE / c["imported_audit_path"], destination)
    raw = run("target-imported-type-audit", ["lake", "env", "lean", str(destination)], cwd=LEAN)
    rows = [(n, re.findall(r"[A-Za-z_][A-Za-z_0-9.]*", axioms))
            for n, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", raw)]
    rows += [(n, []) for n in re.findall(r"'([^']+)' does not depend on any axioms", raw)]
    assert len(rows) == c["endpoint_count"] and len(dict(rows)) == len(rows)
    observed = dict(rows)
    assert set(observed) == set(c["endpoints"])
    assert all(set(a) <= ALLOWED for a in observed.values())
    return observed

def verify():
    c = config()
    imports_unchanged()
    ledger_path = LEAN / ".lake/kernel-replay-ok.json"
    assert sha(ledger_path.read_bytes()) == LEDGER_SHA
    prebuilt_unchanged()
    assert all(key(m) is None for m in c["modules"] if m not in PREBUILT_MODULES)
    assert all(m not in json.loads(ledger_path.read_text()) for m in PREBUILT_MODULES)
    target_keys = {m: key(m) for m in PREBUILT_MODULES}
    for target in c["modules"]:
        if target in PREBUILT_MODULES:
            continue
        raw = run("target-build-" + target.rsplit(".", 1)[-1], ["lake", "build", target], cwd=LEAN)
        for module in [*DEPS, *PREBUILT_MODULES]:
            assert not re.search(r"(?:Built|Building)\s+" + re.escape(module) + r"(?=\s|$)", raw), module
        imports_unchanged()
        assert all(key(m) == value for m, value in target_keys.items())
        target_keys[target] = key(target)
        assert target_keys[target] is not None
        assert sha(ledger_path.read_bytes()) == LEDGER_SHA
    run("canonical-verifier", ["python3", "tools/verify.py", "--changed",
                              c["base_commit"], "--report-json", str(OUT / "verification.json")])
    imports_unchanged()
    assert all(key(m) == value for m, value in target_keys.items())
    report = json.loads((OUT / "verification.json").read_text())
    head = capture("verified-source-head", ["git", "rev-parse", "HEAD"]).decode().strip()
    assert report["status"] == "passed" and not report["errors"] and report["mode"] == "changed"
    assert report["base"] == c["base_commit"] and report["source_commit"] == head
    for m in c["modules"]:
        assert report["source_modules_sha256"][m] == c["sources"][m]["source_sha256"]
    assert report["requested_build_modules"] == sorted(c["modules"])
    assert report["requested_audit_projects"] == [c["project"]]
    assert report["phases"]["rules"]["status"] == "passed" and not report["phases"]["rules"]["errors"]
    build = report["phases"]["build"]
    assert build["status"] == "passed" and build["returncode"] == 0 and build["selected_module_count"] == 4
    replay = report["phases"]["kernel_replay"]
    assert replay["status"] == "passed" and not replay["errors"] and replay["incomplete_count"] == 0
    assert replay["module_count"] == 4 and replay["requested_replay_count"] == 4
    assert replay["accepted_unchanged_count"] == 0 and replay["accepted_module_keys"] == target_keys
    phase = report["phases"]["axioms"]
    assert phase["status"] == "passed" and not phase["errors"] and phase["endpoint_entries_checked"] == 11
    audit = report["endpoint_audits"][c["project"]]
    assert audit["requested"] == c["endpoints"] and set(audit["observed_axioms"]) == set(c["endpoints"])
    assert all(set(a) <= ALLOWED for a in audit["observed_axioms"].values())
    observed = axiom_audit(c)
    assert observed == audit["observed_axioms"]
    imports_unchanged()
    for m in c["modules"]:
        assert key(m) == target_keys[m] and sha(source_path(m).read_bytes()) == c["sources"][m]["source_sha256"]
    checker_clean("after-verification")
    identity = json.loads((OUT / "official-checker-identity.json").read_text())
    executable = LEAN / ".lake/lean4checker/.lake/build/bin/lean4checker"
    assert sha(executable.read_bytes()) == identity["executable_sha256"]
    original_ledger = json.loads((OUT / "original-kernel-replay-ok.json").read_text())
    actual_ledger = json.loads(ledger_path.read_text())
    assert actual_ledger == {**original_ledger, **target_keys}
    save("acceptance.json", {"status": "passed", "source_commit": head,
         "original_source_commit": c["original_source_commit"],
         "original_source_commits": {m: c["sources"][m].get("original_source_commit", c["original_source_commit"]) for m in c["modules"]},
         "prebuilt_progress": "prebuilt-progress.json",
         "source_modules_sha256": {m: c["sources"][m]["source_sha256"] for m in c["modules"]},
         "target_keys": target_keys, "endpoints": c["endpoints"], "axioms": observed,
         "reused_import_keys": {module: key(module) for module in DEPS},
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
    if (OUT / "prebuilt-progress.json").exists():
        for module in PREBUILT_MODULES:
            observations[module] = {"status": "compiled-pending-replay", "key": key(module),
                "source_sha256": sha(source_path(module).read_bytes()) if source_path(module).exists() else None}
        try:
            prebuilt_unchanged()
        except BaseException as error:
            failures.append("Compiled prebuilt module poststate mismatch: " + repr(error))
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
    modules = list(DEPS) + [m for m in c.get("modules", []) if re.fullmatch(r"[A-Za-z_][A-Za-z_0-9.]*", m)]
    paths = []
    for module in modules:
        p = mbase(module)
        ir = LEAN / ".lake/build/ir" / module.replace(".", "/")
        paths += [source_path(module)] + list(p.parent.glob(p.name + ".*")) + list(ir.parent.glob(ir.name + ".*"))
    paths += [HERE / "gate.py", HERE / "persist.py", HERE / "gate-config.json", HERE / "ImportedAudit.lean.txt",
              ROOT / ".github/workflows/research-r92-outer11-support.yml",
              ROOT / "tools/verify.py", ROOT / "tools/lean_source.py", LEAN / "lean-toolchain",
              ROOT / "research/checkpoints/serotine92-incoming-predecessor-prefix/fetch_snapshot_refs.py"]
    if c.get("project"):
        paths.append(ROOT / ("lean/registry.d/" + c["project"] + ".json"))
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

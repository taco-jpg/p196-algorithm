#!/usr/bin/env python3
"""Offline three-module forward17 fifth support; accepted dependencies are reused unchanged."""
import argparse, hashlib, json, os, pathlib, re, resource, shutil, signal, subprocess, tarfile, time, traceback
import accepted_extra
import accepted_incoming
import retained_targets

ROOT = pathlib.Path(__file__).resolve().parents[3]
LEAN = ROOT / "lean"
HERE = pathlib.Path(__file__).resolve().parent
OUT = pathlib.Path(os.environ["RUNNER_TEMP"]) / "r92-neighbor-fifth-support-evidence"
OUT.mkdir(parents=True, exist_ok=True)
WORK = OUT / "native-source"
CAPSULE_COMMIT = "3850813c9f393e121e4e33215ca5d97a58c1a74d"
CAPSULE_REL = "research/checkpoints/serotine92-outer11-support/evidence/run-51668700440-1/actual-evidence.tar.gz"
CAPSULE_SHA = "ac081c490eaa10d1140d4a4251a1041df3611e5cfeee3202843bde6d5e3a25af"
LEDGER_SHA = "c520ac047e286713fcc9860d5511c5f857c872b28598712c2f8e99ea21aa72aa"
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
BARE_COMMIT = "d73dd02ccedee7929d450b3683e6ece5d17a0a2b"
BARE_ROOT = "reports/research/Serotine91OuterOneSupport/51667802971_1"
BARE_MANIFEST_SHA = "c97cd667bcf9bd739fe6f591879e19982a71a0ebedaf611aa48c8452bb4c2686"
DEPS = {
    "P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix": {
        "source_sha256": "f9e2424ee00c27179d752c52c7d8f779f3f9c9f6d95cbd2a34060d2eb49693f6",
        "key": "ca4741a42e6b873391298588f88a3cf6fcbb4bc64081b2326509496b0daa4da3"
    },
    "P196.Foundations.LychrelDigitSums": {
        "source_sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
        "key": "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7"
    },
    "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction": {
        "source_sha256": "16c980f7c35972080a9e03e614b763f89082cf1f0da95492be0f5573ef62b1da",
        "key": "f6bfa0ed8501ca1a0ae8cf7c14e50037993b3546423deef0e2d52b317625b0a9"
    },
    "P196.Actual196NongrowthAdjacency.OuterElevenSupport": {
        "source_sha256": "5b3fce97f0485b9d0671730e112a797849a8d173bfbb0bb7f336141b44171b9f",
        "key": "438c4ad9dd302e09a05ea9dab08ab6c6a4dd080f44643535e9dd3cd669e87449"
    },
    "P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport": {
        "source_sha256": "9a9a5b9b0848738596b0e28474b33c4afbf52224afae65bbf02424f4489663fa",
        "key": "79992cd085003e2ad5ec0c75c8e54f9babd29be211355d7be402f333432c1a1e"
    },
    "P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn": {
        "source_sha256": "6f9179eaed78777d76e4ecbdeaceef307dd035160926a08f9765b21d476f7139",
        "key": "19a3d7f62c32e45e0faa9caf89260bd86288e87cdd18b6cd168fc4f832aa0da6"
    }
}
BARE_DEPS = {
    "P196.Direct196Nongrowth.OuterOneSupportScalar": {
        "source_sha256": "7f4a9f43714ce0559a52fadf97b80ae7f2726d43b4b5949abc3be4c64b70eb13",
        "object_sha256": "d9296675753264a0611131356af9ecfe186be6b5a3c5203d09ad44d19575e29b",
        "source_path": "new-targets/P196/Direct196Nongrowth/OuterOneSupportScalar.lean",
        "object_path": "new-targets/P196/Direct196Nongrowth/OuterOneSupportScalar.olean",
        "endpoints": [
            "P196.Direct196Nongrowth.OuterOneSupport.scalar_sound",
            "P196.Direct196Nongrowth.OuterOneSupport.scalar_complete",
            "P196.Direct196Nongrowth.OuterOneSupport.supportedPairs_count"
        ]
    },
    "P196.Direct196Nongrowth.OuterOneSupportWitness": {
        "source_sha256": "9718b4f0fe8902ab627ce45c5b7c05d982ff0ecca1eac20be0de409a327d0310",
        "object_sha256": "94210810d50d9c631c000cb4146e67d3a622f6b658011f1d01307300c6670db4",
        "source_path": "new-targets/P196/Direct196Nongrowth/OuterOneSupportWitness.lean",
        "object_path": "new-targets/P196/Direct196Nongrowth/OuterOneSupportWitness.olean",
        "endpoints": [
            "P196.Direct196Nongrowth.OuterOneSupport.witness_y_properties",
            "P196.Direct196Nongrowth.OuterOneSupport.witness_admissible",
            "P196.Direct196Nongrowth.OuterOneSupport.witness_carries",
            "P196.Direct196Nongrowth.OuterOneSupport.witness_successor",
            "P196.Direct196Nongrowth.OuterOneSupport.scalar_numeric_witness"
        ]
    },
    "P196.Direct196Nongrowth.OuterOneSupport": {
        "source_sha256": "f335cfa1484f25fec2423bea2e6e7814a1928a885ad43a283dddbc9596ed2d78",
        "object_sha256": "8531ce0a65c054957643da735060fec6f2650e47c6e76e5f51b300591d806afa",
        "source_path": "new-targets/P196/Direct196Nongrowth/OuterOneSupport.lean",
        "object_path": "new-targets/P196/Direct196Nongrowth/OuterOneSupport.olean",
        "endpoints": [
            "P196.Direct196Nongrowth.OuterOneSupport.overflow_scalar_coordinates",
            "P196.Direct196Nongrowth.OuterOneSupport.output_support",
            "P196.Direct196Nongrowth.OuterOneSupport.canonical_output_support",
            "P196.Direct196Nongrowth.OuterOneSupport.numeric_after_one_support",
            "P196.Direct196Nongrowth.OuterOneSupport.actual196_prefix_support",
            "P196.Direct196Nongrowth.OuterOneSupport.support_iff_seven_digit_witness",
            "P196.Direct196Nongrowth.OuterOneSupport.support_iff_one_step"
        ]
    }
}

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXTRA_IMPORTS = json.loads((HERE / "extra-imports.json").read_text())
EXTRA_LAKE = EXTRA_IMPORTS["lake"]
EXTRA_BARE = EXTRA_IMPORTS["bare"]
INCOMING_IMPORTS = json.loads((HERE / "incoming-imports.json").read_text())
INCOMING_BARE = {m: p for m, p in INCOMING_IMPORTS["bare"].items() if p["carrier"] == "incoming"}
RETAINED_FUTURE = json.loads((HERE / "retained-future.json").read_text())
RETAINED_TARGETS = json.loads((HERE / "retained-targets.json").read_text())

def sha(data):
    return hashlib.sha256(data).hexdigest()

def save(name, data):
    path = OUT / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")

def config():
    c = json.loads((HERE / "gate-config.json").read_text())
    assert c["schema"] == 1 and c["ready"] is True
    assert sha((HERE / "extra-imports.json").read_bytes()) == c["extra_imports_sha256"]
    assert sha((HERE / "accepted_extra.py").read_bytes()) == c["extra_loader_sha256"]
    accepted_extra.validate(EXTRA_IMPORTS)
    assert sha((HERE / "incoming-imports.json").read_bytes()) == c["incoming_imports_sha256"]
    assert sha((HERE / "accepted_incoming.py").read_bytes()) == c["incoming_loader_sha256"]
    accepted_incoming.validate(INCOMING_IMPORTS)
    assert sha((HERE / "retained-future.json").read_bytes()) == c["retained_future_pins_sha256"]
    assert sha((HERE / "retained_future.py").read_bytes()) == c["retained_future_loader_sha256"]
    assert sha((HERE / "retained-targets.json").read_bytes()) == c["retained_targets_pins_sha256"]
    assert sha((HERE / "retained_targets.py").read_bytes()) == c["retained_targets_loader_sha256"]
    assert c["modules"][0] == RETAINED_TARGETS["scalar"]["module"]
    assert c["modules"][1] == RETAINED_FUTURE["module"]
    assert c["fresh_modules"] == [c["modules"][2]]
    assert c["fresh_endpoint_count"] == 1
    assert set(INCOMING_IMPORTS["lake"]) == set(DEPS) | set(EXTRA_LAKE)
    assert set(INCOMING_IMPORTS["bare"]) == set(BARE_DEPS) | set(EXTRA_BARE) | set(INCOMING_BARE)
    assert c["expected_import_modules"] == 24 and c["expected_import_products"] == 108
    assert c["expected_lake_import_modules"] == 14 and c["expected_bare_import_modules"] == 10
    assert [len(c["sources"][m]["endpoints"]) for m in c["modules"]] == [2, 2, 1]
    assert c["verification_route"] == "offline-direct-native" and c["active_source_integration"] is False
    assert c["base_commit"] == os.environ["BASE_COMMIT"]
    assert len(c["modules"]) == 3 and len(set(c["modules"])) == 3
    assert set(c["sources"]) == set(c["modules"])
    assert all(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9.]*", m) for m in c["modules"])
    assert c["endpoint_count"] == 5 and len(c["endpoints"]) == 5
    assert len(set(c["endpoints"])) == 5
    assert c["endpoints"] == [name for m in c["modules"] for name in c["sources"][m]["endpoints"]]
    assert all(name.startswith(c["sources"][m]["declaration_namespace"] + ".")
               for m in c["modules"] for name in c["sources"][m]["endpoints"])
    assert [name for a in c["imported_audits"] for name in a["endpoints"]] == c["endpoints"]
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
    for module, expected in BARE_DEPS.items():
        if intake.get("bare_intake_completed"):
            assert sha(mbase(module).with_suffix(".olean").read_bytes()) == expected["object_sha256"], module
            path = OUT / "accepted-bare-sources" / (module.replace(".", "/") + ".lean")
            assert sha(path.read_bytes()) == expected["source_sha256"], module
            assert not source_path(module).exists(), "Accepted bare source must remain excluded"
    accepted_extra.check(ROOT, LEAN, OUT, EXTRA_IMPORTS, key)
    accepted_incoming.check(ROOT, LEAN, OUT, INCOMING_IMPORTS, sha)
    retained_targets.check(LEAN, HERE, OUT, RETAINED_TARGETS, RETAINED_FUTURE, sha)
    assert sha((LEAN / ".lake/kernel-replay-ok.json").read_bytes()) == LEDGER_SHA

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
        assert set(pin["direct_imports"]) <= (set(DEPS) | set(BARE_DEPS) | set(EXTRA_LAKE) |
            set(EXTRA_BARE) | set(INCOMING_BARE) | set(c["modules"][:c["modules"].index(module)]) | {"Std"})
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
    payload = (ROOT / CAPSULE_REL).read_bytes()
    assert len(payload) == 6608039 and sha(payload) == CAPSULE_SHA
    restored = {}
    with tarfile.open(ROOT / CAPSULE_REL, "r:gz") as archive:
        members = archive.getmembers()
        assert all(m.isfile() for m in members)
        assert len({m.name for m in members}) == len(members)
        named = {m.name: m for m in members}
        manifest_raw = archive.extractfile(named["SHA256SUMS.json"]).read()
        records = json.loads(manifest_raw)
        assert len(records) == 217 and set(named) == set(records) | {"SHA256SUMS.json"}
        original = {}
        for name, record in records.items():
            path = pathlib.PurePosixPath(name)
            assert not path.is_absolute() and ".." not in path.parts
            data = archive.extractfile(named[name]).read()
            assert len(data) == record["bytes"] and sha(data) == record["sha256"], name
            original[name] = data
        allowed = set()
        for module in DEPS:
            stem = module.replace(".", "/")
            assert source_path(module).read_bytes() == original["actual-files/" + str(source_path(module).relative_to(ROOT))]
            allowed.update("lean/.lake/build/lib/lean/" + stem + ext
                           for ext in [".ilean", ".ilean.hash", ".olean", ".olean.hash", ".trace"])
            allowed.update("lean/.lake/build/ir/" + stem + ext for ext in [".c", ".c.hash"])
        assert len(allowed) == 42
        for name in sorted(allowed):
            data = original["actual-files/" + name]
            path = ROOT / name
            assert not path.exists(), name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
            restored[name] = {"bytes": len(data), "sha256": sha(data)}
        ledger = original["actual-kernel-replay-ok.json"]
        assert len(ledger) == 636 and sha(ledger) == LEDGER_SHA
        assert all(m not in json.loads(ledger) and key(m) is None for m in c["modules"])
        ledger_path = LEAN / ".lake/kernel-replay-ok.json"
        assert not ledger_path.exists()
        ledger_path.write_bytes(ledger)
        (OUT / "original-kernel-replay-ok.json").write_bytes(ledger)
        prior = json.loads(original["acceptance.json"])
        assert prior["status"] == "passed" and len(prior["endpoints"]) == 11
        for module in DEPS:
            if module in prior["target_keys"]:
                assert prior["target_keys"][module] == DEPS[module]["key"]
                assert prior["source_modules_sha256"][module] == DEPS[module]["source_sha256"]
        for name in ["acceptance.json", "verification.json", "dependency-acceptance.json",
                     "incoming-acceptance.json", "import-intake.json", "official-checker-identity.json"]:
            (OUT / ("accepted-outer11-" + name)).write_bytes(original[name])
        (OUT / "accepted-outer11-SHA256SUMS.json").write_bytes(manifest_raw)
    save("import-intake.json", {"status": "passed", "capsule_commit": CAPSULE_COMMIT,
         "capsule_sha256": CAPSULE_SHA, "validated_members": 217,
         "restored_files": restored, "bare_intake_completed": False,
         "ledger_manually_changed": False, "old_modules_built": [], "old_modules_replayed": []})
    imports_unchanged()
    run("accepted91-fetch", ["git", "fetch", "--no-tags", "--depth=1", "origin", BARE_COMMIT], timeout=180)
    archive_path = OUT / "accepted91-original-evidence.tar"
    run("accepted91-archive", ["git", "archive", "--format=tar",
        "--output=" + str(archive_path), BARE_COMMIT, BARE_ROOT], timeout=180)
    with tarfile.open(archive_path, "r:") as archive:
        members = archive.getmembers()
        assert all(m.isfile() or m.isdir() for m in members)
        files = [m for m in members if m.isfile()]
        assert len({m.name for m in files}) == len(files)
        named = {m.name: m for m in files}
        prefix = BARE_ROOT + "/"
        manifest_raw = archive.extractfile(named[prefix + "publication-manifest.json"]).read()
        assert len(manifest_raw) == 30935 and sha(manifest_raw) == BARE_MANIFEST_SHA
        records = json.loads(manifest_raw)["files"]
        assert len(records) == 99
        assert set(named) == {prefix + p for p in records} | {prefix + "publication-manifest.json"}
        original = {}
        for name, record in records.items():
            path = pathlib.PurePosixPath(name)
            assert not path.is_absolute() and ".." not in path.parts
            data = archive.extractfile(named[prefix + name]).read()
            assert len(data) == record["bytes"] and sha(data) == record["sha256"], name
            original[name] = data
        result = json.loads(original["result.json"])
        assert result["status"] == "THREE_MODULES_FIFTEEN_ENDPOINTS_PASS"
        assert result["dependency_compilations"] == 0 and result["dependency_replays"] == 0
        accepted = {row["module"]: row for row in result["accepted_modules"]}
        assert set(accepted) == set(BARE_DEPS)
        assert sum(len(row["endpoints"]) for row in accepted.values()) == 15
        for module, pin in BARE_DEPS.items():
            row = accepted[module]
            assert row["status"] == "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"
            assert row["source_sha256"] == pin["source_sha256"] and row["object_sha256"] == pin["object_sha256"]
            assert row["endpoints"] == pin["endpoints"]
            assert {r["stage"] for r in row["records"]} == {"compile", "replay", "audit"}
            assert all(r["exit_code"] == 0 and r["status"] == "PASS" and
                       r["source_sha256"] == pin["source_sha256"] and
                       r["object_sha256"] == pin["object_sha256"] for r in row["records"])
            source, obj = original[pin["source_path"]], original[pin["object_path"]]
            assert sha(source) == pin["source_sha256"] and sha(obj) == pin["object_sha256"]
            assert not source_path(module).exists()
            destination = mbase(module).with_suffix(".olean")
            assert not destination.exists()
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(obj)
            restored[str(destination.relative_to(ROOT))] = {"bytes": len(obj), "sha256": sha(obj)}
            source_copy = OUT / "accepted-bare-sources" / (module.replace(".", "/") + ".lean")
            source_copy.parent.mkdir(parents=True, exist_ok=True)
            source_copy.write_bytes(source)
        (OUT / "accepted91-result.json").write_bytes(original["result.json"])
        (OUT / "accepted91-publication-manifest.json").write_bytes(manifest_raw)
    save("import-intake.json", {"status": "passed", "capsule_commit": CAPSULE_COMMIT,
         "capsule_sha256": CAPSULE_SHA, "validated_members": 217,
         "accepted91_commit": BARE_COMMIT, "accepted91_manifest_sha256": BARE_MANIFEST_SHA,
         "accepted91_validated_members": 99, "restored_files": restored,
         "bare_intake_completed": True, "ledger_manually_changed": False,
         "old_modules_built": [], "old_modules_replayed": [], "new_mathematical_credit": 0})
    imports_unchanged()
    accepted_extra.restore(ROOT, LEAN, OUT, EXTRA_IMPORTS, key, capture)
    accepted_incoming.restore(ROOT, LEAN, HERE, OUT, INCOMING_IMPORTS, run, capture, sha, save)
    retained_targets.restore(ROOT, LEAN, HERE, OUT, RETAINED_TARGETS, RETAINED_FUTURE, config(), run, capture, sha, save)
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
    assert json.loads((OUT / "retained-targets-intake.json").read_text())["status"] == "passed"
    assert json.loads((OUT / "import-intake.json").read_text())["extra_intake_completed"] is True
    assert json.loads((OUT / "import-intake.json").read_text())["incoming_intake_completed"] is True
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
    assert json.loads((OUT / "import-intake.json").read_text())["extra_intake_completed"] is True
    assert json.loads((OUT / "import-intake.json").read_text())["incoming_intake_completed"] is True
    retained = json.loads((OUT / "retained-targets-intake.json").read_text())
    assert retained["status"] == "passed" and set(retained["rows"]) == set(c["modules"][:2])
    assert all(key(m) is None for m in c["fresh_modules"])
    retained_targets.check(LEAN, HERE, OUT, RETAINED_TARGETS, RETAINED_FUTURE, sha)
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
        if module in retained["rows"]:
            results[module] = retained["rows"][module]
            save("native-module-results.json", results)
            continue
        pin = c["sources"][module]
        source = WORK / (module.replace(".", "/") + ".lean")
        obj = mbase(module).with_suffix(".olean")
        row = {"module": module, "status": "incomplete", "source_sha256": pin["source_sha256"],
               "endpoints": pin["endpoints"], "native_route": "offline-direct-native", "fresh": True}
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
        "strict_build_count": sum(r.get("fresh") is True and r.get("strict_build") == "passed" for r in results.values()),
        "fresh_official_replay_count": sum(r.get("fresh") is True and r.get("same_object_official_replay") == "passed" for r in results.values()),
        "imported_type_axiom_audit_count": sum(len(r.get("axioms", {})) for r in results.values() if r.get("fresh") is True),
        "retained_strict_build_count": 2, "retained_official_replay_count": 2,
        "retained_imported_type_axiom_audit_count": 4,
        "completed_strict_build_count": sum(r.get("strict_build") == "passed" for r in results.values()),
        "completed_official_replay_count": sum(r.get("same_object_official_replay") == "passed" for r in results.values()),
        "completed_imported_type_axiom_audit_count": sum(len(r.get("axioms", {})) for r in results.values()),
        "retained_future_evidence_commit": RETAINED_FUTURE["commit"],
        "retained_scalar_evidence_commit": RETAINED_TARGETS["commit"],
        "ledger_manually_changed": False, "original_ledger_sha256": LEDGER_SHA,
        "dependency_compilations": 0, "dependency_replays": 0, "p196": "UNRESOLVED"}
    save("offline-verification.json", native)
    if failures:
        raise RuntimeError("Offline native failures preserved: " + ", ".join(failures))
    assert native["strict_build_count"] == 1 and native["fresh_official_replay_count"] == 1
    assert native["imported_type_axiom_audit_count"] == 1
    assert native["completed_strict_build_count"] == native["completed_official_replay_count"] == 3
    assert native["completed_imported_type_axiom_audit_count"] == 5
    observed = {name: axioms for row in results.values() for name, axioms in row["axioms"].items()}
    assert set(observed) == set(c["endpoints"])
    save("acceptance.json", {**native, "endpoints": c["endpoints"], "axioms": observed,
        "source_modules_sha256": {m: c["sources"][m]["source_sha256"] for m in c["modules"]},
        "original_source_commits": {m: c["sources"][m]["original_source_commit"] for m in c["modules"]},
        "reused_import_keys": {m: key(m) for m in {**DEPS, **EXTRA_LAKE}},
        "reused_bare_objects": {m: p["object_sha256"] for m, p in {**BARE_DEPS, **EXTRA_BARE, **INCOMING_BARE}.items()},
        "accepted_incoming_neighbor_commit": c["accepted_incoming_neighbor_commit"],
        "accepted_import_module_count": 24, "genuine_import_product_count": 108,
        "mathematical_author": c["mathematical_author"], "source_api_reviewer": c["source_api_reviewer"],
        "native_executor": c["native_executor"]})

def poststate(stage):
    observations = {}
    failures = []
    for module, expected in DEPS.items():
        observed = {"key": key(module),
                    "source_sha256": sha(source_path(module).read_bytes()) if source_path(module).exists() else None}
        observations[module] = observed
        if observed != expected:
            failures.append(module)
    for module, expected in BARE_DEPS.items():
        obj = mbase(module).with_suffix(".olean")
        source = OUT / "accepted-bare-sources" / (module.replace(".", "/") + ".lean")
        observed = {"object_sha256": sha(obj.read_bytes()) if obj.exists() else None,
                    "source_sha256": sha(source.read_bytes()) if source.exists() else None}
        observations[module] = observed
        if observed["object_sha256"] != expected["object_sha256"] or observed["source_sha256"] != expected["source_sha256"]:
            failures.append(module)
    incoming_observations = accepted_incoming.observations(LEAN, OUT, INCOMING_IMPORTS, sha)
    observations.update(incoming_observations)
    for module, pin in INCOMING_BARE.items():
        expected = {"source_sha256": pin["source_sha256"], "object_sha256": pin["object_sha256"]}
        if incoming_observations[module] != expected:
            failures.append(module)
    extra_observations = accepted_extra.observations(LEAN, OUT, EXTRA_IMPORTS, key)
    observations.update(extra_observations)
    for module, pin in {**EXTRA_LAKE, **EXTRA_BARE}.items():
        expected = {"source_sha256": pin["source_sha256"]}
        field = "key" if module in EXTRA_LAKE else "object_sha256"
        expected[field] = pin[field]
        if extra_observations[module] != expected:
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
    modules = list(DEPS) + list(BARE_DEPS) + list(EXTRA_LAKE) + list(EXTRA_BARE) + list(INCOMING_BARE) + [
        m for m in c.get("modules", []) if re.fullmatch(r"[A-Za-z_][A-Za-z_0-9.]*", m)]
    paths = []
    for module in modules:
        p = mbase(module)
        ir = LEAN / ".lake/build/ir" / module.replace(".", "/")
        paths += [source_path(module)] + list(p.parent.glob(p.name + ".*")) + list(ir.parent.glob(ir.name + ".*"))
    paths += [HERE / "gate.py", HERE / "persist.py", HERE / "gate-config.json",
              HERE / "accepted_extra.py", HERE / "extra-imports.json",
              HERE / "accepted_incoming.py", HERE / "incoming-imports.json",
              HERE / "retained_future.py", HERE / "retained-future.json",
              HERE / "retained_targets.py", HERE / "retained-targets.json",
              ROOT / ".github/workflows/research-r92-neighbor-fifth-support.yml",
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

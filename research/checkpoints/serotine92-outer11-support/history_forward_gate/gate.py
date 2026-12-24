#!/usr/bin/env python3
"""Finite two-module/seven-endpoint gate; original accepted imports are byte-frozen."""
import argparse, hashlib, json, os, pathlib, re, resource, shutil, signal, subprocess, tarfile, time, traceback

ROOT = pathlib.Path(__file__).resolve().parents[4]
LEAN = ROOT / "lean"
HERE = pathlib.Path(__file__).resolve().parent
OUT = pathlib.Path(os.environ["RUNNER_TEMP"]) / "r92-history-forward-evidence"
OUT.mkdir(parents=True, exist_ok=True)
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
CAPSULE_COMMIT = "3850813c9f393e121e4e33215ca5d97a58c1a74d"
CAPSULE_REL = "research/checkpoints/serotine92-outer11-support/evidence/run-51668700440-1/actual-evidence.tar.gz"
CAPSULE_SHA = "ac081c490eaa10d1140d4a4251a1041df3611e5cfeee3202843bde6d5e3a25af"
LEDGER_SHA = "c520ac047e286713fcc9860d5511c5f857c872b28598712c2f8e99ea21aa72aa"
DEPS = {
    "P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix": {
        "source_sha256": "f9e2424ee00c27179d752c52c7d8f779f3f9c9f6d95cbd2a34060d2eb49693f6",
        "key": "ca4741a42e6b873391298588f88a3cf6fcbb4bc64081b2326509496b0daa4da3"
    },
    "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction": {
        "source_sha256": "16c980f7c35972080a9e03e614b763f89082cf1f0da95492be0f5573ef62b1da",
        "key": "f6bfa0ed8501ca1a0ae8cf7c14e50037993b3546423deef0e2d52b317625b0a9"
    },
    "P196.Foundations.LychrelDigitSums": {
        "source_sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
        "key": "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7"
    },
    "P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport": {
        "source_sha256": "9a9a5b9b0848738596b0e28474b33c4afbf52224afae65bbf02424f4489663fa",
        "key": "79992cd085003e2ad5ec0c75c8e54f9babd29be211355d7be402f333432c1a1e"
    },
    "P196.Actual196NongrowthAdjacency.OuterElevenSupport": {
        "source_sha256": "5b3fce97f0485b9d0671730e112a797849a8d173bfbb0bb7f336141b44171b9f",
        "key": "438c4ad9dd302e09a05ea9dab08ab6c6a4dd080f44643535e9dd3cd669e87449"
    },
    "P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn": {
        "source_sha256": "6f9179eaed78777d76e4ecbdeaceef307dd035160926a08f9765b21d476f7139",
        "key": "19a3d7f62c32e45e0faa9caf89260bd86288e87cdd18b6cd168fc4f832aa0da6"
    },
    "P196.Actual196NongrowthAdjacency.Incoming1000Prefix": {
        "source_sha256": "70a022667626c72f6fac96074174d965d0fcfa82275a873232afd97b2583406d",
        "key": "13367badc05d096d24a685f7f1f56974842ae319e1f30aafab307d26ea61d3e2"
    },
    "P196.Actual196NongrowthAdjacency.Profiles": {
        "source_sha256": "b9ccb20304a10c8b054e7af72767994026e6ee9e232afc645b790864d16cbb52",
        "key": "c82c88fba904c1875d62b6ac0970d52fd01de63d6a3ff06a96e7e6dce1138ddc"
    },
    "P196.Drafts.Agent3TwoHistory.WordBridge": {
        "source_sha256": "1401131cf20bc9edf05af6f28f32fa3dcc83e17bf7660b3a403a8be184ac8659",
        "key": "b9069b3148d8709f59bc243dd26152a5a74e1675749398920f5a7a23da803ab4"
    },
    "P196.Drafts.Agent3PrefixContraction.PathCounts": {
        "source_sha256": "097bca055334f0e4e9f787dd6d4830347a5c53250e06a1ed06a2d1ebaa981919",
        "key": "da45ffe238c1b6e509aa814aa775f9e649f0bd69fa6083b2569a739a4a4a7c76"
    },
    "P196.Drafts.Agent3TwoHistory.InverseFibers": {
        "source_sha256": "64f4fa5df54d9365b1b3706eceeab3d3f358eb1040a95e3057ac4d9f82806b70",
        "key": "7a2b901dfbd375497e83e874fb6eb1d9513467a71e26d349e04ae8145be34f5d"
    },
    "P196.Actual196NongrowthAdjacency.Basic": {
        "source_sha256": "8bfd3e28e997b176a6c9a9d0a07db6591beab28f74b6d304f1f1781c94182e2f",
        "key": "e7fda91681cd3299b70292eb239b41568b2a5f4a2a48e8184a55a45b096830cd"
    }
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def save(name, data):
    path = OUT / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")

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

def install():
    run("install-toolchain-manager", ["bash", "-e", "-o", "pipefail", "-c",
        'curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none\n'
        'echo "$HOME/.elan/bin" >> "$GITHUB_PATH"'], timeout=300)

def sources_unchanged():
    for module, expected in DEPS.items():
        assert sha(source_path(module).read_bytes()) == expected["source_sha256"], module


def config():
    c = json.loads((HERE / "gate-config.json").read_text())
    assert c["schema"] == 1 and c["ready"] is True
    assert c["base_commit"] == os.environ["BASE_COMMIT"]
    assert c["branch"] == "research/serotine92-history-forward-verify-20261224"
    assert os.environ["GITHUB_REF_NAME"] == c["branch"]
    assert len(c["modules"]) == 2 and len(set(c["modules"])) == 2
    assert set(c["sources"]) == set(c["modules"])
    assert set(c["accepted_dependency_modules"]) == set(DEPS) and len(DEPS) == 12
    assert all(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9.]*", m) for m in c["modules"])
    assert re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", c["project"])
    assert c["endpoint_count"] == 7 and len(set(c["endpoints"])) == 7
    assert c["endpoints"] == [name for m in c["modules"] for name in c["sources"][m]["endpoints"]]
    assert all(name.startswith(m + ".") for m in c["modules"] for name in c["sources"][m]["endpoints"])
    p = c["accepted_eleven_carrier"]
    assert (p["commit"], p["path"], p["sha256"], p["ledger_sha256"]) == (
        CAPSULE_COMMIT, CAPSULE_REL, CAPSULE_SHA, LEDGER_SHA)
    assert c["accepted_ancestry_base"] == CAPSULE_COMMIT
    assert sha((HERE / "dependencies.json").read_bytes()) == c["seven_dependency_manifest_sha256"]
    assert sha((HERE / "intake.py").read_bytes()) == c["intake_script_sha256"]
    return c

def fetch_base():
    c = config()
    for commit in c["fetch_commits"]:
        assert re.fullmatch(r"[0-9a-f]{40}", commit)
        run("immutable-fetch-" + commit[:12],
            ["git", "fetch", "--no-tags", "--depth=1", "origin", commit], timeout=180)

def imports_unchanged():
    sources_unchanged()
    intake = json.loads((OUT / "import-intake.json").read_text())
    assert intake["status"] == "passed" and set(intake["keys"]) == set(DEPS)
    assert len(intake["restored_files"]) == 84
    for module, expected in DEPS.items():
        assert key(module) == expected["key"] == intake["keys"][module], module
    for name, expected in intake["restored_files"].items():
        data = (ROOT / name).read_bytes()
        assert len(data) == expected["bytes"] and sha(data) == expected["sha256"], name

def parse_axioms(raw, expected):
    rows = [(name, re.findall(r"[A-Za-z_][A-Za-z_0-9.]*", axioms))
            for name, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", raw)]
    rows += [(name, []) for name in re.findall(r"'([^']+)' does not depend on any axioms", raw)]
    assert len(rows) == len(expected) and len(dict(rows)) == len(rows)
    observed = dict(rows)
    assert set(observed) == set(expected)
    assert all(set(a) <= ALLOWED for a in observed.values())
    return observed

def preflight():
    c = config()
    sources_unchanged()
    original = c["dependency_only_baseline"]
    assert original["commit"] == c["base_commit"] and original["parent"] == CAPSULE_COMMIT
    baseline_commit = capture("dependency-baseline-parent",
        ["git", "cat-file", "-p", c["base_commit"]]).decode()
    assert re.findall(r"(?m)^parent ([0-9a-f]{40})$", baseline_commit) == [CAPSULE_COMMIT]
    baseline_delta = capture("dependency-baseline-scope",
        ["git", "diff", "--name-only", CAPSULE_COMMIT, c["base_commit"], "--"]).decode().splitlines()
    expected_baseline = {"lean/" + m.replace(".", "/") + ".lean"
                        for m in original["source_modules"]} | {original["registry_path"]}
    assert set(baseline_delta) == expected_baseline and len(expected_baseline) == 4
    seven = json.loads((HERE / "dependencies.json").read_text())
    for m in original["source_modules"]:
        p = seven["modules"][m]
        blob = capture("dependency-baseline-blob-" + m.rsplit(".", 1)[-1],
            ["git", "rev-parse", c["base_commit"] + ":" + p["source_path"]]).decode().strip()
        assert blob == p["source_git_blob_sha1"] and sha(source_path(m).read_bytes()) == p["source_sha256"]
    dependency_registry = ROOT / original["registry_path"]
    assert sha(dependency_registry.read_bytes()) == original["registry_sha256"]
    dependency_project = json.loads(dependency_registry.read_text())["AcceptedIncoming1000Dependencies"]
    assert dependency_project["modules"] == original["source_modules"]
    assert dependency_project["endpoints"] == [] and dependency_project["endpoint_modules"] == {}
    for module in c["modules"]:
        pin = c["sources"][module]
        source = source_path(module).read_bytes()
        assert len(source) == pin["source_bytes"] and sha(source) == pin["source_sha256"], module
        assert re.findall(r"(?m)^import\s+([A-Za-z_][A-Za-z_0-9.]*)\s*$", source.decode()) == pin["direct_imports"]
        assert set(pin["direct_imports"]) <= set(DEPS) | set(c["modules"]) | {"Std"}
        locator = pin["original_source_commit"] + ":" + pin["original_source_path"]
        suffix = module.rsplit(".", 1)[-1]
        frozen = capture("original-source-show-" + suffix, ["git", "show", locator])
        blob = capture("original-source-blob-" + suffix, ["git", "rev-parse", locator]).decode().strip()
        assert source == frozen and blob == pin["original_source_blob"], module
        audit_pin = pin["imported_audit"]
        audit = (HERE / audit_pin["local_path"]).resolve()
        assert HERE in audit.parents
        data = audit.read_bytes()
        assert len(data) == audit_pin["bytes"] and sha(data) == audit_pin["sha256"]
        audit_locator = audit_pin["commit"] + ":" + audit_pin["path"]
        audit_original = capture("original-audit-show-" + suffix, ["git", "show", audit_locator])
        audit_blob = capture("original-audit-blob-" + suffix, ["git", "rev-parse", audit_locator]).decode().strip()
        assert data == audit_original and audit_blob == audit_pin["git_blob_sha1"]
        assert len(re.findall(r"(?m)^example\b", data.decode())) == audit_pin["example_count"]
        assert len(re.findall(r"(?m)^#print axioms\b", data.decode())) == len(pin["endpoints"])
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
        original_bytes = capture("protected-" + path.replace("/", "_"),
            ["git", "show", CAPSULE_COMMIT + ":" + path], check=False)
        rc = json.loads((OUT / ("protected-" + path.replace("/", "_") + ".json")).read_text())["returncode"]
        if rc == 0:
            assert (ROOT / path).read_bytes() == original_bytes, path
        else:
            assert not (ROOT / path).exists(), path
    changed = capture("lean-change-scope",
        ["git", "diff", "--name-only", c["base_commit"], "HEAD", "--", "lean/"]).decode().splitlines()
    expected = {str(source_path(m).relative_to(ROOT)) for m in c["modules"]} | {registry_path}
    assert set(changed) == expected and len(expected) == 3, changed
    assert not capture("untracked-source-scope", ["git", "ls-files", "--others", "--exclude-standard", "--", "lean/"]).strip()
    assert (LEAN / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.19.0"
    assert "LEAN4CHECKER" not in os.environ
    for m in c["modules"]:
        assert key(m) is None
    save("preflight.json", {"status": "passed", "config": c,
         "config_sha256": sha((HERE / "gate-config.json").read_bytes()),
         "dependency_baseline_native_commands": 0, "p196": "UNRESOLVED"})


def restore():
    c = config()
    pin = c["accepted_eleven_carrier"]
    payload = (ROOT / CAPSULE_REL).read_bytes()
    assert len(payload) == pin["bytes"] and sha(payload) == CAPSULE_SHA
    archive_blob = capture("accepted11-capsule-blob",
        ["git", "rev-parse", CAPSULE_COMMIT + ":" + CAPSULE_REL]).decode().strip()
    assert archive_blob == pin["git_blob_sha1"]
    original = {}
    with tarfile.open(ROOT / CAPSULE_REL, "r:gz") as archive:
        members = archive.getmembers()
        assert all(m.isfile() for m in members)
        assert len({m.name for m in members}) == len(members)
        named = {m.name: m for m in members}
        manifest_raw = archive.extractfile(named["SHA256SUMS.json"]).read()
        assert sha(manifest_raw) == pin["manifest_sha256"]
        records = json.loads(manifest_raw)
        assert len(records) == pin["payload_record_count"] == 217
        assert set(named) == set(records) | {"SHA256SUMS.json"}
        for name, record in records.items():
            path = pathlib.PurePosixPath(name)
            assert not path.is_absolute() and ".." not in path.parts
            data = archive.extractfile(named[name]).read()
            assert len(data) == record["bytes"] and sha(data) == record["sha256"], name
            original[name] = data
    acceptance_raw = original["acceptance.json"]
    report_raw = original["verification.json"]
    assert sha(acceptance_raw) == pin["acceptance_sha256"]
    assert sha(report_raw) == pin["verification_sha256"]
    acceptance = json.loads(acceptance_raw)
    report = json.loads(report_raw)
    assert acceptance["status"] == "passed" and report["status"] == "passed" and not report["errors"]
    assert acceptance["source_commit"] == report["source_commit"] == pin["source_commit"]
    assert acceptance["source_modules_sha256"] == pin["source_modules_sha256"]
    assert acceptance["target_keys"] == pin["target_keys"]
    assert acceptance["reused_import_keys"] == pin["reused_import_keys"]
    assert acceptance["endpoints"] == pin["endpoints"] and len(pin["endpoints"]) == 11
    assert set(acceptance["axioms"]) == set(pin["endpoints"])
    assert all(set(a) <= ALLOWED for a in acceptance["axioms"].values())
    assert report["requested_build_modules"] == sorted(pin["target_keys"])
    assert report["requested_audit_projects"] == [pin["project"]]
    replay = report["phases"]["kernel_replay"]
    assert replay["status"] == "passed" and not replay["errors"] and replay["incomplete_count"] == 0
    assert replay["module_count"] == 4 and replay["requested_replay_count"] == 4
    assert replay["accepted_unchanged_count"] == 0 and replay["accepted_module_keys"] == pin["target_keys"]
    assert report["phases"]["rules"]["status"] == "passed"
    assert not report["phases"]["rules"]["errors"]
    assert report["phases"]["build"]["status"] == "passed" and report["phases"]["build"]["returncode"] == 0
    assert report["phases"]["build"]["selected_module_count"] == 4
    phase = report["phases"]["axioms"]
    assert phase["status"] == "passed" and not phase["errors"] and phase["endpoint_entries_checked"] == 11
    audited = report["endpoint_audits"][pin["project"]]
    assert audited["requested"] == pin["endpoints"] and audited["observed_axioms"] == acceptance["axioms"]
    expanded = json.loads(original["target-imported-type-audit.json"])
    assert expanded["returncode"] == 0 and expanded["timeout"] is False
    assert expanded["log_sha256"] == sha(original["target-imported-type-audit.log"])
    assert parse_axioms(original["target-imported-type-audit.log"].decode(), pin["endpoints"]) == acceptance["axioms"]
    assert json.loads(original["poststate-verify.json"])["status"] == "passed"
    for module, source_hash in pin["source_modules_sha256"].items():
        path = "actual-files/lean/" + module.replace(".", "/") + ".lean"
        assert sha(original[path]) == source_hash == report["source_modules_sha256"][module]
    original_dir = OUT / "original-accepted11"
    original_dir.mkdir()
    for name in ["acceptance.json", "verification.json", "dependency-acceptance.json",
                 "incoming-acceptance.json", "import-intake.json", "original-kernel-replay-ok.json",
                 "target-imported-type-audit.json", "target-imported-type-audit.log", "poststate-verify.json"]:
        (original_dir / name).write_bytes(original[name])
    (original_dir / "SHA256SUMS.json").write_bytes(manifest_raw)

    # This separate intake reads only immutable Git objects and original bytes.
    staging = OUT / "seven-import-intake"
    run("original-seven-byte-intake",
        ["python3", str(HERE / "intake.py"), "--output", str(staging)], timeout=600)
    seven_receipt = json.loads((staging / "intake.json").read_text())
    assert seven_receipt["status"] == "METADATA_ONLY_ORIGINAL_DEPENDENCY_BYTES_VERIFIED"
    assert seven_receipt["native_proof_commands"] == 0 and seven_receipt["ledger_modified"] is False
    seven = json.loads((HERE / "dependencies.json").read_text())
    assert set(seven_receipt["modules"]) == set(seven["modules"]) and len(seven["modules"]) == 7
    assert seven_receipt["dependency_manifest_sha256"] == c["seven_dependency_manifest_sha256"]
    data_by_path = {}
    source_modules = set()
    capsule_modules = pin["selected_imports"]
    assert len(capsule_modules) == 6 and set(capsule_modules) <= set(DEPS)
    for module in capsule_modules:
        source_modules.add(module)
        stem = module.replace(".", "/")
        src = "lean/" + stem + ".lean"
        assert source_path(module).read_bytes() == original["actual-files/" + src]
        names = ["lean/.lake/build/lib/lean/" + stem + ext
                 for ext in [".ilean", ".ilean.hash", ".olean", ".olean.hash", ".trace"]]
        names += ["lean/.lake/build/ir/" + stem + ext for ext in [".c", ".c.hash"]]
        for name in names:
            data_by_path[name] = original["actual-files/" + name]
    for module in seven["modules"]:
        source_modules.add(module)
        stem = module.replace(".", "/")
        assert source_path(module).read_bytes() == (staging / "products/lean" / (stem + ".lean")).read_bytes()
        names = ["lean/.lake/build/lib/lean/" + stem + ext
                 for ext in [".ilean", ".ilean.hash", ".olean", ".olean.hash", ".trace"]]
        names += ["lean/.lake/build/ir/" + stem + ext for ext in [".c", ".c.hash"]]
        for name in names:
            data = (staging / "products" / name).read_bytes()
            record = seven_receipt["files"][name]
            assert len(data) == record["bytes"] and sha(data) == record["sha256"]
            if name in data_by_path:
                assert data == data_by_path[name], "Shared Foundation byte mismatch: " + name
            data_by_path[name] = data
    assert source_modules == set(DEPS) and len(data_by_path) == 84
    restored = {}
    for name, data in sorted(data_by_path.items()):
        destination = ROOT / name
        assert not destination.exists(), "Import destination must be fresh: " + name
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(data)
        restored[name] = {"bytes": len(data), "sha256": sha(data)}
    for module, expected in DEPS.items():
        assert key(module) == expected["key"], module
    ledger_bytes = original["actual-kernel-replay-ok.json"]
    assert len(ledger_bytes) == pin["ledger_bytes"] == 636 and sha(ledger_bytes) == LEDGER_SHA
    ledger = json.loads(ledger_bytes)
    expected_ledger = {"P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix":
                      DEPS["P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix"]["key"],
                      **pin["target_keys"]}
    assert ledger == expected_ledger
    assert all(m not in ledger and key(m) is None for m in c["modules"])
    ledger_path = LEAN / ".lake/kernel-replay-ok.json"
    assert not ledger_path.exists()
    ledger_path.write_bytes(ledger_bytes)
    (OUT / "original-kernel-replay-ok.json").write_bytes(ledger_bytes)
    save("import-intake.json", {"status": "passed", "accepted11_receipt_commit": CAPSULE_COMMIT,
         "accepted11_capsule_sha256": CAPSULE_SHA, "validated_original_payload_records": 217,
         "seven_dependency_manifest_sha256": c["seven_dependency_manifest_sha256"],
         "keys": {module: key(module) for module in DEPS}, "restored_files": restored,
         "original_ledger_sha256": LEDGER_SHA, "ledger_manually_changed": False,
         "old_modules_built": [], "old_modules_replayed": [], "new_mathematical_credit": 0,
         "dependency_only_baseline": c["dependency_only_baseline"]})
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

def fetch_snapshots():
    run("canonical-snapshot-fetch", ["python3", "research/checkpoints/serotine92-incoming-predecessor-prefix/fetch_snapshot_refs.py"], timeout=900)


def axiom_audit(c):
    observed = {}
    for module in c["modules"]:
        pin = c["sources"][module]
        suffix = module.rsplit(".", 1)[-1]
        destination = OUT / ("target-imported-type-audit-" + suffix + ".lean")
        shutil.copyfile(HERE / pin["imported_audit"]["local_path"], destination)
        raw = run("target-imported-type-audit-" + suffix,
                  ["lake", "env", "lean", str(destination)], cwd=LEAN)
        rows = parse_axioms(raw, pin["endpoints"])
        assert not set(observed) & set(rows)
        observed.update(rows)
        imports_unchanged()
    assert set(observed) == set(c["endpoints"]) and len(observed) == 7
    return observed

def reject_old_builds(raw):
    for module in DEPS:
        assert not re.search(r"(?:Built|Building)\s+" + re.escape(module) + r"(?=\s|$)", raw), module

def verify():
    c = config()
    imports_unchanged()
    ledger_path = LEAN / ".lake/kernel-replay-ok.json"
    assert sha(ledger_path.read_bytes()) == LEDGER_SHA
    assert all(key(m) is None for m in c["modules"])
    target_keys = {}
    for target in c["modules"]:
        raw = run("target-build-" + target.rsplit(".", 1)[-1],
                  ["lake", "build", target], cwd=LEAN)
        reject_old_builds(raw)
        imports_unchanged()
        assert all(key(m) == value for m, value in target_keys.items())
        target_keys[target] = key(target)
        assert target_keys[target] is not None
        assert sha(ledger_path.read_bytes()) == LEDGER_SHA
    raw = run("canonical-verifier", ["python3", "tools/verify.py", "--changed",
                                    c["base_commit"], "--report-json", str(OUT / "verification.json")])
    reject_old_builds(raw)
    imports_unchanged()
    assert all(key(m) == value for m, value in target_keys.items())
    report = json.loads((OUT / "verification.json").read_text())
    head = capture("verified-source-head", ["git", "rev-parse", "HEAD"]).decode().strip()
    assert report["status"] == "passed" and not report["errors"] and report["mode"] == "changed"
    assert report["base"] == c["base_commit"] and report["source_commit"] == head
    for m in c["modules"]:
        assert report["source_modules_sha256"][m] == c["sources"][m]["source_sha256"]
    for m, expected in DEPS.items():
        assert report["source_modules_sha256"][m] == expected["source_sha256"]
    assert report["requested_build_modules"] == sorted(c["modules"])
    assert report["requested_audit_projects"] == [c["project"]]
    assert report["phases"]["rules"]["status"] == "passed" and not report["phases"]["rules"]["errors"]
    build = report["phases"]["build"]
    assert build["status"] == "passed" and build["returncode"] == 0 and build["selected_module_count"] == 2
    replay = report["phases"]["kernel_replay"]
    assert replay["status"] == "passed" and not replay["errors"] and replay["incomplete_count"] == 0
    assert replay["module_count"] == 2 and replay["requested_replay_count"] == 2
    assert replay["accepted_unchanged_count"] == 0 and replay["accepted_module_keys"] == target_keys
    phase = report["phases"]["axioms"]
    assert phase["status"] == "passed" and not phase["errors"] and phase["endpoint_entries_checked"] == 7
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
    assert sha((OUT / "original-kernel-replay-ok.json").read_bytes()) == LEDGER_SHA
    assert actual_ledger == {**original_ledger, **target_keys}
    save("acceptance.json", {"status": "passed", "source_commit": head,
         "comparison_base": c["base_commit"], "accepted_ancestry_base": CAPSULE_COMMIT,
         "original_source_commits": {m: c["sources"][m]["original_source_commit"] for m in c["modules"]},
         "source_modules_sha256": {m: c["sources"][m]["source_sha256"] for m in c["modules"]},
         "target_keys": target_keys, "endpoints": c["endpoints"], "axioms": observed,
         "reused_import_keys": {module: key(module) for module in DEPS},
         "accepted11_receipt_commit": CAPSULE_COMMIT,
         "seven_import_receipt_commits": ["086c8d23e7f50b3c56b9db10c253b7dd2f2ce171",
                                          "dc4f61b8b775373a7bf2e8e536dff2fb8868c5d1"],
         "old_modules_built": [], "old_modules_replayed": [], "ledger_manually_changed": False,
         "dependency_only_baseline": c["dependency_only_baseline"],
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
    paths += [HERE / name for name in ["gate.py", "persist.py", "gate-config.json", "dependencies.json",
                                     "intake.py", "HistoryImportedAudit.lean.txt", "ForwardImportedAudit.lean.txt",
                                     "READY_SCOPE.md"]]
    paths += [ROOT / ".github/workflows/research-r92-history-forward.yml",
              ROOT / "tools/verify.py", ROOT / "tools/lean_source.py", LEAN / "lean-toolchain",
              ROOT / "research/checkpoints/serotine92-incoming-predecessor-prefix/fetch_snapshot_refs.py",
              ROOT / "lean/registry.d/AcceptedIncoming1000Dependencies.json"]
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

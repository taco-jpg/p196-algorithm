#!/usr/bin/env python3
"""Complete only dependency metadata; authenticate and retain the original native acceptance."""
import argparse, json, os, pathlib, shutil, sys, tarfile, traceback
from gate import ROOT, HERE, OUT, run, capture, save, sha

BRANCH = "research/serotine92-outer11-actual196-residual-verify-20261224"
PINS = json.loads((HERE / "metadata-completion-pins.json").read_text())
DEST = HERE / "metadata-completion" / ("run-" + os.environ["GITHUB_RUN_ID"] + "-" + os.environ["GITHUB_RUN_ATTEMPT"])

def checked(data, pin):
    assert len(data) == pin["bytes"] and sha(data) == pin["sha256"]
    return data

def authenticate():
    assert os.environ["GITHUB_REF_NAME"] == BRANCH
    original_dir = HERE / PINS["original_path"]
    archive_path = original_dir / "actual-evidence.tar.gz"
    locator = PINS["original_commit"] + ":" + str(archive_path.relative_to(ROOT))
    observed = capture("publication-original-blob", ["git", "rev-parse", locator]).decode().strip()
    assert observed == PINS["capsule"]["git_blob_sha1"]
    checked(archive_path.read_bytes(), PINS["capsule"])
    with tarfile.open(archive_path, "r:gz") as archive:
        members = archive.getmembers()
        assert all(m.isfile() for m in members)
        assert len({m.name for m in members}) == len(members)
        named = {m.name: m for m in members}
        raw_manifest = archive.extractfile(named["SHA256SUMS.json"]).read()
        assert sha(raw_manifest) == PINS["capsule"]["manifest_sha256"]
        records = json.loads(raw_manifest)
        assert len(records) == PINS["capsule"]["payload_record_count"]
        assert set(named) == set(records) | {"SHA256SUMS.json"}
        data = {}
        for name, pin in records.items():
            pure = pathlib.PurePosixPath(name)
            assert not pure.is_absolute() and ".." not in pure.parts and pure.as_posix() == name
            data[name] = checked(archive.extractfile(named[name]).read(), pin)
    module, endpoint = PINS["module"], PINS["endpoint"]
    stem = module.replace(".", "/")
    acceptance = json.loads(data["acceptance.json"])
    report = json.loads(data["offline-verification.json"])
    rows = json.loads(data["native-module-results.json"])
    assert acceptance["status"] == report["status"] == "passed"
    assert acceptance["source_commit"] == report["source_commit"] == PINS["native_source_commit"]
    assert acceptance["failures"] == report["failures"] == []
    assert acceptance["strict_build_count"] == report["strict_build_count"] == 1
    assert acceptance["fresh_official_replay_count"] == report["fresh_official_replay_count"] == 1
    assert acceptance["imported_type_axiom_audit_count"] == report["imported_type_axiom_audit_count"] == 1
    assert acceptance["dependency_compilations"] == acceptance["dependency_replays"] == 0
    assert acceptance["ledger_manually_changed"] is False
    assert acceptance["active_source_integration"] is False and acceptance["canonical_active_acceptance"] is False
    assert acceptance["verification_route"] == "offline-direct-native"
    assert acceptance["endpoints"] == [endpoint]
    assert set(rows) == {module} and rows == acceptance["module_results"] == report["module_results"]
    row = rows[module]
    assert row["status"] == "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"
    assert row["strict_build"] == row["same_object_official_replay"] == row["imported_type_axiom_audit"] == "passed"
    assert row["source_sha256"] == PINS["source_sha256"]
    assert row["object_sha256"] == PINS["object_sha256"] and row["object_bytes"] == PINS["object_bytes"]
    assert row["endpoints"] == [endpoint] and set(row["axioms"]) == {endpoint}
    assert set(row["axioms"][endpoint]) == {"propext", "Classical.choice", "Quot.sound"}
    assert sha(data["native-source/" + stem + ".lean"]) == PINS["source_sha256"]
    assert data["native-source/" + stem + ".lean"] == (HERE / "OuterElevenActual196Residual.lean.txt").read_bytes()
    assert sha(data["native-ImportedAudit.lean"]) == PINS["audit_sha256"]
    assert data["native-ImportedAudit.lean"] == (HERE / "ImportedAudit.lean.txt").read_bytes()
    obj = data["actual-files/lean/.lake/build/lib/lean/" + stem + ".olean"]
    checked(obj, {"bytes": PINS["object_bytes"], "sha256": PINS["object_sha256"]})
    work = "/home/runner/work/_temp/r92-outer11-actual196-residual-evidence/native-source"
    project = "/home/runner/work/p196-algorithm/p196-algorithm/lean"
    compiler = "/home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean"
    commands = [
        [compiler, "-DwarningAsError=true", "-j1", "-o", project + "/.lake/build/lib/lean/" + stem + ".olean", work + "/" + stem + ".lean"],
        [project + "/.lake/lean4checker/.lake/build/bin/lean4checker", "-v", module],
        [compiler, "-DwarningAsError=true", "-j1", work.removesuffix("/native-source") + "/native-ImportedAudit.lean"],
    ]
    stages = ["native-build-OuterElevenActual196Residual", "native-replay-OuterElevenActual196Residual", "native-audit-ImportedAudit.lean"]
    for stage, command in zip(stages, commands):
        pin = PINS["stages"][stage]
        receipt = json.loads(checked(data[stage + ".json"], pin["receipt"]))
        checked(data[stage + ".log"], pin["log"])
        checked(data[stage + ".started.json"], pin["started"])
        assert receipt["command"] == command and receipt["cwd"] == work
        assert receipt["returncode"] == 0 and receipt["timeout"] is False
        assert receipt["LEAN_PATH"] == project + "/.lake/build/lib/lean"
        assert receipt["LEAN_SYSROOT"] == compiler.removesuffix("/bin/lean")
        assert receipt["LEAN_NUM_THREADS"] == "1" and receipt["effective_timeout_seconds"] == 1200
        assert receipt["log_sha256"] == sha(data[stage + ".log"])
    identity = json.loads(data["official-checker-identity.json"])
    assert identity == {
        "executable_sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",
        "fresh_clone": True, "source_commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f",
        "toolchain": "leanprover/lean4:v4.19.0", "tracked_tree_clean": True}
    poststate = json.loads(data["poststate-verify.json"])
    assert poststate["status"] == "passed" and poststate["failures"] == []
    assert poststate["checker"]["head"] == identity["source_commit"]
    assert poststate["checker"]["tracked_tree_clean"] is True
    manifest_path = "actual-files/" + str(HERE.relative_to(ROOT)) + "/dependency-manifest.json"
    original_raw = data[manifest_path]
    assert sha(original_raw) == PINS["original_dependency_manifest_sha256"]
    original = json.loads(original_raw)
    updated_raw = (HERE / "dependency-manifest.json").read_bytes()
    assert sha(updated_raw) == PINS["repaired_dependency_manifest_sha256"]
    updated = json.loads(updated_raw)
    assert updated["files"] == PINS["bound_files"]
    assert {k: v for k, v in updated.items() if k != "files"} == original
    for name, pin in updated["files"].items():
        checked((HERE / name).read_bytes(), pin)
    modules = original["modules"]
    lake, bare = acceptance["reused_import_keys"], acceptance["reused_bare_objects"]
    assert len(lake) == 18 and len(bare) == 16 and not set(lake) & set(bare)
    assert set(modules) == set(lake) | set(bare) == set(poststate["dependencies"])
    assert original["expected_module_count"] == original["known_accepted_module_count"] == 34
    assert original["expected_lake_module_count"] == 18 and original["expected_bare_module_count"] == 16
    assert original["expected_product_files"] == 142 and original["pending_modules"] == []
    for name, pin in modules.items():
        observation = poststate["dependencies"][name]
        assert observation["source_sha256"] == pin["source_sha256"]
        assert pin["status"] == "ACCEPTED"
        if name in lake:
            assert pin["kind"] == "genuine-Lake-seven-companions"
            assert pin["key"] == observation["key"] == lake[name]
        else:
            assert pin["kind"] == "genuine-bare-olean"
            assert pin["object_sha256"] == observation["object_sha256"] == bare[name]
    intake = json.loads(data["import-intake.json"])
    assert intake["status"] == "passed" and len(intake["restored_files"]) == 142
    for path, pin in intake["restored_files"].items():
        checked(data["actual-files/" + path], pin)
    ledger = data["original-kernel-replay-ok.json"]
    assert ledger == data["actual-kernel-replay-ok.json"]
    assert sha(ledger) == acceptance["original_ledger_sha256"] == "c520ac047e286713fcc9860d5511c5f857c872b28598712c2f8e99ea21aa72aa"
    # Preserve the immutable proof packet and its original metadata failure separately.
    shutil.copy2(archive_path, OUT / "accepted-original-native.tar.gz")
    for name in ["acceptance.json", "offline-verification.json", "native-module-results.json",
                 "official-checker-identity.json", "publication_metadata.json"]:
        source = original_dir / name
        shutil.copy2(source, OUT / ("original-" + name))
    for name in stages:
        for suffix in [".json", ".log", ".started.json"]:
            (OUT / ("original-" + name + suffix)).write_bytes(data[name + suffix])
    (OUT / "original-dependency-record.json").write_bytes(original_raw)
    for name in ["dependency-manifest.json", "metadata-completion-pins.json",
                 "metadata_complete.py", "DEPENDENCY_METADATA_DIFF.patch", "METADATA_COMPLETION.md"]:
        shutil.copy2(HERE / name, OUT / name)
    save("authenticated-original-native.json", {
        "status": "passed", "original_evidence_commit": PINS["original_commit"],
        "original_source_commit": PINS["native_source_commit"], "original_run_id": PINS["original_run_id"],
        "authenticated_payload_records": len(records), "native_module": module,
        "endpoint": endpoint, "object_sha256": PINS["object_sha256"],
        "strict_build_count": 0, "fresh_official_replay_count": 0, "imported_type_axiom_audit_count": 0,
        "retained_original_strict_build_count": 1, "retained_original_official_replay_count": 1,
        "retained_original_imported_type_axiom_audit_count": 1,
        "accepted_import_module_count": 34, "genuine_product_count": 142,
        "dependency_module_rows_unchanged": True, "added_file_identity_count": 17,
        "active_source_integration": False, "ledger_manually_changed": False,
        "source_and_full_audit_unchanged": True, "p196": "UNRESOLVED"})

def execute(name, command):
    try:
        run("publication-" + name, command, timeout=900)
        status = "passed"
    except BaseException:
        status = "failed"
    path = OUT / ("publication-" + name + ".json")
    return {"status": status, **(json.loads(path.read_text()) if path.exists() else {})}

def publish():
    assert os.environ["GITHUB_REF_NAME"] == BRANCH
    head = capture("publication-source-head", ["git", "rev-parse", "HEAD"]).decode().strip()
    assert head == os.environ["GITHUB_SHA"]
    authpath = OUT / "authenticated-original-native.json"
    auth = json.loads(authpath.read_text()) if authpath.exists() else {"status": "failed"}
    checks = []
    if auth["status"] == "passed":
        for name, command in [
            ("maintenance-tests", ["python3", "-B", "-m", "unittest", "discover", "-s", "tools", "-p", "test_*.py"]),
            ("catalog-write", ["python3", "tools/research_catalog.py", "--write"]),
            ("catalog-check", ["python3", "tools/research_catalog.py", "--check"]),
            ("references-check", ["python3", "tools/check_references.py", "--check"]),
            ("checkpoints-check", ["python3", "tools/audit_checkpoints.py", "--check"]),
            ("preservation-check", ["python3", "tools/audit_preservation.py", "--check"]),
        ]:
            checks.append(execute(name, command))
    passed = auth["status"] == "passed" and len(checks) == 6 and all(r["status"] == "passed" for r in checks)
    completion = {"status": "passed" if passed else "metadata-incomplete",
        "verification_route": "metadata-only-original-native-receipt-reuse",
        "metadata_candidate": head, "run_id": int(os.environ["GITHUB_RUN_ID"]),
        "original_native": auth, "checks": checks, "fresh_native_commands": 0,
        "active_source_integration": False, "p196": "UNRESOLVED"}
    save("metadata-completion.json", completion)
    DEST.mkdir(parents=True, exist_ok=True)
    for name in ["metadata-completion.json", "authenticated-original-native.json",
                 "original-acceptance.json", "original-publication_metadata.json"]:
        if (OUT / name).exists():
            shutil.copy2(OUT / name, DEST / name)
    save("receipt-checksums.json", {str(p.relative_to(OUT)): {"bytes": p.stat().st_size, "sha256": sha(p.read_bytes())}
         for p in sorted(OUT.rglob("*")) if p.is_file() and p.name != "receipt-checksums.json"})
    archive_path = DEST / "metadata-evidence.tar.gz"
    with tarfile.open(archive_path, "w:gz") as archive:
        for path in sorted(OUT.rglob("*")):
            if path.is_file():
                archive.add(path, arcname=str(path.relative_to(OUT)), recursive=False)
    assert archive_path.stat().st_size < 95000000
    summary = {"metadata_status": completion["status"], "original_native_evidence_commit": PINS["original_commit"],
        "original_native_source_commit": PINS["native_source_commit"], "original_native_run": PINS["original_run_id"],
        "archive_sha256": sha(archive_path.read_bytes()), "archive_bytes": archive_path.stat().st_size,
        "fresh_native_commands": 0, "source_object_and_full_type_unchanged": True}
    (DEST / "SUMMARY.json").write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    for name in ["final-catalog-write", "final-catalog-check"]:
        command = ["python3", "tools/research_catalog.py", "--write" if name.endswith("write") else "--check"]
        result = execute(name, command)
        if result["status"] != "passed":
            passed = False
    if not passed:
        completion["status"] = "metadata-incomplete"
        summary["metadata_status"] = "metadata-incomplete"
        (DEST / "metadata-completion.json").write_text(json.dumps(completion, indent=2, sort_keys=True) + "\n")
        (DEST / "SUMMARY.json").write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    sys.path.insert(0, str(ROOT / "tools"))
    from research_catalog import OUTPUTS
    run("publication-stage", ["git", "add", "--", str(DEST.relative_to(ROOT)), *OUTPUTS], timeout=60)
    run("publication-commit", ["git", "-c", "user.name=github-actions[bot]",
        "-c", "user.email=41898282+github-actions[bot]@users.noreply.github.com",
        "commit", "-m", "Complete integrated actual196 dependency metadata using unchanged original native proof [skip ci]"], timeout=120)
    commit = capture("publication-committed-head", ["git", "rev-parse", "HEAD"]).decode().strip()
    remote = capture("publication-remote-head", ["git", "ls-remote", "--heads", "origin", "refs/heads/" + BRANCH], timeout=30).decode().strip()
    assert remote and remote.split()[0] == head, "Finite ref advanced; retain artifact without overwriting its head"
    run("publication-push", ["git", "push", "origin", "HEAD:refs/heads/" + BRANCH], timeout=180)
    save("publication-result.json", {"permanent_evidence_commit": commit, **summary})
    print(json.dumps({"permanent_evidence_commit": commit, **summary}), flush=True)
    if not passed:
        raise SystemExit("Metadata completion incomplete; original native acceptance and actual failure retained")

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("stage", choices=["authenticate", "publish"])
    stage = parser.parse_args().stage
    try:
        globals()[stage]()
    except BaseException as error:
        (OUT / ("failure-metadata-" + stage + ".log")).write_text(traceback.format_exc())
        save("failure-metadata-" + stage + ".json", {"status": "failed", "exception": repr(error),
                                                   "fresh_native_commands": 0, "p196": "UNRESOLVED"})
        raise

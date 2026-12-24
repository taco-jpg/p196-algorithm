#!/usr/bin/env python3
"""Repair retained metadata only; never execute a Lean or replay command."""
import hashlib, json, os, pathlib, shutil, signal, subprocess, sys, time, traceback
ROOT = pathlib.Path(__file__).resolve().parents[3]
HERE = pathlib.Path(__file__).resolve().parent
ORIGINAL = "9ff68c4a7ed18deb37c0ba407cdeb96e25a7227e"
EVIDENCE = HERE / "evidence/run-51671452619-1"
BRANCH = "research/serotine92-outer11-consumers-verify-20261224"
TEMP = pathlib.Path(os.environ["RUNNER_TEMP"]) / "r92-consumers-metadata-repair"
TEMP.mkdir(parents=True, exist_ok=True)
DEST = HERE / "metadata_repair" / ("run-" + os.environ["GITHUB_RUN_ID"] + "-" + os.environ["GITHUB_RUN_ATTEMPT"])

def digest(data):
    return hashlib.sha256(data).hexdigest()

def run(label, command, timeout=900, required=True):
    start = time.monotonic()
    began = float(os.environ["R92_JOB_STARTED_AT"])
    timeout = min(timeout, max(0.01, began + 25 * 60 - time.time()))
    log = TEMP / (label + ".log")
    row = {"label": label, "command": command, "started_at": time.time()}
    (TEMP / (label + ".started.json")).write_text(json.dumps(row, indent=2) + "\n")
    timed = False
    with log.open("wb") as stream:
        process = subprocess.Popen(command, cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT,
                                   start_new_session=True)
        try:
            code = process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            code = process.wait()
            timed = True
    row.update(returncode=code, timeout=timed, elapsed_seconds=time.monotonic() - start,
               log_sha256=digest(log.read_bytes()), status="passed" if code == 0 and not timed else "failed")
    (TEMP / (label + ".json")).write_text(json.dumps(row, indent=2) + "\n")
    print(log.read_text(errors="replace"), flush=True)
    if required and row["status"] != "passed":
        raise RuntimeError(label + " failed; actual output retained")
    return row


def capture(label, command, timeout=180):
    run(label, command, timeout=timeout)
    return (TEMP / (label + ".log")).read_bytes()

def preserve_original_native_bytes():
    relative = str(EVIDENCE.relative_to(ROOT))
    names = capture("original-native-files", ["git", "ls-tree", "-r", "--name-only", ORIGINAL, "--", relative]).decode().splitlines()
    assert names, "Original native evidence is unavailable"
    unchanged = names + ["tools/verify.py", "tools/lean_source.py", "lean",
        str(HERE.relative_to(ROOT) / "gate.py"),
        str(HERE.relative_to(ROOT) / "persist.py"),
        str(HERE.relative_to(ROOT) / "gate-config.json"),
        str(HERE.relative_to(ROOT) / "OuterElevenSecondThree.lean.txt"),
        str(HERE.relative_to(ROOT) / "OuterElevenTrace36.lean.txt"),
        str(HERE.relative_to(ROOT) / "ImportedAuditSecondThree.lean.txt"),
        str(HERE.relative_to(ROOT) / "ImportedAuditTrace36.lean.txt")]
    run("original-native-identity", ["git", "diff", "--exit-code", ORIGINAL, "--", *unchanged], timeout=60)
    capsule = (EVIDENCE / "actual-evidence.tar.gz").read_bytes()
    assert len(capsule) == 8790973 and digest(capsule) == "6f5db9723d69b7dc7d8c0877e06d46c104ec017c86e38502d5b7e4360adaa039"
    acceptance = json.loads((EVIDENCE / "acceptance.json").read_text())
    assert acceptance["status"] == "passed" and acceptance["verification_route"] == "offline-direct-native"
    assert acceptance["source_commit"] == "62fea42a11bd587f3a4785596cad53393dfbf147"
    assert acceptance["active_source_integration"] is False and acceptance["canonical_active_acceptance"] is False
    assert (acceptance["strict_build_count"], acceptance["fresh_official_replay_count"],
            acceptance["imported_type_axiom_audit_count"]) == (2, 2, 4)
    manifest_bytes = (EVIDENCE / "accepted91-publication-manifest.json").read_bytes()
    assert len(manifest_bytes) == 30935 and digest(manifest_bytes) == "c97cd667bcf9bd739fe6f591879e19982a71a0ebedaf611aa48c8452bb4c2686"
    original = json.loads(manifest_bytes)["files"]
    bindings = json.loads((HERE / "retained_members.json").read_text())
    assert len(bindings) == len(original) == 99 and set(bindings) == set(original)
    for name, expected in bindings.items():
        part = pathlib.PurePosixPath(name)
        assert not part.is_absolute() and ".." not in part.parts and part.as_posix() == name
        assert expected["bytes"] == original[name]["bytes"] and expected["sha256"] == original[name]["sha256"]
        path = EVIDENCE / name
        assert path.is_file() and not path.is_symlink(), "Original retained member missing"
        content = path.read_bytes()
        assert len(content) == expected["bytes"] and digest(content) == expected["sha256"], name
        blob = hashlib.sha1(b"blob " + str(len(content)).encode() + b"\0" + content).hexdigest()
        assert blob == expected["git_blob_sha1"], name
    assert not (ROOT / ".github/workflows/research-r92-outer11-consumers.yml").exists(), "Completed native trigger must be retired"
    return {"native_evidence_commit": ORIGINAL, "original_native_files_unchanged": len(names),
            "original_accepted_import_publication_members_authenticated": 99,
            "new_lean_compilations": 0, "new_official_replays": 0, "new_endpoint_audits": 0}

def main():
    assert os.environ["GITHUB_REF_NAME"] == BRANCH, "Metadata publication is restricted to the original finite branch"
    head = capture("source-head", ["git", "rev-parse", "HEAD"]).decode().strip()
    assert head == os.environ["GITHUB_SHA"], "Unexpected source checkout"
    run("original-native-fetch", ["git", "fetch", "--no-tags", "--depth=1", "origin", ORIGINAL], timeout=180)
    scope = preserve_original_native_bytes()
    run("exact-historical-objects", ["python3",
        "research/checkpoints/serotine92-incoming-predecessor-prefix/fetch_snapshot_refs.py"], timeout=480)
    commands = [
        ("tooling-regression-tests", ["python3", "-B", "-m", "unittest", "discover", "-s", "tools", "-p", "test_*.py"]),
        ("catalog-write", ["python3", "tools/research_catalog.py", "--write"]),
        ("catalog-check", ["python3", "tools/research_catalog.py", "--check"]),
        ("references-check", ["python3", "tools/check_references.py", "--check"]),
        ("checkpoints-check", ["python3", "tools/audit_checkpoints.py", "--check"]),
        ("preservation-check", ["python3", "tools/audit_preservation.py", "--check"]),
    ]
    checks = [run(label, command, required=False) for label, command in commands]
    scope.update(source_commit=os.environ["GITHUB_SHA"], original_native_run=51671452619,
                 verification_route="metadata-only", native_acceptance="original-offline-direct-native",
                 active_source_integration=False, canonical_native_acceptance=False,
                 exact_historical_publications=2, exact_historical_rows=101, p196="UNRESOLVED")
    result = {"status": "passed" if all(row["status"] == "passed" for row in checks) else "failed",
              "checks": checks, "native_acceptance_separate": True}
    DEST.mkdir(parents=True, exist_ok=True)
    for path in sorted(TEMP.glob("*")):
        if path.is_file():
            shutil.copy2(path, DEST / path.name)
    (DEST / "scope.json").write_text(json.dumps(scope, indent=2, sort_keys=True) + "\n")
    (DEST / "actual_metadata_results.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    final_checks = [
        run("final-catalog-write", ["python3", "tools/research_catalog.py", "--write"], required=False),
        run("final-catalog-check", ["python3", "tools/research_catalog.py", "--check"], required=False),
    ]
    if any(row["status"] != "passed" for row in final_checks):
        result["status"] = "failed"
        result["final_catalog_errors"] = final_checks
        (DEST / "actual_metadata_results.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    # Original receipts, old proof sources, real kernel ledger, and verifier stay byte-identical.
    preserve_original_native_bytes()
    sys.path.insert(0, str(ROOT / "tools"))
    from research_catalog import OUTPUTS
    run("publication-stage", ["git", "add", "--", str(DEST.relative_to(ROOT)), *OUTPUTS], timeout=60)
    run("publication-commit", ["git", "-c", "user.name=github-actions[bot]",
        "-c", "user.email=41898282+github-actions[bot]@users.noreply.github.com",
        "commit", "-m", "Retain actual metadata-only resolution of original offline consumer evidence [skip ci]"], timeout=120)
    commit = capture("publication-head", ["git", "rev-parse", "HEAD"]).decode().strip()
    observed = capture("publication-remote-head",
        ["git", "ls-remote", "--heads", "origin", "refs/heads/" + BRANCH], timeout=30).decode().strip()
    assert observed and observed.split()[0] == os.environ["GITHUB_SHA"], "Finite ref advanced; preserve artifact without overwriting"
    run("publication-push", ["git", "push", "origin", "HEAD:refs/heads/" + BRANCH], timeout=180)
    receipt = {"metadata_evidence_commit": commit, "metadata_status": result["status"], **scope}
    (TEMP / "publication-result.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps(receipt, sort_keys=True), flush=True)
    if result["status"] != "passed":
        raise SystemExit("Actual metadata failure retained; original native acceptance unchanged")

if __name__ == "__main__":
    try:
        main()
    except BaseException:
        (TEMP / "failure.log").write_text(traceback.format_exc())
        raise

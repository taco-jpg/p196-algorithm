#!/usr/bin/env python3
"""Reuse three accepted Neighbor objects and their original receipts."""
import json, pathlib, re, tarfile

PASS = "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def checked(data, pin, sha):
    assert len(data) == pin["bytes"] and sha(data) == pin["sha256"]
    return data

def validate(spec):
    assert spec["schema"] == 1 and spec["ready"] is True
    assert len(spec["bare"]) == 3
    assert sum(len(p["endpoints"]) for p in spec["bare"].values()) == 5
    carrier = spec["carrier"]
    for field in ["commit", "git_blob", "summary_git_blob", "source_commit"]:
        assert re.fullmatch(r"[0-9a-f]{40}", carrier[field])
    for field in ["sha256", "manifest_sha256", "acceptance_sha256", "summary_sha256"]:
        assert re.fullmatch(r"[0-9a-f]{64}", carrier[field])
    assert carrier["bytes"] > 0 and carrier["payload_records"] > 0 and carrier["run_id"] > 0
    assert carrier["attempt"] == 1
    for module, pin in spec["bare"].items():
        assert re.fullmatch(r"P196\.[A-Za-z_0-9.]+", module)
        for field in ["source_sha256", "object_sha256", "audit_sha256"]:
            assert re.fullmatch(r"[0-9a-f]{64}", pin[field])
        assert pin["source_bytes"] > 0 and pin["object_bytes"] > 0 and pin["audit_bytes"] > 0

def restore(ROOT, LEAN, HERE, OUT, spec, run, capture, sha, save):
    validate(spec)
    intake = json.loads((OUT / "import-intake.json").read_text())
    assert intake["status"] == "passed" and intake["incoming_intake_completed"] is True
    assert intake["accepted_import_modules"] == 24 and len(intake["restored_files"]) == 108
    carrier = spec["carrier"]
    run("accepted-neighbor-fetch", ["git", "fetch", "--no-tags", "--depth=1", "origin", carrier["commit"]], timeout=180)
    locator = carrier["commit"] + ":" + carrier["path"]
    assert capture("accepted-neighbor-blob", ["git", "rev-parse", locator]).decode().strip() == carrier["git_blob"]
    run("accepted-neighbor-copy", ["git", "show", locator], echo=False, timeout=180,
        output_name="accepted-neighbor-original.tar.gz")
    archive_path = OUT / "accepted-neighbor-original.tar.gz"
    checked(archive_path.read_bytes(), carrier, sha)
    with tarfile.open(archive_path, "r:gz") as archive:
        members = archive.getmembers()
        assert all(m.isfile() for m in members)
        assert len({m.name for m in members}) == len(members)
        named = {m.name: m for m in members}
        manifest_raw = archive.extractfile(named["SHA256SUMS.json"]).read()
        assert sha(manifest_raw) == carrier["manifest_sha256"]
        records = json.loads(manifest_raw)
        assert len(records) == carrier["payload_records"]
        assert set(named) == set(records) | {"SHA256SUMS.json"}
        data = {}
        for name, pin in records.items():
            pure = pathlib.PurePosixPath(name)
            assert not pure.is_absolute() and ".." not in pure.parts and pure.as_posix() == name
            data[name] = checked(archive.extractfile(named[name]).read(), pin, sha)
    acceptance_raw = data["acceptance.json"]
    assert sha(acceptance_raw) == carrier["acceptance_sha256"]
    acceptance = json.loads(acceptance_raw)
    native = json.loads(data["offline-verification.json"])
    for receipt in [acceptance, native]:
        assert receipt["status"] == "passed" and receipt["failures"] == []
        assert receipt["source_commit"] == carrier["source_commit"]
        assert receipt["verification_route"] == "offline-direct-native"
        assert receipt["active_source_integration"] is False and receipt["canonical_active_acceptance"] is False
        assert receipt["strict_build_count"] == receipt["fresh_official_replay_count"] == 3
        assert receipt["imported_type_axiom_audit_count"] == 5
        assert receipt["dependency_compilations"] == receipt["dependency_replays"] == 0
        assert receipt["ledger_manually_changed"] is False
        assert receipt["original_ledger_sha256"] == spec["ledger"]["sha256"]
        assert set(receipt["module_results"]) == set(spec["bare"])
    assert native["module_results"] == acceptance["module_results"]
    previous = json.loads((HERE / "incoming-imports.json").read_text())
    assert acceptance["reused_import_keys"] == {m: p["key"] for m, p in previous["lake"].items()}
    assert acceptance["reused_bare_objects"] == {m: p["object_sha256"] for m, p in previous["bare"].items()}
    checker_identity = json.loads(data["official-checker-identity.json"])
    assert checker_identity["source_commit"] == "e11f65c651edd58d68ba260015d2bfde5102cd7f"
    assert checker_identity["fresh_clone"] is True and checker_identity["tracked_tree_clean"] is True
    assert json.loads(data["poststate-verify.json"])["status"] == "passed"
    summary_locator = carrier["commit"] + ":" + carrier["summary_path"]
    summary_raw = capture("accepted-neighbor-summary", ["git", "show", summary_locator])
    assert capture("accepted-neighbor-summary-blob", ["git", "rev-parse", summary_locator]).decode().strip() == carrier["summary_git_blob"]
    assert sha(summary_raw) == carrier["summary_sha256"]
    summary = json.loads(summary_raw)
    assert summary["run_id"] == carrier["run_id"] and summary["attempt"] == carrier["attempt"]
    assert summary["verified_source_commit"] == carrier["source_commit"]
    assert summary["archive_sha256"] == carrier["sha256"] and summary["archive_bytes"] == carrier["bytes"]
    assert summary["mathematical_acceptance"] == acceptance
    expected_names = [name for pin in spec["bare"].values() for name in pin["endpoints"]]
    assert len(set(expected_names)) == 5 and set(acceptance["endpoints"]) == set(expected_names)
    restored = dict(intake["restored_files"])
    added = {}
    for module, pin in spec["bare"].items():
        row = acceptance["module_results"][module]
        assert row["module"] == module and row["status"] == PASS
        assert row["source_sha256"] == pin["source_sha256"]
        assert row["object_sha256"] == pin["object_sha256"] and row["object_bytes"] == pin["object_bytes"]
        assert row["strict_build"] == row["same_object_official_replay"] == row["imported_type_axiom_audit"] == "passed"
        assert row["endpoints"] == pin["endpoints"] and set(row["axioms"]) == set(pin["endpoints"])
        assert all(set(a) <= ALLOWED for a in row["axioms"].values())
        assert acceptance["source_modules_sha256"][module] == pin["source_sha256"]
        assert acceptance["original_source_commits"][module] == pin["original_source_commit"]
        source = checked(data[pin["source_member"]], {"bytes": pin["source_bytes"], "sha256": pin["source_sha256"]}, sha)
        obj = checked(data[pin["object_member"]], {"bytes": pin["object_bytes"], "sha256": pin["object_sha256"]}, sha)
        checked(data[pin["audit_member"]], {"bytes": pin["audit_bytes"], "sha256": pin["audit_sha256"]}, sha)
        stages = [pin["build_stage"], pin["replay_stage"], pin["audit_stage"]]
        receipts = [json.loads(data[stage + ".json"]) for stage in stages]
        for stage, receipt in zip(stages, receipts):
            assert receipt["returncode"] == 0 and receipt["timeout"] is False
            assert receipt["log_sha256"] == sha(data[stage + ".log"])
            assert receipt["LEAN_NUM_THREADS"] == "1"
            assert receipt["deadline_phase"] == "native" and 0 < receipt["effective_timeout_seconds"] <= 1200
        build, replay, audit = receipts
        stem = module.replace(".", "/")
        original_root = "/home/runner/work/p196-algorithm/p196-algorithm"
        original_work = "/home/runner/work/_temp/r92-neighbor-fifth-support-evidence/native-source"
        original_object = original_root + "/lean/.lake/build/lib/lean/" + stem + ".olean"
        original_source = original_work + "/" + stem + ".lean"
        compiler = "/home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean"
        checker = original_root + "/lean/.lake/lean4checker/.lake/build/bin/lean4checker"
        original_audit = "/home/runner/work/_temp/r92-neighbor-fifth-support-evidence/" + pin["audit_member"]
        assert build["command"] == [compiler, "-DwarningAsError=true", "-j1", "-o", original_object, original_source]
        assert replay["command"] == [checker, "-v", module]
        assert audit["command"] == [compiler, "-DwarningAsError=true", "-j1", original_audit]
        assert all(r["cwd"] == original_work and r["LEAN_PATH"] == original_root + "/lean/.lake/build/lib/lean"
                   for r in receipts)
        destination = OUT / "accepted-neighbor-sources" / (stem + ".lean")
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(source)
        assert not (LEAN / (stem + ".lean")).exists()
        name = "lean/.lake/build/lib/lean/" + stem + ".olean"
        target = ROOT / name
        assert not target.exists() and name not in restored
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(obj)
        added[name] = {"bytes": len(obj), "sha256": sha(obj)}
        restored[name] = added[name]
    assert len(added) == 3 and len(restored) == 111
    original_ledger = checked(data["actual-kernel-replay-ok.json"], spec["ledger"], sha)
    assert original_ledger == (LEAN / ".lake/kernel-replay-ok.json").read_bytes()
    assert original_ledger == (OUT / "original-kernel-replay-ok.json").read_bytes()
    (OUT / "accepted-neighbor-acceptance.json").write_bytes(acceptance_raw)
    (OUT / "accepted-neighbor-offline-verification.json").write_bytes(data["offline-verification.json"])
    (OUT / "accepted-neighbor-SHA256SUMS.json").write_bytes(manifest_raw)
    intake.update(neighbor_intake_completed=True, neighbor_carrier=carrier,
                  neighbor_validated_members=len(records), restored_files=restored,
                  neighbor_restored_files=added, accepted_import_modules=27,
                  genuine_lake_import_modules=14, genuine_bare_import_modules=13,
                  old_modules_built=[], old_modules_replayed=[], ledger_manually_changed=False)
    save("import-intake.json", intake)
    check(ROOT, LEAN, OUT, spec, sha)
    return intake

def check(ROOT, LEAN, OUT, spec, sha):
    path = OUT / "import-intake.json"
    if not path.exists():
        return
    intake = json.loads(path.read_text())
    if not intake.get("neighbor_intake_completed"):
        return
    assert intake["accepted_import_modules"] == 27 and len(intake["restored_files"]) == 111
    for module, pin in spec["bare"].items():
        stem = module.replace(".", "/")
        checked((OUT / "accepted-neighbor-sources" / (stem + ".lean")).read_bytes(),
                {"bytes": pin["source_bytes"], "sha256": pin["source_sha256"]}, sha)
        assert not (LEAN / (stem + ".lean")).exists()
        checked((LEAN / ".lake/build/lib/lean" / (stem + ".olean")).read_bytes(),
                {"bytes": pin["object_bytes"], "sha256": pin["object_sha256"]}, sha)
        for suffix in [".olean.hash", ".ilean", ".ilean.hash", ".trace"]:
            assert not (LEAN / ".lake/build/lib/lean" / (stem + suffix)).exists()
        for suffix in [".c", ".c.hash"]:
            assert not (LEAN / ".lake/build/ir" / (stem + suffix)).exists()
    for name, pin in intake["restored_files"].items():
        checked((ROOT / name).read_bytes(), pin, sha)
    checked((LEAN / ".lake/kernel-replay-ok.json").read_bytes(), spec["ledger"], sha)

def observations(LEAN, OUT, spec, sha):
    result = {}
    for module in spec["bare"]:
        stem = module.replace(".", "/")
        source = OUT / "accepted-neighbor-sources" / (stem + ".lean")
        obj = LEAN / ".lake/build/lib/lean" / (stem + ".olean")
        result[module] = {"source_sha256": sha(source.read_bytes()) if source.exists() else None,
                          "object_sha256": sha(obj.read_bytes()) if obj.exists() else None}
    return result

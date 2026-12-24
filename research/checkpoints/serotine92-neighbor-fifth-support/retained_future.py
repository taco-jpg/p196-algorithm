#!/usr/bin/env python3
"""Reuse only the genuinely completed Future2 from the preserved first cohort."""
import json, pathlib, shutil
from accepted_incoming import unpack, checked_bytes, accepted_row

def restore(ROOT, LEAN, HERE, OUT, pin, config, run, capture, sha, save):
    assert pin["schema"] == 1 and pin["ready"] is True
    module = pin["module"]
    assert config["modules"][1] == module and config["sources"][module]["source_sha256"] == pin["source_sha256"]
    run("retained-future-fetch", ["git", "fetch", "--no-tags", "--depth=1", "origin", pin["commit"]], timeout=180)
    locator = pin["commit"] + ":" + pin["path"]
    blob = capture("retained-future-blob", ["git", "rev-parse", locator]).decode().strip()
    assert blob == pin["git_blob_sha1"]
    archive = ROOT / pin["path"]
    checked_bytes(archive.read_bytes(), pin, sha)
    manifest, data = unpack(archive, "SHA256SUMS.json", pin, sha)
    assert sha(data["native-module-results.json"]) == pin["results_sha256"]
    assert sha(data["offline-verification.json"]) == pin["report_sha256"]
    assert sha(data["poststate-verify.json"]) == pin["poststate_sha256"]
    rows = json.loads(data["native-module-results.json"])
    report = json.loads(data["offline-verification.json"])
    assert set(rows) == set(config["modules"])
    row = rows[module]
    accepted_row(row, module, pin)
    assert row["strict_build"] == row["same_object_official_replay"] == row["imported_type_axiom_audit"] == "passed"
    assert report["source_commit"] == pin["source_commit"] and report["module_results"] == rows
    assert report["status"] == "failed"
    assert report["failures"] == [config["modules"][0], config["modules"][2]]
    assert report["strict_build_count"] == report["fresh_official_replay_count"] == 1
    assert report["imported_type_axiom_audit_count"] == 2
    assert report["dependency_compilations"] == report["dependency_replays"] == 0
    assert report["ledger_manually_changed"] is False
    assert report["active_source_integration"] is False and report["canonical_active_acceptance"] is False
    poststate = json.loads(data["poststate-verify.json"])
    assert poststate["status"] == "passed" and poststate["failures"] == []
    assert poststate["checker"]["head"] == "e11f65c651edd58d68ba260015d2bfde5102cd7f"
    assert poststate["checker"]["tracked_tree_clean"] is True
    identity = json.loads(data["official-checker-identity.json"])
    assert identity["source_commit"] == poststate["checker"]["head"]
    assert identity["toolchain"] == "leanprover/lean4:v4.19.0"
    assert identity["fresh_clone"] is True and identity["tracked_tree_clean"] is True
    assert identity["executable_sha256"] == "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
    stem = module.replace(".", "/")
    source = checked_bytes(data[pin["source_member"]], {"bytes": pin["source_bytes"], "sha256": pin["source_sha256"]}, sha)
    assert source == (HERE / (module.rsplit(".", 1)[-1] + ".lean.txt")).read_bytes()
    assert source == (OUT / "native-source" / (stem + ".lean")).read_bytes()
    audit = checked_bytes(data[pin["audit_member"]], {"bytes": pin["audit_bytes"], "sha256": pin["audit_sha256"]}, sha)
    assert audit == (HERE / config["imported_audits"][1]["path"]).read_bytes()
    assert config["imported_audits"][1]["endpoints"] == pin["endpoints"]
    old = json.loads(data["import-intake.json"])
    current = json.loads((OUT / "import-intake.json").read_text())
    assert old["status"] == current["status"] == "passed"
    assert old["incoming_intake_completed"] is True and current["incoming_intake_completed"] is True
    assert old["restored_files"] == current["restored_files"] and len(old["restored_files"]) == 108
    for path, expected in old["restored_files"].items():
        checked_bytes(data["actual-files/" + path], expected, sha)
        checked_bytes((ROOT / path).read_bytes(), expected, sha)
    ledger = data["original-kernel-replay-ok.json"]
    assert ledger == data["actual-kernel-replay-ok.json"] == (OUT / "original-kernel-replay-ok.json").read_bytes()
    assert ledger == (LEAN / ".lake/kernel-replay-ok.json").read_bytes()
    assert sha(ledger) == report["original_ledger_sha256"]
    work = "/home/runner/work/_temp/r92-neighbor-fifth-support-evidence/native-source"
    project = "/home/runner/work/p196-algorithm/p196-algorithm/lean"
    compiler = "/home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean"
    commands = [
        [compiler, "-DwarningAsError=true", "-j1", "-o", project + "/.lake/build/lib/lean/" + stem + ".olean", work + "/" + stem + ".lean"],
        [project + "/.lake/lean4checker/.lake/build/bin/lean4checker", "-v", module],
        [compiler, "-DwarningAsError=true", "-j1", work.removesuffix("/native-source") + "/native-ImportedAuditFuture.lean"],
    ]
    stage_names = ["native-build-OuterElevenTwoSevenFutureSupport", "native-replay-OuterElevenTwoSevenFutureSupport", "native-audit-ImportedAuditFuture.lean"]
    receipts = {}
    receipt_dir = OUT / "accepted-future-receipts"
    receipt_dir.mkdir(exist_ok=True)
    for stage, command in zip(stage_names, commands):
        expected = pin["stages"][stage]
        raw = checked_bytes(data[stage + ".json"], expected["receipt"], sha)
        log = checked_bytes(data[stage + ".log"], expected["log"], sha)
        checked_bytes(data[stage + ".started.json"], expected["started"], sha)
        record = json.loads(raw)
        assert record["command"] == command and record["cwd"] == work
        assert record["returncode"] == 0 and record["timeout"] is False
        assert record["LEAN_PATH"] == project + "/.lake/build/lib/lean"
        assert record["LEAN_SYSROOT"] == compiler.removesuffix("/bin/lean")
        assert record["LEAN_NUM_THREADS"] == "1" and record["effective_timeout_seconds"] == 1200
        assert record["log_sha256"] == sha(log)
        receipts[stage] = {"receipt_sha256": sha(raw), "log_sha256": sha(log),
                           "original_source_commit": pin["source_commit"], "fresh": False}
        for suffix in [".json", ".log", ".started.json"]:
            (receipt_dir / (stage + suffix)).write_bytes(data[stage + suffix])
    (receipt_dir / pin["audit_member"]).write_bytes(audit)
    obj = checked_bytes(data[pin["object_member"]], {"bytes": pin["object_bytes"], "sha256": pin["object_sha256"]}, sha)
    destination = LEAN / ".lake/build/lib/lean" / (stem + ".olean")
    assert not destination.exists()
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(obj)
    shutil.copy2(archive, OUT / "accepted-future-original.tar.gz")
    for name in ["native-module-results.json", "offline-verification.json", "official-checker-identity.json", "poststate-verify.json"]:
        (OUT / ("accepted-future-original-" + name)).write_bytes(data[name])
    retained = {**row, "fresh": False, "retained_evidence_commit": pin["commit"],
                "original_native_source_commit": pin["source_commit"],
                "original_native_stages": receipts}
    save("retained-future-intake.json", {"status": "passed", "module": module,
        "original_evidence_commit": pin["commit"], "original_run_id": pin["run_id"],
        "authenticated_payload_records": len(manifest), "row": retained,
        "fresh_native_commands": 0, "restored_target_products": 1,
        "original_failed_aggregate_preserved": True})
    check(LEAN, HERE, OUT, pin, sha)

def check(LEAN, HERE, OUT, pin, sha):
    path = OUT / "retained-future-intake.json"
    if not path.exists():
        return
    intake = json.loads(path.read_text())
    assert intake["status"] == "passed"
    module = pin["module"]
    stem = module.replace(".", "/")
    checked_bytes((LEAN / ".lake/build/lib/lean" / (stem + ".olean")).read_bytes(),
                  {"bytes": pin["object_bytes"], "sha256": pin["object_sha256"]}, sha)
    checked_bytes((HERE / (module.rsplit(".", 1)[-1] + ".lean.txt")).read_bytes(),
                  {"bytes": pin["source_bytes"], "sha256": pin["source_sha256"]}, sha)
    checked_bytes((OUT / "native-source" / (stem + ".lean")).read_bytes(),
                  {"bytes": pin["source_bytes"], "sha256": pin["source_sha256"]}, sha)
    for suffix in [".olean.hash", ".ilean", ".ilean.hash", ".trace"]:
        assert not (LEAN / ".lake/build/lib/lean" / (stem + suffix)).exists()
    for suffix in [".c", ".c.hash"]:
        assert not (LEAN / ".lake/build/ir" / (stem + suffix)).exists()

#!/usr/bin/env python3
"""Reuse genuine Scalar2 and Future2; only the original Physical1 remains pending."""
import json, pathlib, shutil, tempfile
from accepted_incoming import unpack, checked_bytes, accepted_row

CHECKER = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
CHECKER_EXE = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"

def checked_context(data, pin, sha):
    assert sha(data["native-module-results.json"]) == pin["results_sha256"]
    assert sha(data["offline-verification.json"]) == pin["report_sha256"]
    assert sha(data["poststate-verify.json"]) == pin["poststate_sha256"]
    rows = json.loads(data["native-module-results.json"])
    report = json.loads(data["offline-verification.json"])
    assert report["source_commit"] == pin["source_commit"] and report["module_results"] == rows
    assert report["status"] == "failed"
    assert report["dependency_compilations"] == report["dependency_replays"] == 0
    assert report["ledger_manually_changed"] is False
    assert report["active_source_integration"] is False and report["canonical_active_acceptance"] is False
    poststate = json.loads(data["poststate-verify.json"])
    assert poststate["status"] == "passed" and poststate["failures"] == []
    assert poststate["checker"]["head"] == CHECKER and poststate["checker"]["tracked_tree_clean"] is True
    identity = json.loads(data["official-checker-identity.json"])
    assert identity["source_commit"] == CHECKER and identity["executable_sha256"] == CHECKER_EXE
    assert identity["toolchain"] == "leanprover/lean4:v4.19.0"
    assert identity["fresh_clone"] is True and identity["tracked_tree_clean"] is True
    return rows, report

def checked_original_imports(data, ROOT, LEAN, OUT, sha):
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
    assert sha(ledger) == "c520ac047e286713fcc9860d5511c5f857c872b28598712c2f8e99ea21aa72aa"

def checked_target(data, row, target, source_commit, HERE, OUT, config, index, sha, receipts_name):
    module = target["module"]
    assert config["modules"][index] == module
    assert config["sources"][module]["source_sha256"] == target["source_sha256"]
    accepted_row(row, module, target)
    assert row["strict_build"] == row["same_object_official_replay"] == row["imported_type_axiom_audit"] == "passed"
    stem = module.replace(".", "/")
    source = checked_bytes(data[target["source_member"]],
                           {"bytes": target["source_bytes"], "sha256": target["source_sha256"]}, sha)
    assert source == (HERE / (module.rsplit(".", 1)[-1] + ".lean.txt")).read_bytes()
    assert source == (OUT / "native-source" / (stem + ".lean")).read_bytes()
    audit = checked_bytes(data[target["audit_member"]],
                          {"bytes": target["audit_bytes"], "sha256": target["audit_sha256"]}, sha)
    assert audit == (HERE / config["imported_audits"][index]["path"]).read_bytes()
    assert config["imported_audits"][index]["endpoints"] == target["endpoints"]
    obj = checked_bytes(data[target["object_member"]],
                        {"bytes": target["object_bytes"], "sha256": target["object_sha256"]}, sha)
    work = "/home/runner/work/_temp/r92-neighbor-fifth-support-evidence/native-source"
    project = "/home/runner/work/p196-algorithm/p196-algorithm/lean"
    compiler = "/home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean"
    commands = [
        [compiler, "-DwarningAsError=true", "-j1", "-o", project + "/.lake/build/lib/lean/" + stem + ".olean", work + "/" + stem + ".lean"],
        [project + "/.lake/lean4checker/.lake/build/bin/lean4checker", "-v", module],
        [compiler, "-DwarningAsError=true", "-j1", work.removesuffix("/native-source") + "/" + target["audit_member"]],
    ]
    suffix = module.rsplit(".", 1)[-1]
    stages = ["native-build-" + suffix, "native-replay-" + suffix,
              "native-audit-" + target["audit_member"].removeprefix("native-")]
    assert set(stages) == set(target["stages"])
    receipts = {}
    receipt_dir = OUT / receipts_name
    receipt_dir.mkdir(exist_ok=True)
    for stage, command in zip(stages, commands):
        expected = target["stages"][stage]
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
                           "original_source_commit": source_commit, "fresh": False}
        for extension in [".json", ".log", ".started.json"]:
            (receipt_dir / (stage + extension)).write_bytes(data[stage + extension])
    (receipt_dir / target["audit_member"]).write_bytes(audit)
    return obj, receipts

def restore(ROOT, LEAN, HERE, OUT, pin, future_pin, config, run, capture, sha, save):
    assert pin["schema"] == 1 and pin["ready"] is True
    assert future_pin["schema"] == 1 and future_pin["ready"] is True
    scalar = pin["scalar"]
    assert scalar["module"] == config["modules"][0] and future_pin["module"] == config["modules"][1]
    assert config["fresh_modules"] == [config["modules"][2]]
    run("retained-targets-fetch", ["git", "fetch", "--no-tags", "--depth=1", "origin", pin["commit"]], timeout=180)
    locator = pin["commit"] + ":" + pin["path"]
    blob = capture("retained-targets-blob", ["git", "rev-parse", locator]).decode().strip()
    assert blob == pin["git_blob_sha1"]
    archive = ROOT / pin["path"]
    checked_bytes(archive.read_bytes(), pin, sha)
    manifest, data = unpack(archive, "SHA256SUMS.json", pin, sha)
    rows, report = checked_context(data, pin, sha)
    assert set(rows) == set(config["modules"])
    assert report["failures"] == [config["modules"][2]]
    assert report["strict_build_count"] == report["fresh_official_replay_count"] == 1
    assert report["imported_type_axiom_audit_count"] == 2
    assert report["retained_strict_build_count"] == report["retained_official_replay_count"] == 1
    assert report["retained_imported_type_axiom_audit_count"] == 2
    assert report["completed_strict_build_count"] == report["completed_official_replay_count"] == 2
    assert report["completed_imported_type_axiom_audit_count"] == 4
    assert rows[scalar["module"]]["fresh"] is True
    checked_original_imports(data, ROOT, LEAN, OUT, sha)
    scalar_obj, scalar_stages = checked_target(data, rows[scalar["module"]], scalar, pin["source_commit"],
        HERE, OUT, config, 0, sha, "accepted-scalar-receipts")

    # The entire first capsule is already inside the latest preserved capsule.
    # Authenticate its original bytes and all 444 payloads without publishing a second duplicate archive.
    nested = checked_bytes(data[pin["future_original_capsule_member"]], future_pin, sha)
    with tempfile.TemporaryDirectory(prefix="r92-retained-future-", dir=OUT.parent) as scratch:
        nested_path = pathlib.Path(scratch) / "original.tar.gz"
        nested_path.write_bytes(nested)
        future_manifest, future_data = unpack(nested_path, "SHA256SUMS.json", future_pin, sha)
    future_rows, future_report = checked_context(future_data, future_pin, sha)
    assert set(future_rows) == set(config["modules"])
    assert future_report["failures"] == [config["modules"][0], config["modules"][2]]
    assert future_report["strict_build_count"] == future_report["fresh_official_replay_count"] == 1
    assert future_report["imported_type_axiom_audit_count"] == 2
    checked_original_imports(future_data, ROOT, LEAN, OUT, sha)
    future_obj, future_stages = checked_target(future_data, future_rows[future_pin["module"]], future_pin,
        future_pin["source_commit"], HERE, OUT, config, 1, sha, "accepted-future-receipts")
    for member in [future_pin["source_member"], future_pin["object_member"]]:
        assert data[member] == future_data[member]
    assert data["accepted-future-receipts/" + future_pin["audit_member"]] == future_data[future_pin["audit_member"]]
    for stage in future_pin["stages"]:
        for extension in [".json", ".log", ".started.json"]:
            assert data["accepted-future-receipts/" + stage + extension] == future_data[stage + extension]
    for name in ["native-module-results.json", "offline-verification.json", "official-checker-identity.json", "poststate-verify.json"]:
        assert data["accepted-future-original-" + name] == future_data[name]
        (OUT / ("accepted-future-original-" + name)).write_bytes(future_data[name])
        (OUT / ("accepted-targets-original-" + name)).write_bytes(data[name])

    expected_future = {**future_rows[future_pin["module"]], "fresh": False,
        "retained_evidence_commit": future_pin["commit"],
        "original_native_source_commit": future_pin["source_commit"], "original_native_stages": future_stages}
    assert rows[future_pin["module"]] == expected_future
    assert sha(data["retained-future-intake.json"]) == pin["retained_future_intake_sha256"]
    original_future_intake = json.loads(data["retained-future-intake.json"])
    assert original_future_intake["status"] == "passed" and original_future_intake["row"] == expected_future
    (OUT / "retained-future-intake.json").write_bytes(data["retained-future-intake.json"])
    retained_scalar = {**rows[scalar["module"]], "fresh": False,
        "retained_evidence_commit": pin["commit"], "original_native_source_commit": pin["source_commit"],
        "original_native_stages": scalar_stages}
    retained = {scalar["module"]: retained_scalar, future_pin["module"]: expected_future}
    for target, obj in [(scalar, scalar_obj), (future_pin, future_obj)]:
        destination = LEAN / ".lake/build/lib/lean" / (target["module"].replace(".", "/") + ".olean")
        assert not destination.exists()
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(obj)
    shutil.copy2(archive, OUT / "accepted-targets-original.tar.gz")
    save("retained-targets-intake.json", {"status": "passed", "modules": list(retained), "rows": retained,
        "original_evidence_commit": pin["commit"], "original_run_id": pin["run_id"],
        "authenticated_payload_records": len(manifest),
        "nested_future_original_evidence_commit": future_pin["commit"],
        "nested_future_authenticated_payload_records": len(future_manifest),
        "fresh_native_commands": 0, "restored_target_products": 2,
        "original_failed_aggregates_preserved": True})
    check(LEAN, HERE, OUT, pin, future_pin, sha)

def check(LEAN, HERE, OUT, pin, future_pin, sha):
    path = OUT / "retained-targets-intake.json"
    if not path.exists():
        return
    intake = json.loads(path.read_text())
    assert intake["status"] == "passed" and intake["restored_target_products"] == 2
    assert set(intake["rows"]) == {pin["scalar"]["module"], future_pin["module"]}
    for target in [pin["scalar"], future_pin]:
        module = target["module"]
        stem = module.replace(".", "/")
        checked_bytes((LEAN / ".lake/build/lib/lean" / (stem + ".olean")).read_bytes(),
                      {"bytes": target["object_bytes"], "sha256": target["object_sha256"]}, sha)
        checked_bytes((HERE / (module.rsplit(".", 1)[-1] + ".lean.txt")).read_bytes(),
                      {"bytes": target["source_bytes"], "sha256": target["source_sha256"]}, sha)
        checked_bytes((OUT / "native-source" / (stem + ".lean")).read_bytes(),
                      {"bytes": target["source_bytes"], "sha256": target["source_sha256"]}, sha)
        for suffix in [".olean.hash", ".ilean", ".ilean.hash", ".trace"]:
            assert not (LEAN / ".lake/build/lib/lean" / (stem + suffix)).exists()
        for suffix in [".c", ".c.hash"]:
            assert not (LEAN / ".lake/build/ir" / (stem + suffix)).exists()

#!/usr/bin/env python3
"""Authenticate existing receipt carriers and restore their exact import union."""
import json, pathlib, re, tarfile

PASS = "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CHECKER = "e11f65c651edd58d68ba260015d2bfde5102cd7f"

def checked_bytes(data, pin, sha):
    assert len(data) == pin["bytes"] and sha(data) == pin["sha256"]
    return data

def unpack(path, manifest_name, pin, sha, wrapped=False):
    with tarfile.open(path, "r:*") as archive:
        members = archive.getmembers()
        assert all(m.isfile() or (wrapped and m.isdir()) for m in members)
        files = [m for m in members if m.isfile()]
        assert len({m.name for m in files}) == len(files)
        named = {m.name: m for m in files}
        raw = archive.extractfile(named[manifest_name]).read()
        assert sha(raw) == pin["manifest_sha256"]
        manifest = json.loads(raw)
        records = manifest["files"] if wrapped else manifest
        assert len(records) == pin["payload_record_count"]
        assert set(named) == set(records) | {manifest_name}
        data = {manifest_name: raw}
        for name, expected in records.items():
            pure = pathlib.PurePosixPath(name)
            assert not pure.is_absolute() and ".." not in pure.parts and pure.as_posix() == name
            data[name] = checked_bytes(archive.extractfile(named[name]).read(), expected, sha)
    return manifest, data

def accepted_row(row, module, pin):
    assert row["module"] == module and row["status"] == PASS
    assert row["source_sha256"] == pin["source_sha256"]
    assert row["object_sha256"] == pin["object_sha256"] and row["object_bytes"] == pin["object_bytes"]
    assert row["endpoints"] == pin["endpoints"]
    assert set(row["axioms"]) == set(pin["endpoints"])
    assert all(set(a) <= ALLOWED for a in row["axioms"].values())

def restore(ROOT, LEAN, HERE, OUT, spec, run, capture, sha, save):
    assert spec["ready"] is True and spec["incoming"]["ready"] is True
    loaded, carrier_receipts = {}, {}
    for label, pin in spec["carriers"].items():
        assert re.fullmatch(r"[0-9a-f]{40}", pin["commit"])
        run("accepted-fetch-" + label, ["git", "fetch", "--no-tags", "--depth=1", "origin", pin["commit"]], timeout=180)
        locator = pin["commit"] + ":" + pin["path"]
        blob = capture("accepted-blob-" + label, ["git", "rev-parse", locator]).decode().strip()
        assert blob == pin["git_blob_sha1"]
        name = "accepted-carrier-" + label + ".tar.gz"
        run("accepted-copy-" + label, ["git", "show", locator], echo=False, timeout=180, output_name=name)
        capsule = OUT / name
        checked_bytes(capsule.read_bytes(), pin, sha)
        manifest, data = unpack(capsule, "SHA256SUMS.json", pin, sha)
        assert sha(data["acceptance.json"]) == pin["acceptance_sha256"]
        acceptance = json.loads(data["acceptance.json"])
        assert acceptance["status"] == "passed" and acceptance["failures"] == []
        assert acceptance["source_commit"] == pin["source_commit"]
        assert acceptance["verification_route"] == "offline-direct-native"
        assert acceptance["active_source_integration"] is False and acceptance["canonical_active_acceptance"] is False
        assert acceptance["dependency_compilations"] == acceptance["dependency_replays"] == 0
        assert acceptance["ledger_manually_changed"] is False
        assert acceptance["original_ledger_sha256"] == spec["ledger"]["sha256"]
        for field, value in pin["expected_counts"].items():
            assert acceptance[field] == value, (label, field)
        (OUT / ("accepted-" + label + "-acceptance.json")).write_bytes(data["acceptance.json"])
        loaded[label] = data
        carrier_receipts[label] = {"pin": pin, "validated_members": len(manifest),
                                   "acceptance_sha256": sha(data["acceptance.json"])}
    projection = json.loads(loaded["projection"]["acceptance.json"])
    assert projection["reused_import_keys"] == {m: p["key"] for m, p in spec["lake"].items()}
    physical = "P196.Actual196NongrowthAdjacency.OuterElevenTrace27FourthProjection"
    scalar = "P196.Actual196NongrowthAdjacency.OuterElevenTrace27FourthScalar"
    accepted_row(projection["module_results"][physical], physical, spec["bare"][physical])
    scalar_rows = json.loads(loaded["projection"]["accepted-scalar-native-module-results.json"])
    accepted_row(scalar_rows[scalar], scalar, spec["bare"][scalar])
    assert projection["retained_scalar_evidence_commit"] == "380647b9ea64119bc02b0b05fa365f00aeb8fc50"
    assert projection["original_build_replay_evidence_commit"] == "4657f3d21445f2c3abc5951595788d9bda2412a0"
    for module, pin in spec["bare"].items():
        if pin["carrier"] == "projection" and module != physical:
            assert projection["reused_bare_objects"][module] == pin["object_sha256"]
        if pin["carrier"] == "upper":
            accepted_row(json.loads(loaded["upper"]["acceptance.json"])["module_results"][module], module, pin)
    incoming = spec["incoming"]
    assert re.fullmatch(r"[0-9a-f]{40}", incoming["commit"])
    run("accepted-fetch-incoming", ["git", "fetch", "--no-tags", "--depth=1", "origin", incoming["commit"]], timeout=180)
    locator = incoming["commit"] + ":" + incoming["path"]
    tree = capture("accepted-incoming-tree-id", ["git", "rev-parse", locator]).decode().strip()
    assert tree == incoming["tree_sha1"]
    run("accepted-copy-incoming", ["git", "archive", "--format=tar", locator], echo=False,
        timeout=180, output_name="accepted-incoming-original.tar")
    publication, data = unpack(OUT / "accepted-incoming-original.tar", "publication-manifest.json",
                               incoming, sha, wrapped=True)
    assert publication["schema"] == "p196-r91-neighbor-ancestry-publication-v1"
    assert publication["status"] == publication["gate_status"] == "ONE_MODULE_FOUR_ENDPOINTS_PASS"
    assert publication["validation_errors"] == []
    assert publication["source_commit"] == incoming["source_commit"]
    assert publication["workflow_run"] == incoming["run_id"] and publication["workflow_attempt"] == 1
    assert publication["accepted_endpoints"] == incoming["endpoints"]
    assert len(publication["accepted_modules"]) == 1
    published = publication["accepted_modules"][0]
    module = incoming["module"]
    pin = spec["bare"][module]
    folder = "modules/00-OuterOne1715NeighborFifth"
    row_raw = data[folder + "/result.json"]
    row = json.loads(row_raw)
    accepted_row(row, module, pin)
    aggregate = json.loads(data["result.json"])
    assert aggregate["status"] == "ONE_MODULE_FOUR_ENDPOINTS_PASS"
    assert aggregate["source_commit"] == incoming["source_commit"] and int(aggregate["workflow_run"]) == incoming["run_id"]
    assert aggregate["native_processes"] == 3 and aggregate["dependency_compilations"] == aggregate["dependency_replays"] == 0
    assert aggregate["endpoints"] == incoming["endpoints"] and len(aggregate["accepted_modules"]) == 1
    assert row["source_commit"] == incoming["source_commit"] and int(row["workflow_run"]) == incoming["run_id"]
    assert row["explicit_type_examples"] == incoming["type_examples"] and row["full_type_examples"] == 4
    assert row["native_processes"] == 3 and row["dependency_compilations"] == row["dependency_replays"] == 0
    assert published["module"] == module and published["source_sha256"] == pin["source_sha256"]
    assert published["object_sha256"] == pin["object_sha256"] and published["result_sha256"] == sha(row_raw)
    assert published["endpoints"] == incoming["endpoints"] and published["explicit_type_examples"] == incoming["type_examples"]
    audit = data[folder + "/ImportedAudit.lean"]
    assert len(audit) == incoming["audit_bytes"] and sha(audit) == incoming["audit_sha256"] == row["audit_sha256"]
    control_raw = data["prepared-control.json"]
    control = json.loads(control_raw)
    assert control_raw == data["control.json"] and sha(control_raw) == row["control_sha256"]
    assert control["toolchain"] == "leanprover/lean4:v4.19.0" and control["checker_commit"] == CHECKER
    assert control["runtime"]["checker_sha256"] == "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
    assert control["runtime"]["lean_sha256"] == "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
    assert row["driver_sha256"] == sha(data["frozen-input/neighbor_gate.py"])
    assert len(control["modules"]) == 1
    target = control["modules"][0]
    assert target["module"] == module and target["source_sha256"] == pin["source_sha256"]
    assert target["source_bytes"] == pin["source_bytes"] and target["imports"] == incoming["imports"]
    assert target["audit_sha256"] == incoming["audit_sha256"] and target["audit_bytes"] == incoming["audit_bytes"]
    assert target["endpoints"] == incoming["endpoints"] and target["type_examples"] == incoming["type_examples"]
    assert json.loads(data[folder + "/evidence/control.json"]) == target
    reuse_raw = data[folder + "/evidence/dependency-reuse.json"]
    reuse = json.loads(reuse_raw)
    assert reuse["original_dependencies"] == control["dependencies"]
    assert reuse["dependency_compilations"] == reuse["dependency_replays"] == 0
    assert reuse["accepted_prior_targets"] == []
    assert len(row["records"]) == 3
    work = "/home/runner/work/_temp/r91-neighbor-run/work"
    native_source = work + "/" + module.replace(".", "/") + ".lean"
    native_object = native_source.removesuffix(".lean") + ".olean"
    native_audit = "/home/runner/work/_temp/r91-neighbor-run/" + folder + "/ImportedAudit.lean"
    compiler = "/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"
    checker = "/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"
    commands = [[compiler, "-DwarningAsError=true", "-j1", "-o", native_object, native_source],
                [checker, "-v", module], [compiler, "-DwarningAsError=true", "-j1", native_audit]]
    for stage, command, record in zip(["compile", "replay", "audit"], commands, row["records"]):
        assert json.loads(data[folder + "/evidence/" + stage + ".json"]) == record
        assert record["stage"] == stage and record["status"] == "PASS" and record["exit_code"] == 0
        assert record["command"] == command and record["cwd"] == record["LEAN_PATH"] == work
        assert record["LEAN_NUM_THREADS"] == "1"
        assert record["limits"] == {"memory_bytes": 8589934592, "cpu_seconds": 1200, "wall_seconds": 1200}
        assert record["source_sha256"] == pin["source_sha256"] and record["object_sha256"] == pin["object_sha256"]
        assert record["audit_source_sha256"] == incoming["audit_sha256"]
        assert record["dependency_reuse_sha256"] == sha(reuse_raw)
        assert record["log_sha256"] == sha(data[folder + "/evidence/" + stage + ".log"])
        if stage != "compile":
            assert record["input_object_sha256"] == pin["object_sha256"]
    for dependency, expected in control["dependencies"].items():
        actual = {**spec["lake"], **spec["bare"]}[dependency]
        for field in ["source_sha256", "object_sha256"]:
            assert expected[field] == actual[field], dependency
        if "trace_sha256" in expected:
            assert expected["trace_sha256"] == actual["trace_sha256"]
    for prior, pin in spec["bare"].items():
        if pin["carrier"] == "incoming" and prior != module:
            raw = data[pin["original_result_member"]]
            assert sha(raw) == pin["original_result_sha256"]
            accepted_row(json.loads(raw), prior, pin)
    (OUT / "accepted-incoming-result.json").write_bytes(row_raw)
    loaded["incoming"] = data
    carrier_receipts["incoming"] = {"pin": incoming, "validated_members": len(publication["files"]),
                                    "result_sha256": sha(row_raw)}
    restored, presence = {}, {}
    for module, pin in {**spec["lake"], **spec["bare"]}.items():
        raw = loaded[pin["carrier"]]
        stem = module.replace(".", "/")
        source = checked_bytes(raw[pin["source_member"]],
                               {"bytes": pin["source_bytes"], "sha256": pin["source_sha256"]}, sha)
        imports = re.findall(r"(?m)^import\s+(P196\.[A-Za-z_0-9.]*)\s*$", source.decode())
        assert set(imports) <= set(spec["lake"]) | set(spec["bare"]), (module, imports)
        destination = OUT / "accepted-sources" / (stem + ".lean")
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(source)
        active = LEAN / (stem + ".lean")
        presence[module] = active.exists()
        if active.exists():
            assert active.read_bytes() == source
        products = {"lean/.lake/build/lib/lean/" + stem + ".olean": pin["object_member"]}
        if module in spec["lake"]:
            for suffix in [".olean.hash", ".ilean", ".ilean.hash", ".trace"]:
                name = "lean/.lake/build/lib/lean/" + stem + suffix
                products[name] = "actual-files/" + name
            for suffix in [".c", ".c.hash"]:
                name = "lean/.lake/build/ir/" + stem + suffix
                products[name] = "actual-files/" + name
        for name, member in products.items():
            product = raw[member]
            expected = {"bytes": len(product), "sha256": sha(product)}
            target = ROOT / name
            assert not target.exists(), "No accepted import overwrite"
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(product)
            restored[name] = expected
        assert restored["lean/.lake/build/lib/lean/" + stem + ".olean"] == {
            "bytes": pin["object_bytes"], "sha256": pin["object_sha256"]}
    ledger_pin = spec["ledger"]
    ledger = checked_bytes(loaded[ledger_pin["carrier"]][ledger_pin["member"]], ledger_pin, sha)
    assert ledger == loaded["projection"]["actual-kernel-replay-ok.json"]
    assert ledger == loaded["upper"]["original-kernel-replay-ok.json"] == loaded["upper"]["actual-kernel-replay-ok.json"]
    ledger_path = LEAN / ".lake/kernel-replay-ok.json"
    assert not ledger_path.exists()
    ledger_path.write_bytes(ledger)
    (OUT / "original-kernel-replay-ok.json").write_bytes(ledger)
    intake = {"status": "passed", "intake_completed": True, "carriers": carrier_receipts,
              "restored_files": restored, "active_source_presence": presence,
              "original_ledger_sha256": sha(ledger), "ledger_manually_changed": False,
              "old_modules_built": [], "old_modules_replayed": [], "new_mathematical_credit": 0}
    save("import-intake.json", intake)
    return intake

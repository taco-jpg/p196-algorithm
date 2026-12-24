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

def validate(spec):
    assert spec["schema"] == 1 and spec["ready"] is True and spec["incoming"]["ready"] is True
    assert len(spec["lake"]) == 14 and len(spec["bare"]) == 10
    assert not set(spec["lake"]) & set(spec["bare"])
    assert sum(p["carrier"] == "incoming" for p in spec["bare"].values()) == 5
    assert sum(p["carrier"] == "existing-residual" for p in spec["bare"].values()) == 5
    for module, pin in {**spec["lake"], **spec["bare"]}.items():
        assert re.fullmatch(r"P196\.[A-Za-z_0-9.]+", module)
        assert not any(x in module for x in ["Trace27Fourth", "Trace2714", "TwoSevenEighteenFuture"])
        assert pin["carrier"] in {"incoming", "existing-residual"}
        for field in ["source_sha256", "object_sha256"]:
            assert re.fullmatch(r"[0-9a-f]{64}", pin[field])
        assert pin["source_bytes"] > 0 and pin["object_bytes"] > 0

def restore(ROOT, LEAN, HERE, OUT, spec, run, capture, sha, save):
    validate(spec)
    intake = json.loads((OUT / "import-intake.json").read_text())
    assert intake["status"] == "passed" and intake["extra_intake_completed"] is True
    assert len(intake["restored_files"]) == 103
    for module, pin in {**spec["lake"], **spec["bare"]}.items():
        if pin["carrier"] != "existing-residual":
            continue
        stem = module.replace(".", "/")
        checked_bytes((LEAN / ".lake/build/lib/lean" / (stem + ".olean")).read_bytes(),
                      {"bytes": pin["object_bytes"], "sha256": pin["object_sha256"]}, sha)
        if module in spec["lake"]:
            checked_bytes((LEAN / ".lake/build/lib/lean" / (stem + ".trace")).read_bytes(),
                          {"bytes": pin["trace_bytes"], "sha256": pin["trace_sha256"]}, sha)
    loaded, carrier_receipts = {}, {}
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
    restored = dict(intake["restored_files"])
    presence = {}
    added = {}
    for module, pin in spec["bare"].items():
        if pin["carrier"] != "incoming":
            continue
        raw = loaded["incoming"]
        stem = module.replace(".", "/")
        source = checked_bytes(raw[pin["source_member"]],
                               {"bytes": pin["source_bytes"], "sha256": pin["source_sha256"]}, sha)
        imports = re.findall(r"(?m)^import\s+(P196\.[A-Za-z_0-9.]*)\s*$", source.decode())
        assert set(imports) <= set(spec["lake"]) | set(spec["bare"]), (module, imports)
        destination = OUT / "accepted-incoming-sources" / (stem + ".lean")
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(source)
        active = LEAN / (stem + ".lean")
        presence[module] = active.exists()
        if active.exists():
            assert active.read_bytes() == source
        product = checked_bytes(raw[pin["object_member"]],
                                {"bytes": pin["object_bytes"], "sha256": pin["object_sha256"]}, sha)
        name = "lean/.lake/build/lib/lean/" + stem + ".olean"
        target = ROOT / name
        assert not target.exists() and name not in restored, "No accepted import overwrite"
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(product)
        added[name] = {"bytes": len(product), "sha256": sha(product)}
        restored[name] = added[name]
    assert len(added) == 5 and len(restored) == 108
    ledger = checked_bytes((LEAN / ".lake/kernel-replay-ok.json").read_bytes(), spec["ledger"], sha)
    assert ledger == (OUT / "original-kernel-replay-ok.json").read_bytes()
    intake.update(incoming_intake_completed=True, incoming_carriers=carrier_receipts,
                  incoming_active_source_presence=presence, restored_files=restored,
                  incoming_restored_files=added, accepted_import_modules=24,
                  genuine_lake_import_modules=14, genuine_bare_import_modules=10,
                  old_modules_built=[], old_modules_replayed=[], ledger_manually_changed=False)
    save("import-intake.json", intake)
    check(ROOT, LEAN, OUT, spec, sha)
    return intake

def check(ROOT, LEAN, OUT, spec, sha):
    path = OUT / "import-intake.json"
    if not path.exists():
        return
    intake = json.loads(path.read_text())
    if not intake.get("incoming_intake_completed"):
        return
    expected = (27, 111) if intake.get("neighbor_intake_completed") else (24, 108)
    assert (intake["accepted_import_modules"], len(intake["restored_files"])) == expected
    for module, pin in spec["bare"].items():
        if pin["carrier"] != "incoming":
            continue
        stem = module.replace(".", "/")
        source = checked_bytes((OUT / "accepted-incoming-sources" / (stem + ".lean")).read_bytes(),
                               {"bytes": pin["source_bytes"], "sha256": pin["source_sha256"]}, sha)
        active = LEAN / (stem + ".lean")
        assert active.exists() == intake["incoming_active_source_presence"][module]
        if active.exists():
            assert active.read_bytes() == source
        checked_bytes((LEAN / ".lake/build/lib/lean" / (stem + ".olean")).read_bytes(),
                      {"bytes": pin["object_bytes"], "sha256": pin["object_sha256"]}, sha)
        for suffix in [".olean.hash", ".ilean", ".ilean.hash", ".trace"]:
            assert not (LEAN / ".lake/build/lib/lean" / (stem + suffix)).exists()
        for suffix in [".c", ".c.hash"]:
            assert not (LEAN / ".lake/build/ir" / (stem + suffix)).exists()
    for name, pin in intake["restored_files"].items():
        checked_bytes((ROOT / name).read_bytes(), pin, sha)
    ledger = checked_bytes((LEAN / ".lake/kernel-replay-ok.json").read_bytes(), spec["ledger"], sha)
    assert ledger == (OUT / "original-kernel-replay-ok.json").read_bytes()

def observations(LEAN, OUT, spec, sha):
    observed = {}
    for module, pin in spec["bare"].items():
        if pin["carrier"] != "incoming":
            continue
        stem = module.replace(".", "/")
        source = OUT / "accepted-incoming-sources" / (stem + ".lean")
        obj = LEAN / ".lake/build/lib/lean" / (stem + ".olean")
        observed[module] = {"source_sha256": sha(source.read_bytes()) if source.exists() else None,
                            "object_sha256": sha(obj.read_bytes()) if obj.exists() else None}
    return observed

#!/usr/bin/env python3
"""Authenticate and reuse additional combined imports; never run an imported proof."""
import hashlib, json, pathlib, re, tarfile

LAKE_MODULES = {
    "P196.Actual196NongrowthAdjacency.OuterElevenHistory",
    "P196.Actual196NongrowthAdjacency.OuterElevenConsequence",
    "P196.Actual196NongrowthAdjacency.OuterElevenZeroThird",
    "P196.Actual196NongrowthAdjacency.OuterElevenZeroThirdProjection",
}
BARE_MODULES = {
    "P196.Actual196NongrowthAdjacency.OuterElevenSecondThree",
    "P196.Actual196NongrowthAdjacency.OuterElevenResidualComposition",
    "P196.Actual196NongrowthAdjacency.OuterElevenTrace27FourthScalar",
    "P196.Actual196NongrowthAdjacency.OuterElevenTrace27FourthProjection",
    "P196.Actual196NongrowthAdjacency.Incoming1711FourthLower",
    "P196.Actual196NongrowthAdjacency.OuterElevenZeroElevenScalar",
    "P196.Actual196NongrowthAdjacency.OuterElevenZeroElevenExclusion",
    "P196.Direct196Nongrowth.OuterOne17159Fifth",
    "P196.Direct196Nongrowth.Prefix10690Ancestry",
    "P196.Direct196Nongrowth.Prefix17159RemainingAncestry",
    "P196.Direct196Nongrowth.Prefix17159AfterFive",
    "P196.Direct196Nongrowth.OuterOneExtremal",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PASS = "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"

def sha(data):
    return hashlib.sha256(data).hexdigest()

def save(out, name, value):
    (out / name).write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")

def validate(spec):
    assert spec["schema"] == 1 and spec["ready"] is True, "Combined accepted inputs are not ready"
    assert set(spec["lake"]) == LAKE_MODULES and set(spec["bare"]) == BARE_MODULES
    assert len(LAKE_MODULES) == 4 and len(BARE_MODULES) == 12
    assert set(spec["capsules"]) == {"history", "outer11", "secondThree", "residual", "zero", "trace27", "zeroEleven"}
    assert set(spec["publications"]) == {"afterFive", "extremal"}
    selected = []
    for tag, pin in spec["capsules"].items():
        for field in ["commit", "git_blob_sha1", "source_commit"]:
            assert isinstance(pin[field], str) and re.fullmatch(r"[0-9a-f]{40}", pin[field]), (tag, field)
        for field in ["sha256", "manifest_sha256", "acceptance_sha256"]:
            assert isinstance(pin[field], str) and re.fullmatch(r"[0-9a-f]{64}", pin[field]), (tag, field)
        path = pathlib.PurePosixPath(pin["path"])
        assert not path.is_absolute() and ".." not in path.parts and path.as_posix() == pin["path"]
        assert isinstance(pin["bytes"], int) and pin["bytes"] > 0
        assert isinstance(pin["payload_record_count"], int) and pin["payload_record_count"] > 0
        assert pin["selected_modules"]
        assert pin["verification_kind"] in {"canonical", "offline-direct-native", "audit-completed-trace27", "audit-completed-cohort"}
        assert pin["expected_build_count"] == pin["expected_replay_count"] >= 0
        assert pin["expected_endpoint_count"] > 0
        if pin["expected_build_count"] == 0:
            assert pin["verification_kind"].startswith("audit-completed-")
        selected.extend(pin["selected_modules"])
    assert len(selected) == 11 and len(set(selected)) == 11
    for tag, pin in spec["publications"].items():
        assert re.fullmatch(r"[0-9a-f]{40}", pin["commit"])
        assert re.fullmatch(r"[0-9a-f]{64}", pin["manifest_sha256"])
        assert re.fullmatch(r"[0-9a-f]{64}", pin["result_sha256"])
        root = pathlib.PurePosixPath(pin["root"])
        assert not root.is_absolute() and ".." not in root.parts
        assert pin["manifest_bytes"] > 0 and pin["payload_record_count"] > 0
        selected.extend(pin["selected_modules"])
    assert len(selected) == 16 and len(set(selected)) == 16
    assert set(selected) == LAKE_MODULES | BARE_MODULES
    for module, pin in {**spec["lake"], **spec["bare"]}.items():
        assert re.fullmatch(r"[0-9a-f]{64}", pin["source_sha256"])
        if "capsule" in pin:
            assert module in spec["capsules"][pin["capsule"]]["selected_modules"]
        else:
            assert module in spec["publications"][pin["publication"]]["selected_modules"]
        field = "key" if module in spec["lake"] else "object_sha256"
        assert isinstance(pin[field], str) and re.fullmatch(r"[0-9a-f]{64}", pin[field]), module
    assert spec["lake"]["P196.Actual196NongrowthAdjacency.OuterElevenHistory"]["capsule"] == "history"

def canonical_receipt(prior, report, builds, endpoints):
    assert prior["status"] == report["status"] == "passed" and report["errors"] == []
    assert prior["source_commit"] == report["source_commit"]
    assert report["phases"]["rules"]["status"] == "passed"
    assert report["phases"]["rules"]["errors"] == []
    build = report["phases"]["build"]
    assert build["status"] == "passed" and build["returncode"] == 0
    assert build["selected_module_count"] == builds
    replay = report["phases"]["kernel_replay"]
    assert replay["status"] == "passed" and replay["errors"] == []
    assert replay["module_count"] == replay["requested_replay_count"] == builds
    assert replay["incomplete_count"] == replay["accepted_unchanged_count"] == 0
    audit = report["phases"]["axioms"]
    assert audit["status"] == "passed" and audit["errors"] == []
    assert audit["endpoint_entries_checked"] == endpoints == len(prior["endpoints"])
    assert set(prior["axioms"]) == set(prior["endpoints"])
    assert all(set(a) <= ALLOWED for a in prior["axioms"].values())

def read_capsule(root, out, tag, pin, capture):
    path = root / pin["path"]
    blob = capture("combined-" + tag + "-capsule-blob",
        ["git", "rev-parse", "HEAD:" + pin["path"]]).decode().strip()
    assert blob == pin["git_blob_sha1"], tag
    payload = path.read_bytes()
    assert len(payload) == pin["bytes"] and sha(payload) == pin["sha256"], tag
    with tarfile.open(path, "r:gz") as archive:
        members = archive.getmembers()
        assert all(m.isfile() for m in members)
        assert len({m.name for m in members}) == len(members)
        named = {m.name: m for m in members}
        manifest_raw = archive.extractfile(named["SHA256SUMS.json"]).read()
        assert sha(manifest_raw) == pin["manifest_sha256"], tag
        records = json.loads(manifest_raw)
        assert len(records) == pin["payload_record_count"]
        assert set(named) == set(records) | {"SHA256SUMS.json"}
        original = {}
        for name, record in records.items():
            p = pathlib.PurePosixPath(name)
            assert not p.is_absolute() and ".." not in p.parts
            data = archive.extractfile(named[name]).read()
            assert len(data) == record["bytes"] and sha(data) == record["sha256"], name
            original[name] = data
    assert sha(original["acceptance.json"]) == pin["acceptance_sha256"]
    prior = json.loads(original["acceptance.json"])
    assert prior["status"] == "passed" and prior["source_commit"] == pin["source_commit"]
    identity = json.loads(original[pin.get("identity_member", "official-checker-identity.json")])
    assert identity["source_commit"] == "e11f65c651edd58d68ba260015d2bfde5102cd7f"
    assert identity["fresh_clone"] is True and identity["tracked_tree_clean"] is True
    assert json.loads(original["poststate-verify.json"])["status"] == "passed"
    if pin["verification_kind"] != "canonical":
        assert prior["verification_route"] == "offline-direct-native"
        assert prior["active_source_integration"] is False
        assert prior["canonical_active_acceptance"] is False
        assert prior["strict_build_count"] == pin["expected_build_count"]
        assert prior["fresh_official_replay_count"] == pin["expected_replay_count"]
        assert prior["imported_type_axiom_audit_count"] == pin["expected_endpoint_count"]
        assert prior["failures"] == []
        assert prior["dependency_compilations"] == prior["dependency_replays"] == 0
        assert prior["ledger_manually_changed"] is False
        if pin["verification_kind"] == "audit-completed-trace27":
            assert prior["reused_target_strict_build_count"] == prior["reused_target_official_replay_count"] == 1
            assert prior["official_checker_rebuilt"] is False
            assert prior["original_build_replay_evidence_commit"] == "4657f3d21445f2c3abc5951595788d9bda2412a0"
            assert prior["retained_scalar_evidence_commit"] == "380647b9ea64119bc02b0b05fa365f00aeb8fc50"
            assert prior["retained_scalar_fresh_builds"] == prior["retained_scalar_fresh_replays"] == prior["retained_scalar_fresh_audits"] == 0
        if pin["verification_kind"] == "audit-completed-cohort":
            assert prior["completed_cohort_modules"] == pin["selected_modules"]
            assert prior["completed_cohort_strict_build_count"] == prior["completed_cohort_official_replay_count"] == 3
            assert prior["completed_cohort_imported_type_axiom_audit_count"] == 6
            assert prior["original_build_replay_evidence_commit"] == pin["original_evidence_commit"]
            assert prior["retained_completed_endpoint_count"] == 5
            assert prior["retained_completed_fresh_builds"] == prior["retained_completed_fresh_replays"] == prior["retained_completed_fresh_audits"] == 0
            assert prior["official_checker_rebuilt"] is False
            assert prior["completed_cohort_module_results"] == json.loads(original["cohort-module-results.json"])
    else:
        report = json.loads(original["verification.json"])
        canonical_receipt(prior, report, pin["expected_build_count"], pin["expected_endpoint_count"])
        assert report["phases"]["kernel_replay"]["accepted_module_keys"] == prior["target_keys"]
        assert len(prior["target_keys"]) == pin["expected_replay_count"]
    receipt_dir = out / "accepted-combined-receipts" / tag
    receipt_dir.mkdir(parents=True, exist_ok=True)
    explicit = {"acceptance.json", "verification.json", "offline-verification.json",
                "native-module-results.json", "official-checker-identity.json",
                "poststate-verify.json", "import-intake.json"}
    for name, data in original.items():
        if (name in explicit or (name.startswith(("accepted-physical-", "accepted-scalar-", "accepted-cohort-")) and not name.endswith(".tar.gz")) or name == "cohort-module-results.json" or ("/" not in name and name.startswith(
                ("native-build-", "native-replay-", "native-audit-", "native-ImportedAudit", "target-build",
                 "target-imported-type-audit", "canonical-verifier")))):
            destination = receipt_dir / name
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(data)
    (out / ("accepted-combined-" + tag + "-SHA256SUMS.json")).write_bytes(manifest_raw)
    return original, prior, records

def check_native_stages(original, module, pin, row):
    origins = pin["stage_origins"]
    assert len(origins) == 3
    for index, origin in enumerate(origins):
        name = origin["prefix"] + origin["name"]
        receipt = json.loads(original[name + ".json"])
        log = original[name + ".log"]
        assert receipt["returncode"] == 0 and receipt["timeout"] is False, name
        assert receipt["log_sha256"] == sha(log), name
        assert receipt["LEAN_NUM_THREADS"] == "1"
        command = receipt["command"]
        if index == 0:
            assert command[1:4] == ["-DwarningAsError=true", "-j1", "-o"]
            assert command[-2].endswith(module.replace(".", "/") + ".olean")
            assert command[-1].endswith(module.replace(".", "/") + ".lean")
        elif index == 1:
            assert command[-2:] == ["-v", module]
        else:
            assert command[1:3] == ["-DwarningAsError=true", "-j1"]
            raw = log.decode()
            rows = [(n, re.findall(r"[A-Za-z_][A-Za-z_0-9.]*", axioms))
                for n, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", raw)]
            rows += [(n, []) for n in re.findall(r"'([^']+)' does not depend on any axioms", raw)]
            assert len(rows) == len(pin["endpoints"]) and dict(rows) == row["axioms"]

def read_publication(root, out, tag, pin, capture):
    capture("combined-" + tag + "-publication-fetch",
        ["git", "fetch", "--no-tags", "--depth=1", "origin", pin["commit"]], timeout=180)
    path = out / ("accepted-combined-" + tag + "-original.tar")
    capture("combined-" + tag + "-publication-archive",
        ["git", "archive", "--format=tar", "--output=" + str(path), pin["commit"], pin["root"]], timeout=180)
    with tarfile.open(path, "r:") as archive:
        members = archive.getmembers()
        assert all(m.isfile() or m.isdir() for m in members)
        files = [m for m in members if m.isfile()]
        assert len({m.name for m in files}) == len(files)
        named = {m.name: m for m in files}
        prefix = pin["root"] + "/"
        manifest_raw = archive.extractfile(named[prefix + "publication-manifest.json"]).read()
        assert len(manifest_raw) == pin["manifest_bytes"] and sha(manifest_raw) == pin["manifest_sha256"]
        publication = json.loads(manifest_raw)
        records = publication["files"]
        assert len(records) == pin["payload_record_count"]
        assert set(named) == {prefix + p for p in records} | {prefix + "publication-manifest.json"}
        original = {}
        for name, record in records.items():
            p = pathlib.PurePosixPath(name)
            assert not p.is_absolute() and ".." not in p.parts and p.as_posix() == name
            data = archive.extractfile(named[prefix + name]).read()
            assert len(data) == record["bytes"] and sha(data) == record["sha256"], name
            original[name] = data
    assert sha(original["result.json"]) == pin["result_sha256"]
    result = json.loads(original["result.json"])
    assert result["status"] == publication["status"] == pin["result_status"]
    assert result["dependency_compilations"] == result["dependency_replays"] == 0
    control = json.loads(original["prepared-control.json"])
    assert control["toolchain"] == "leanprover/lean4:v4.19.0"
    assert control["checker_commit"] == "e11f65c651edd58d68ba260015d2bfde5102cd7f"
    assert control["dependency_compilations"] == control["dependency_replays"] == 0
    return original, result, records

def check_publication_row(original, module, pin):
    row = json.loads(original[pin["result_member"]])
    assert row["status"] == PASS and row["module"] == module
    assert row["source_sha256"] == pin["source_sha256"]
    assert row["object_sha256"] == pin["object_sha256"] and row["object_bytes"] == pin["object_bytes"]
    assert row["endpoints"] == pin["endpoints"]
    assert row["dependency_compilations"] == row["dependency_replays"] == 0
    assert row["full_type_examples"] == len(pin["endpoints"])
    assert set(row["axioms"]) == set(pin["endpoints"])
    assert all(set(a) <= ALLOWED for a in row["axioms"].values())
    assert sha(original[pin["audit_member"]]) == pin["audit_sha256"]
    assert row.get("audit_sha256", row.get("imported_audit_sha256")) == pin["audit_sha256"]
    assert [r["stage"] for r in row["records"]] == ["compile", "replay", "audit"]
    for record in row["records"]:
        stage = record["stage"]
        original_record = json.loads(original[pin["stages_prefix"] + stage + ".json"])
        assert original_record == record
        assert record["exit_code"] == 0 and record["status"] == "PASS"
        assert record["source_sha256"] == pin["source_sha256"]
        assert record["object_sha256"] == pin["object_sha256"]
        assert record["object_bytes"] == pin["object_bytes"]
        assert record["audit_source_sha256"] == pin["audit_sha256"]
        assert record["LEAN_NUM_THREADS"] == "1"
        log = original[pin["stages_prefix"] + stage + ".log"]
        assert sha(log) == record["log_sha256"]
        command = record["command"]
        if stage == "compile":
            assert command[1:4] == ["-DwarningAsError=true", "-j1", "-o"]
            assert command[-2].endswith(module.replace(".", "/") + ".olean")
            assert command[-1].endswith(module.replace(".", "/") + ".lean")
        elif stage == "replay":
            assert command[-2:] == ["-v", module]
            assert record["input_object_sha256"] == pin["object_sha256"]
        else:
            assert command[1:3] == ["-DwarningAsError=true", "-j1"]
            assert record["input_object_sha256"] == pin["object_sha256"]
            raw = log.decode()
            rows = [(n, re.findall(r"[A-Za-z_][A-Za-z_0-9.]*", axioms))
                for n, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", raw)]
            rows += [(n, []) for n in re.findall(r"'([^']+)' does not depend on any axioms", raw)]
            assert len(rows) == len(pin["endpoints"]) and dict(rows) == row["axioms"]
    source = original[pin["source_member"]]
    assert len(source) == pin["source_bytes"] and sha(source) == pin["source_sha256"]
    assert re.findall(r"(?m)^import\s+([A-Za-z_][A-Za-z_0-9.]*)\s*$", source.decode()) == pin["source_imports"]
    return row

def restore(root, lean, out, spec, key, capture):
    validate(spec)
    intake_path = out / "import-intake.json"
    intake = json.loads(intake_path.read_text())
    assert intake["status"] == "passed" and intake["bare_intake_completed"] is True
    assert not intake.get("combined_intake_completed", False)
    restored = dict(intake["restored_files"])
    expected_base = len(restored)
    assert expected_base == 102
    assert intake["extra_intake_completed"] is True
    observations = {}
    capsule_records = {}
    for tag in ["history", "outer11", "secondThree", "residual", "zero", "trace27", "zeroEleven"]:
        carrier = spec["capsules"][tag]
        original, prior, records = read_capsule(root, out, tag, carrier, capture)
        for module in carrier["selected_modules"]:
            is_lake = module in spec["lake"]
            pin = spec["lake"][module] if is_lake else spec["bare"][module]
            stem = module.replace(".", "/")
            source_member = pin.get("source_member", "actual-files/lean/" + stem + ".lean")
            source = original[source_member]
            assert sha(source) == pin["source_sha256"], module
            source_copy = out / "accepted-combined-sources" / (stem + ".lean")
            source_copy.parent.mkdir(parents=True, exist_ok=True)
            source_copy.write_bytes(source)
            active = lean / (stem + ".lean")
            present = active.exists()
            if present:
                assert active.read_bytes() == source, module
            observations[module] = {"active_source_present": present,
                                    "source_sha256": pin["source_sha256"]}
            obj_rel = "lean/.lake/build/lib/lean/" + stem + ".olean"
            if is_lake:
                assert prior["target_keys"][module] == pin["key"]
                assert prior["source_modules_sha256"][module] == pin["source_sha256"]
                report = json.loads(original["verification.json"])
                assert report["source_modules_sha256"][module] == pin["source_sha256"]
                paths = ["lean/.lake/build/lib/lean/" + stem + ext
                         for ext in [".ilean", ".ilean.hash", ".olean", ".olean.hash", ".trace"]]
                paths += ["lean/.lake/build/ir/" + stem + ext for ext in [".c", ".c.hash"]]
                assert len(paths) == 7
            else:
                if "result_member" in pin:
                    row = json.loads(original[pin["result_member"]])[module]
                else:
                    row = prior["module_results"][module]
                assert row["status"] == PASS and row["source_sha256"] == pin["source_sha256"]
                assert row["object_sha256"] == pin["object_sha256"]
                assert row["object_bytes"] == pin["object_bytes"]
                assert row["endpoints"] == pin["endpoints"]
                assert row["strict_build"] == row["same_object_official_replay"] == row["imported_type_axiom_audit"] == "passed"
                assert set(row["axioms"]) == set(pin["endpoints"])
                assert all(set(a) <= ALLOWED for a in row["axioms"].values())
                check_native_stages(original, module, pin, row)
                paths = [obj_rel]
            for name in paths:
                data = original["actual-files/" + name]
                destination = root / name
                assert not destination.exists(), "No dependency overwrite: " + name
                destination.parent.mkdir(parents=True, exist_ok=True)
                destination.write_bytes(data)
                restored[name] = {"bytes": len(data), "sha256": sha(data)}
            if is_lake:
                assert key(module) == pin["key"], module
                observations[module]["key"] = pin["key"]
            else:
                obj = (root / obj_rel).read_bytes()
                assert len(obj) == pin["object_bytes"] and sha(obj) == pin["object_sha256"]
                for ext in [".trace", ".olean.hash", ".ilean", ".ilean.hash"]:
                    assert not (lean / ".lake/build/lib/lean" / (stem + ext)).exists()
                for ext in [".c", ".c.hash"]:
                    assert not (lean / ".lake/build/ir" / (stem + ext)).exists()
                observations[module]["object_sha256"] = pin["object_sha256"]
        capsule_records[tag] = {"commit": carrier["commit"], "git_blob_sha1": carrier["git_blob_sha1"],
            "sha256": carrier["sha256"], "manifest_sha256": carrier["manifest_sha256"],
            "validated_members": len(records), "selected_modules": carrier["selected_modules"]}
        save(out, "combined-intake-progress.json", {"status": "in_progress",
            "capsules": capsule_records, "observed_modules": observations, "restored_files": restored})
    publication_records = {}
    for tag, carrier in spec["publications"].items():
        original, prior, records = read_publication(root, out, tag, carrier, capture)
        for module in carrier["selected_modules"]:
            pin = spec["bare"][module]
            row = check_publication_row(original, module, pin)
            stem = module.replace(".", "/")
            source, obj = original[pin["source_member"]], original[pin["object_member"]]
            assert sha(source) == pin["source_sha256"]
            assert len(obj) == pin["object_bytes"] and sha(obj) == pin["object_sha256"]
            copied = out / "accepted-combined-sources" / (stem + ".lean")
            copied.parent.mkdir(parents=True, exist_ok=True)
            copied.write_bytes(source)
            active = lean / (stem + ".lean")
            present = active.exists()
            if present:
                assert active.read_bytes() == source
            obj_rel = "lean/.lake/build/lib/lean/" + stem + ".olean"
            destination = root / obj_rel
            assert not destination.exists(), "No accepted dependency overwrite"
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(obj)
            restored[obj_rel] = {"bytes": len(obj), "sha256": sha(obj)}
            for ext in [".trace", ".olean.hash", ".ilean", ".ilean.hash"]:
                assert not (lean / ".lake/build/lib/lean" / (stem + ext)).exists()
            for ext in [".c", ".c.hash"]:
                assert not (lean / ".lake/build/ir" / (stem + ext)).exists()
            observations[module] = {"active_source_present": present,
                "source_sha256": pin["source_sha256"], "object_sha256": pin["object_sha256"]}
        publication_records[tag] = {"commit": carrier["commit"], "root": carrier["root"],
            "manifest_sha256": carrier["manifest_sha256"], "result_sha256": carrier["result_sha256"],
            "validated_members": len(records), "selected_modules": carrier["selected_modules"]}
        save(out, "combined-intake-progress.json", {"status": "in_progress",
            "capsules": capsule_records, "publications": publication_records,
            "observed_modules": observations, "restored_files": restored})
    assert len(restored) == 142 and len(observations) == 16
    intake.update(combined_intake_completed=True, combined_capsules=capsule_records, combined_publications=publication_records,
        combined_module_observations=observations, restored_files=restored,
        total_import_module_count=34, lake_import_module_count=18, bare_import_module_count=16,
        old_modules_built=[], old_modules_replayed=[], ledger_manually_changed=False)
    save(out, "import-intake.json", intake)
    save(out, "combined-intake-progress.json", {"status": "passed", "capsules": capsule_records, "publications": publication_records,
        "observed_modules": observations, "restored_files": restored})
    check(root, lean, out, spec, key)

def check(root, lean, out, spec, key):
    intake = json.loads((out / "import-intake.json").read_text())
    if not intake.get("combined_intake_completed"):
        return
    for module, pin in {**spec["lake"], **spec["bare"]}.items():
        stem = module.replace(".", "/")
        copied = out / "accepted-combined-sources" / (stem + ".lean")
        assert sha(copied.read_bytes()) == pin["source_sha256"], module
        active = lean / (stem + ".lean")
        assert active.exists() == intake["combined_module_observations"][module]["active_source_present"]
        if active.exists():
            assert sha(active.read_bytes()) == pin["source_sha256"], module
        if module in spec["lake"]:
            assert key(module) == pin["key"], module
        else:
            obj = lean / ".lake/build/lib/lean" / (stem + ".olean")
            assert sha(obj.read_bytes()) == pin["object_sha256"], module
            assert not obj.with_suffix(".trace").exists()
    for name, expected in intake["restored_files"].items():
        data = (root / name).read_bytes()
        assert len(data) == expected["bytes"] and sha(data) == expected["sha256"], name

def observations(lean, out, spec, key):
    result = {}
    for module, pin in {**spec["lake"], **spec["bare"]}.items():
        stem = module.replace(".", "/")
        copied = out / "accepted-combined-sources" / (stem + ".lean")
        row = {"source_sha256": sha(copied.read_bytes()) if copied.exists() else None}
        if module in spec["lake"]:
            row["key"] = key(module)
        else:
            obj = lean / ".lake/build/lib/lean" / (stem + ".olean")
            row["object_sha256"] = sha(obj.read_bytes()) if obj.exists() else None
        result[module] = row
    return result

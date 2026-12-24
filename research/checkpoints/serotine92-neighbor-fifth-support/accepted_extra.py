#!/usr/bin/env python3
"""Authenticate and reuse extra accepted objects; never run an imported proof."""
import hashlib, json, pathlib, re, tarfile

LAKE_MODULES = {
    "P196.Actual196NongrowthAdjacency.Incoming1000Prefix",
    "P196.Actual196NongrowthAdjacency.Profiles",
    "P196.Drafts.Agent3TwoHistory.WordBridge",
    "P196.Drafts.Agent3PrefixContraction.PathCounts",
    "P196.Drafts.Agent3TwoHistory.InverseFibers",
    "P196.Actual196NongrowthAdjacency.Basic",
    "P196.Actual196NongrowthAdjacency.SuccessorPrefix1716",
    "P196.Actual196NongrowthAdjacency.OuterElevenForwardPrefix",
}
BARE_MODULES = {"P196.Actual196NongrowthAdjacency.OuterElevenTrace36",
                "P196.Actual196NongrowthAdjacency.OuterElevenResidualComposition"}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PASS = "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"

def sha(data):
    return hashlib.sha256(data).hexdigest()

def save(out, name, value):
    (out / name).write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")

def validate(spec):
    assert spec["schema"] == 1 and spec["ready"] is True, "Extra accepted inputs are not ready"
    assert set(spec["lake"]) == LAKE_MODULES and set(spec["bare"]) == BARE_MODULES
    assert set(spec["capsules"]) == {"trace36", "successor1716", "forward", "residual"}
    selected = []
    for tag, pin in spec["capsules"].items():
        for field in ["commit", "git_blob_sha1", "source_commit"]:
            assert isinstance(pin[field], str) and re.fullmatch(r"[0-9a-f]{40}", pin[field]), (tag, field)
        for field in ["sha256", "manifest_sha256", "acceptance_sha256"]:
            assert isinstance(pin[field], str) and re.fullmatch(r"[0-9a-f]{64}", pin[field]), (tag, field)
        path = pathlib.PurePosixPath(pin["path"])
        assert not path.is_absolute() and ".." not in path.parts
        assert isinstance(pin["bytes"], int) and pin["bytes"] > 0
        assert isinstance(pin["payload_record_count"], int) and pin["payload_record_count"] > 0
        assert pin["selected_modules"]
        selected.extend(pin["selected_modules"])
    assert len(selected) == 10 and len(set(selected)) == 10
    assert set(selected) == LAKE_MODULES | BARE_MODULES
    for module, pin in {**spec["lake"], **spec["bare"]}.items():
        assert re.fullmatch(r"[0-9a-f]{64}", pin["source_sha256"])
        assert module in spec["capsules"][pin["capsule"]]["selected_modules"]
        field = "key" if module in spec["lake"] else "object_sha256"
        assert isinstance(pin[field], str) and re.fullmatch(r"[0-9a-f]{64}", pin[field]), module
    assert spec["lake"]["P196.Actual196NongrowthAdjacency.OuterElevenForwardPrefix"]["capsule"] == "forward"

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
    blob = capture("extra-" + tag + "-capsule-blob",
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
    identity = json.loads(original["official-checker-identity.json"])
    assert identity["source_commit"] == "e11f65c651edd58d68ba260015d2bfde5102cd7f"
    assert identity["fresh_clone"] is True and identity["tracked_tree_clean"] is True
    assert json.loads(original["poststate-verify.json"])["status"] == "passed"
    if tag == "trace36":
        assert prior["verification_route"] == "offline-direct-native"
        assert prior["active_source_integration"] is False
        assert prior["canonical_active_acceptance"] is False
        assert prior["strict_build_count"] == prior["fresh_official_replay_count"] == 2
        assert prior["imported_type_axiom_audit_count"] == 4 and prior["failures"] == []
        assert prior["dependency_compilations"] == prior["dependency_replays"] == 0
        assert prior["ledger_manually_changed"] is False
    elif tag == "residual":
        assert prior["verification_route"] == "offline-direct-native"
        assert prior["active_source_integration"] is False
        assert prior["canonical_active_acceptance"] is False
        assert prior["strict_build_count"] == prior["fresh_official_replay_count"] == 1
        assert prior["imported_type_axiom_audit_count"] == 2 and prior["failures"] == []
        assert prior["dependency_compilations"] == prior["dependency_replays"] == 0
        assert prior["ledger_manually_changed"] is False
        assert prior["original_ledger_sha256"] == "c520ac047e286713fcc9860d5511c5f857c872b28598712c2f8e99ea21aa72aa"
        report = json.loads(original["verification.json"])
        assert report["status"] == "passed" and report["errors"] == []
        assert report["source_commit"] == prior["source_commit"]
        assert report["requested_build_modules"] == report["requested_audit_projects"] == []
        assert report["phases"]["rules"]["status"] == "passed"
        assert report["phases"]["rules"]["errors"] == []
        assert report["phases"]["build"]["selected_module_count"] == 0
        assert report["phases"]["kernel_replay"]["module_count"] == 0
        assert report["phases"]["kernel_replay"]["requested_replay_count"] == 0
        assert report["phases"]["axioms"]["endpoint_entries_checked"] == 0
        native = json.loads(original["offline-verification.json"])
        for field in ["status", "source_commit", "module_results", "strict_build_count",
                      "fresh_official_replay_count", "imported_type_axiom_audit_count",
                      "dependency_compilations", "dependency_replays", "failures"]:
            assert native[field] == prior[field], field
        assert set(prior["module_results"]) == set(pin["selected_modules"])
    elif tag == "successor1716":
        canonical_receipt(prior, json.loads(original["verification.json"]), 1, 4)
    else:
        report = json.loads(original["verification.json"])
        canonical_receipt(prior, report, 2, 7)
        assert prior["old_modules_built"] == prior["old_modules_replayed"] == []
        assert prior["ledger_manually_changed"] is False
        assert report["phases"]["kernel_replay"]["accepted_module_keys"] == prior["target_keys"]
        assert set(prior["target_keys"]) == {
            "P196.Actual196NongrowthAdjacency.OuterElevenHistory",
            "P196.Actual196NongrowthAdjacency.OuterElevenForwardPrefix"}
    receipt_dir = out / "accepted-extra-receipts" / tag
    receipt_dir.mkdir(parents=True, exist_ok=True)
    explicit = {"acceptance.json", "verification.json", "offline-verification.json",
                "native-module-results.json", "official-checker-identity.json",
                "poststate-verify.json", "import-intake.json"}
    for name, data in original.items():
        if name in explicit or ("/" not in name and name.startswith(
                ("native-build-", "native-replay-", "native-audit-", "target-build",
                 "target-imported-type-audit", "canonical-verifier"))):
            (receipt_dir / name).write_bytes(data)
    (out / ("accepted-extra-" + tag + "-SHA256SUMS.json")).write_bytes(manifest_raw)
    return original, prior, records

def restore(root, lean, out, spec, key, capture):
    validate(spec)
    intake_path = out / "import-intake.json"
    intake = json.loads(intake_path.read_text())
    assert intake["status"] == "passed" and intake["bare_intake_completed"] is True
    assert not intake.get("extra_intake_completed", False)
    restored = dict(intake["restored_files"])
    expected_base = len(restored)
    assert expected_base == 45
    observations = {}
    capsule_records = {}
    for tag in ["trace36", "successor1716", "forward", "residual"]:
        carrier = spec["capsules"][tag]
        original, prior, records = read_capsule(root, out, tag, carrier, capture)
        for module in carrier["selected_modules"]:
            is_lake = module in spec["lake"]
            pin = spec["lake"][module] if is_lake else spec["bare"][module]
            stem = module.replace(".", "/")
            source_member = pin.get("source_member", "actual-files/lean/" + stem + ".lean")
            source = original[source_member]
            assert sha(source) == pin["source_sha256"], module
            source_copy = out / "accepted-extra-sources" / (stem + ".lean")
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
                if tag == "successor1716":
                    assert prior["target_key"] == pin["key"]
                    assert prior["source_sha256"] == pin["source_sha256"]
                    report = json.loads(original["verification.json"])
                    assert report["phases"]["kernel_replay"]["accepted_module_keys"] == {module: pin["key"]}
                else:
                    if module in prior["target_keys"]:
                        assert prior["target_keys"][module] == pin["key"]
                        assert prior["source_modules_sha256"][module] == pin["source_sha256"]
                    else:
                        assert prior["reused_import_keys"][module] == pin["key"]
                    report = json.loads(original["verification.json"])
                    assert report["source_modules_sha256"][module] == pin["source_sha256"]
                paths = ["lean/.lake/build/lib/lean/" + stem + ext
                         for ext in [".ilean", ".ilean.hash", ".olean", ".olean.hash", ".trace"]]
                paths += ["lean/.lake/build/ir/" + stem + ext for ext in [".c", ".c.hash"]]
                assert len(paths) == 7
            else:
                row = prior["module_results"][module]
                assert row["status"] == PASS and row["source_sha256"] == pin["source_sha256"]
                assert row["object_sha256"] == pin["object_sha256"]
                assert row["object_bytes"] == pin["object_bytes"]
                assert row["endpoints"] == pin["endpoints"]
                assert row["strict_build"] == row["same_object_official_replay"] == row["imported_type_axiom_audit"] == "passed"
                assert set(row["axioms"]) == set(pin["endpoints"])
                assert all(set(a) <= ALLOWED for a in row["axioms"].values())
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
        save(out, "extra-intake-progress.json", {"status": "in_progress",
            "capsules": capsule_records, "observed_modules": observations, "restored_files": restored})
    assert len(restored) == 103 and len(observations) == 10
    intake.update(extra_intake_completed=True, extra_capsules=capsule_records,
        extra_module_observations=observations, restored_files=restored,
        total_import_module_count=19, lake_import_module_count=14, bare_import_module_count=5,
        old_modules_built=[], old_modules_replayed=[], ledger_manually_changed=False)
    save(out, "import-intake.json", intake)
    save(out, "extra-intake-progress.json", {"status": "passed", "capsules": capsule_records,
        "observed_modules": observations, "restored_files": restored})
    check(root, lean, out, spec, key)

def check(root, lean, out, spec, key):
    intake = json.loads((out / "import-intake.json").read_text())
    if not intake.get("extra_intake_completed"):
        return
    for module, pin in {**spec["lake"], **spec["bare"]}.items():
        stem = module.replace(".", "/")
        copied = out / "accepted-extra-sources" / (stem + ".lean")
        assert sha(copied.read_bytes()) == pin["source_sha256"], module
        active = lean / (stem + ".lean")
        assert active.exists() == intake["extra_module_observations"][module]["active_source_present"]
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
        copied = out / "accepted-extra-sources" / (stem + ".lean")
        row = {"source_sha256": sha(copied.read_bytes()) if copied.exists() else None}
        if module in spec["lake"]:
            row["key"] = key(module)
        else:
            obj = lean / ".lake/build/lib/lean" / (stem + ".olean")
            row["object_sha256"] = sha(obj.read_bytes()) if obj.exists() else None
        result[module] = row
    return result

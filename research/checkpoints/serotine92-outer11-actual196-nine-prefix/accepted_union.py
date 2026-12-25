#!/usr/bin/env python3
"""Authenticate four accepted carriers and restore exactly 48 existing modules."""
import hashlib, io, json, pathlib, re, shutil, tarfile

PASS = "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"

def checked(data, pin, sha):
    assert len(data) == pin["bytes"] and sha(data) == pin["sha256"]
    return data

def safe_name(name):
    pure = pathlib.PurePosixPath(name)
    assert not pure.is_absolute() and ".." not in pure.parts
    assert pure.as_posix() == name and name not in {"", "."}

def validate(spec):
    assert spec["schema"] == 1 and spec["ready"] is True
    groups = [set(spec[k]) for k in ["lake", "bare", "traced"]]
    assert [len(s) for s in groups] == [18, 27, 3]
    assert not any(groups[i] & groups[j] for i in range(3) for j in range(i))
    assert sum(map(len, groups)) == spec["expected_modules"] == 48
    pins = {**spec["lake"], **spec["bare"], **spec["traced"]}
    assert sum(len(p["products"]) for p in pins.values()) == spec["expected_generated_products"] == 159
    assert set(spec["carriers"]) == {"integrated", "fourteen", "neighbor", "peer"}
    for module, pin in pins.items():
        assert re.fullmatch(r"P196\.[A-Za-z_0-9.]+", module)
        assert len(pin["products"]) == (7 if module in spec["lake"] else 2 if module in spec["traced"] else 1)
        for field in ["source_sha256", "object_sha256"]:
            assert re.fullmatch(r"[0-9a-f]{64}", pin[field])
        assert pin["source_bytes"] > 0 and pin["object_bytes"] > 0
        for name, product in pin["products"].items():
            safe_name(name)
            assert name.startswith("lean/.lake/build/")
            assert product["bytes"] > 0 and re.fullmatch(r"[0-9a-f]{64}", product["sha256"])
    assert set().union(*(set(c["modules"]) for c in spec["carriers"].values())) == set(pins)
    for carrier in spec["carriers"].values():
        assert re.fullmatch(r"[0-9a-f]{40}", carrier["commit"])
        assert set(carrier["modules"]) == set(carrier["source_members"]) == set(carrier["product_members"])
        for module in carrier["modules"]:
            assert set(carrier["product_members"][module]) <= set(pins[module]["products"])
    return pins

def unpack(path, manifest_name, pin, sha, peer=False):
    with tarfile.open(path, "r:*") as archive:
        members = archive.getmembers()
        assert all(m.isfile() or (peer and m.isdir()) for m in members)
        files = [m for m in members if m.isfile()]
        assert len({m.name for m in files}) == len(files)
        named = {m.name: m for m in files}
        for name in named:
            safe_name(name)
        raw = archive.extractfile(named[manifest_name]).read()
        if "manifest_sha256" in pin:
            assert sha(raw) == pin["manifest_sha256"]
        manifest = json.loads(raw)
        records = manifest["files"] if peer else manifest
        if "payload_records" in pin:
            assert len(records) == pin["payload_records"]
        assert set(named) == set(records) | {manifest_name}
        data = {name: checked(archive.extractfile(named[name]).read(), p, sha)
                for name, p in records.items()}
    return data, raw, records

def restore(ROOT, LEAN, HERE, OUT, spec, run, capture, sha, save):
    pins = validate(spec)
    hand_raw = checked((HERE / "peer-handoff.json").read_bytes(),
        {"bytes": (HERE / "peer-handoff.json").stat().st_size, "sha256": spec["peer_handoff_sha256"]}, sha)
    hand = json.loads(hand_raw)
    neighbor_raw = (HERE / "accepted-neighbor-reference.json").read_bytes()
    assert sha(neighbor_raw) == spec["neighbor_reference_sha256"]
    neighbor_reference = json.loads(neighbor_raw)
    assert neighbor_reference["schema"] == 1 and neighbor_reference["ready"] is True
    assert neighbor_reference["ledger"] == spec["ledger"]
    for module, pin in neighbor_reference["bare"].items():
        for field, value in pin.items():
            assert spec["carriers"]["neighbor"]["targets"][module][field] == value
    assert hand["carrier"]["commit"] == spec["carriers"]["peer"]["commit"]
    assert hand["new_native_commands"] == 0 and hand["new_math_credit"] == 0
    sources, products, origins = {}, {}, {}
    presence = {m: (LEAN / (m.replace(".", "/") + ".lean")).exists() for m in pins}
    for module, exists in presence.items():
        if exists:
            checked((LEAN / (module.replace(".", "/") + ".lean")).read_bytes(),
                {"bytes": pins[module]["source_bytes"], "sha256": pins[module]["source_sha256"]}, sha)
    ledger = None
    carrier_reports = {}

    def retain(tag, data, names):
        for name in sorted(set(names)):
            safe_name(name)
            destination = OUT / "accepted-receipts" / tag / name
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(data[name])

    def blob(tag, pin):
        run("accepted-" + tag + "-fetch", ["git", "fetch", "--no-tags", "--depth=1", "origin", pin["commit"]], timeout=180)
        locator = pin["commit"] + ":" + pin["path"]
        assert capture("accepted-" + tag + "-blob", ["git", "rev-parse", locator]).decode().strip() == pin["git_blob"]
        destination = OUT.parent / ("r92-nine-prefix-" + tag + "-" + pin["sha256"] + ".tar.gz")
        # Binary stdout stays external. Git stderr and the copy receipt remain in OUT.
        program = ("import subprocess,sys\n"
                   "with open(sys.argv[2], 'wb') as output:\n"
                   " subprocess.run(['git','show',sys.argv[1]], stdout=output, check=True)\n")
        run("accepted-" + tag + "-copy", ["python3", "-c", program, locator, str(destination)],
            timeout=180, echo=False)
        checked(destination.read_bytes(), pin, sha)
        return destination

    def external_json(tag, pin):
        locator = pin["commit"] + ":" + pin["path"]
        raw = capture("accepted-" + tag, ["git", "show", locator])
        assert capture("accepted-" + tag + "-blob", ["git", "rev-parse", locator]).decode().strip() == pin["git_blob"]
        checked(raw, pin, sha)
        return raw

    def bind(tag, data):
        carrier = spec["carriers"][tag]
        for module in carrier["modules"]:
            pin = pins[module]
            source = checked(data[carrier["source_members"][module]],
                {"bytes": pin["source_bytes"], "sha256": pin["source_sha256"]}, sha)
            if module in sources:
                assert sources[module] == source
            sources[module] = source
            origins.setdefault(module, []).append(tag)
            for destination, member in carrier["product_members"][module].items():
                value = checked(data[member], pin["products"][destination], sha)
                if destination in products:
                    assert products[destination] == value
                products[destination] = value

    def native_target(data, module, pin, row, acceptance):
        common = pins[module]
        assert row["module"] == module and row["status"] == PASS
        assert row["strict_build"] == row["same_object_official_replay"] == row["imported_type_axiom_audit"] == "passed"
        assert row["source_sha256"] == common["source_sha256"] == pin["source_sha256"]
        assert row["object_sha256"] == common["object_sha256"] == pin["object_sha256"]
        assert row["object_bytes"] == common["object_bytes"] == pin["object_bytes"]
        assert row["endpoints"] == pin["endpoints"] and set(row["axioms"]) == set(pin["endpoints"])
        assert all(set(a) <= ALLOWED for a in row["axioms"].values())
        assert acceptance["source_modules_sha256"][module] == common["source_sha256"]
        assert acceptance["original_source_commits"][module] == pin["original_source_commit"]
        checked(data[pin["audit_member"]], {"bytes": pin["audit_bytes"], "sha256": pin["audit_sha256"]}, sha)
        keep = {pin["audit_member"]}
        stages = [pin["build_stage"], pin["replay_stage"], pin["audit_stage"]]
        prefix = pin["stage_prefix"]
        receipts = []
        if "fresh" in pin:
            assert row["fresh"] is pin["fresh"]
            if not pin["fresh"]:
                assert row["retained_evidence_commit"] == pin["native_evidence_commit"]
                assert row["original_native_source_commit"] == pin["native_source_commit"]
                assert set(row["original_native_stages"]) == set(stages)
        for stage in stages:
            stagepin = pin["stages"][stage]
            names = [prefix + stage + ext for ext in [".json", ".log", ".started.json"]]
            raw, log, start_raw = [data[name] for name in names]
            checked(raw, stagepin["receipt"], sha)
            checked(log, stagepin["log"], sha)
            checked(start_raw, stagepin["started"], sha)
            receipt, started = json.loads(raw), json.loads(start_raw)
            assert receipt["returncode"] == 0 and receipt["timeout"] is False
            assert receipt["log_sha256"] == sha(log)
            assert receipt["deadline_phase"] == "native" and 0 < receipt["effective_timeout_seconds"] <= 1200
            for field in ["command", "cwd", "LEAN_PATH", "LEAN_SYSROOT", "LEAN_NUM_THREADS"]:
                assert receipt[field] == started[field]
            assert receipt["LEAN_NUM_THREADS"] == "1"
            if pin.get("fresh") is False:
                original = row["original_native_stages"][stage]
                assert original == {"fresh": False, "log_sha256": sha(log),
                    "receipt_sha256": sha(raw), "original_source_commit": pin["native_source_commit"]}
            receipts.append(receipt)
            keep.update(names)
        root = "/home/runner/work/p196-algorithm/p196-algorithm"
        compiler = "/home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean"
        checker = root + "/lean/.lake/lean4checker/.lake/build/bin/lean4checker"
        work, stem = pin["original_work"], module.replace(".", "/")
        commands = [
            [compiler, "-DwarningAsError=true", "-j1", "-o",
             root + "/lean/.lake/build/lib/lean/" + stem + ".olean", work + "/" + stem + ".lean"],
            [checker, "-v", module],
            [compiler, "-DwarningAsError=true", "-j1", str(pathlib.PurePosixPath(work).parent / pin["original_audit_filename"])]]
        for receipt, command in zip(receipts, commands):
            assert receipt["command"] == command and receipt["cwd"] == work
            assert receipt["LEAN_PATH"] == root + "/lean/.lake/build/lib/lean"
        return keep

    def accepted_native(tag, data, manifest_raw, records, nativepin, targets):
        nonlocal ledger
        acceptance_raw = data["acceptance.json"]
        assert sha(acceptance_raw) == nativepin["acceptance_sha256"]
        acceptance = json.loads(acceptance_raw)
        report = json.loads(data["offline-verification.json"])
        results = json.loads(data["native-module-results.json"])
        for receipt in [acceptance, report]:
            assert receipt["status"] == "passed" and receipt["failures"] == []
            assert receipt["source_commit"] == nativepin["source_commit"]
            assert receipt["verification_route"] == "offline-direct-native"
            assert receipt["active_source_integration"] is False and receipt["canonical_active_acceptance"] is False
            assert receipt["dependency_compilations"] == receipt["dependency_replays"] == 0
            assert receipt["ledger_manually_changed"] is False
            assert receipt["original_ledger_sha256"] == spec["ledger"]["sha256"]
            for field, value in nativepin["native_counts"].items():
                assert receipt[field] == value
            assert receipt["module_results"] == results and set(results) == set(targets)
        old = set(spec["carriers"][tag]["modules"]) - set(targets)
        assert acceptance["reused_import_keys"] == {m: pins[m]["key"] for m in old if m in spec["lake"]}
        assert acceptance["reused_bare_objects"] == {m: pins[m]["object_sha256"] for m in old if m in spec["bare"]}
        assert set(acceptance["endpoints"]) == {name for pin in targets.values() for name in pin["endpoints"]}
        current_ledger = checked(data["actual-kernel-replay-ok.json"], spec["ledger"], sha)
        assert ledger is None or ledger == current_ledger
        ledger = current_ledger
        identity = json.loads(data["official-checker-identity.json"])
        assert identity["source_commit"] == CHECKER_COMMIT
        assert identity["fresh_clone"] is True and identity["tracked_tree_clean"] is True
        assert identity["toolchain"] == "leanprover/lean4:v4.19.0"
        assert json.loads(data["poststate-verify.json"])["status"] == "passed"
        keep = {"acceptance.json", "offline-verification.json", "native-module-results.json",
                "official-checker-identity.json", "poststate-verify.json"}
        for module, pin in targets.items():
            keep |= native_target(data, module, pin, results[module], acceptance)
        retain(tag, data, keep)
        (OUT / ("accepted-" + tag + "-SHA256SUMS.json")).write_bytes(manifest_raw)
        (OUT / ("accepted-" + tag + "-acceptance.json")).write_bytes(acceptance_raw)
        bind(tag, data)
        carrier_reports[tag] = {"authenticated_payload_records": len(records),
            "accepted_target_modules": sorted(targets), "retained_members": sorted(keep),
            "old_modules_built": [], "old_modules_replayed": []}
        return acceptance

    integrated = spec["carriers"]["integrated"]
    path = blob("integrated", integrated)
    meta, meta_manifest, meta_records = unpack(path, integrated["manifest_name"], integrated, sha)
    checked(meta["metadata-completion.json"], integrated["metadata_completion"], sha)
    checked(meta["authenticated-original-native.json"], integrated["authenticated_native"], sha)
    completion = json.loads(meta["metadata-completion.json"])
    original = json.loads(meta["authenticated-original-native.json"])
    assert completion["status"] == original["status"] == "passed"
    assert completion["fresh_native_commands"] == 0 and completion["original_native"] == original
    assert completion["metadata_candidate"] == "008fac396ed0a1ac37062c1fb4fe79cbf936f744"
    assert completion["run_id"] == 51684746070 and len(completion["checks"]) == 6
    assert all(r["status"] == "passed" and r["returncode"] == 0 and not r["timeout"] for r in completion["checks"])
    assert original["original_evidence_commit"] == integrated["native"]["commit"]
    assert original["original_source_commit"] == integrated["native"]["source_commit"]
    assert original["retained_original_strict_build_count"] == original["retained_original_official_replay_count"] == original["retained_original_imported_type_axiom_audit_count"] == 1
    assert original["strict_build_count"] == original["fresh_official_replay_count"] == original["imported_type_axiom_audit_count"] == 0
    native_bytes = checked(meta["accepted-original-native.tar.gz"], integrated["native"], sha)
    nested = OUT.parent / "r92-nine-prefix-integrated-original-native.tar.gz"
    nested.write_bytes(native_bytes)
    data, manifest, records = unpack(nested, "SHA256SUMS.json", integrated["native"], sha)
    accepted_native("integrated", data, manifest, records, integrated["native"], integrated["targets"])
    assert meta["original-acceptance.json"] == data["acceptance.json"]
    retain("integrated-metadata", meta, ["metadata-completion.json", "authenticated-original-native.json",
        "original-acceptance.json", "original-publication_metadata.json"])
    shutil.copy2(path, OUT / "accepted-integrated-original-metadata.tar.gz")
    (OUT / "accepted-integrated-receipt-checksums.json").write_bytes(meta_manifest)
    carrier_reports["integrated"]["metadata_payload_records"] = len(meta_records)
    carrier_reports["integrated"]["complete_original_metadata_and_native_capsule_retained"] = True
    del data, meta, native_bytes

    for tag in ["fourteen", "neighbor"]:
        carrier = spec["carriers"][tag]
        path = blob(tag, carrier)
        data, manifest, records = unpack(path, carrier["manifest_name"], carrier, sha)
        acceptance = accepted_native(tag, data, manifest, records, carrier, carrier["targets"])
        summary_raw = external_json(tag + "-summary", carrier["summary"])
        summary = json.loads(summary_raw)
        assert summary["verified_source_commit"] == carrier["source_commit"]
        assert summary["run_id"] == carrier["run_id"] and summary["attempt"] == carrier["attempt"]
        assert summary["archive_sha256"] == carrier["sha256"] and summary["archive_bytes"] == carrier["bytes"]
        assert summary["mathematical_acceptance"] == acceptance
        publication_raw = external_json(tag + "-publication", carrier["publication"])
        publication = json.loads(publication_raw)
        assert publication["status"] == "passed"
        assert len(publication["checks"]) == 6 and all(r["status"] == "passed" and r["returncode"] == 0 for r in publication["checks"])
        (OUT / ("accepted-" + tag + "-SUMMARY.json")).write_bytes(summary_raw)
        (OUT / ("accepted-" + tag + "-publication_metadata.json")).write_bytes(publication_raw)
        if tag == "neighbor":
            keep = {"retained-targets-intake.json", "retained-future-intake.json",
                "accepted-targets-original-native-module-results.json",
                "accepted-targets-original-offline-verification.json",
                "accepted-targets-original-official-checker-identity.json",
                "accepted-targets-original-poststate-verify.json",
                "accepted-future-original-native-module-results.json",
                "accepted-future-original-offline-verification.json",
                "accepted-future-original-official-checker-identity.json",
                "accepted-future-original-poststate-verify.json"}
            for historical in ["accepted-targets-original", "accepted-future-original"]:
                assert json.loads(data[historical + "-offline-verification.json"])["status"] == "failed"
            for module, pin in carrier["targets"].items():
                if pin["fresh"]:
                    continue
                prefix = "accepted-targets-original" if module.endswith("Scalar") else "accepted-future-original"
                oldrow = json.loads(data[prefix + "-native-module-results.json"])[module]
                assert oldrow["status"] == PASS
                for field in ["source_sha256", "object_sha256", "object_bytes", "endpoints", "axioms"]:
                    assert oldrow[field] == acceptance["module_results"][module][field]
            retain(tag, data, keep)
            carrier_reports[tag]["retained_members"] = sorted(set(carrier_reports[tag]["retained_members"]) | keep)
        else:
            keep = {name for name in ["accepted-projection-acceptance.json", "accepted-upper-acceptance.json",
                "accepted-incoming-result.json", "import-intake.json"] if name in data}
            retain(tag, data, keep)
            carrier_reports[tag]["retained_members"] = sorted(set(carrier_reports[tag]["retained_members"]) | keep)
        save("accepted-" + tag + "-carrier.json", {"carrier": carrier,
            "complete_original_archive_remotely_preserved": True,
            "new_packet_embeds_original_archive": False, "authentication_complete": True,
            **carrier_reports[tag]})
        del data

    peer = spec["carriers"]["peer"]
    run("accepted-peer-fetch", ["git", "fetch", "--no-tags", "--depth=1", "origin", peer["commit"]], timeout=180)
    locator = peer["commit"] + ":" + peer["path"]
    assert capture("accepted-peer-tree", ["git", "rev-parse", locator]).decode().strip() == peer["git_tree"]
    peer_archive = OUT / "accepted-peer-original.tar"
    run("accepted-peer-archive", ["git", "archive", "--format=tar", "--output=" + str(peer_archive), locator],
        timeout=180, echo=False)
    data, manifest_raw, records = unpack(peer_archive, peer["manifest_name"], peer, sha, peer=True)
    manifest = json.loads(manifest_raw)
    assert manifest["schema"] == peer["manifest_schema"]
    assert manifest["status"] == manifest["gate_status"] == "TWO_MODULES_SIX_ENDPOINTS_PASS"
    assert manifest["validation_errors"] == []
    for name, pin in hand["carrier"]["files"].items():
        raw = manifest_raw if name == peer["manifest_name"] else data[name]
        checked(raw, pin, sha)
    runtime = json.loads(data["runtime-receipt.json"])
    assert runtime["status"] == "EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"
    assert runtime["native_processes_launched"] == runtime["runtime_builds"] == runtime["p196_compilations"] == runtime["p196_replays"] == 0
    for field in ["manifest_sha256", "export_receipt_sha256"]:
        assert runtime[field] == hand["runtime_identity"][field]
    control = json.loads(data["prepared-control.json"])
    assert control["toolchain"] == "leanprover/lean4:v4.19.0" and control["checker_commit"] == CHECKER_COMMIT
    assert control["runtime"] == hand["runtime_identity"]
    result = json.loads(data["result.json"])
    assert result["status"] == "TWO_MODULES_SIX_ENDPOINTS_PASS"
    assert result["source_commit"] == peer["source_commit"] and int(result["workflow_run"]) == peer["workflow_run"]
    assert result["dependency_compilations"] == result["dependency_replays"] == 0
    accepted_rows = {r["module"]: r for r in result["accepted_modules"]}
    assert len(accepted_rows) == 2
    closure = json.loads(data["import-provenance/a6-selected/closure-acceptance.json"])
    assert closure["status"] == "PASS_ALL_NONSTANDARD_IMPORTS_MATCH_ORIGINAL_ACCEPTANCE"
    assert closure["recompilations"] == closure["replays"] == 0
    for module, pin in hand["new_imports"].items():
        if module in spec["traced"]:
            matching = [r for r in closure["records"] if r["module"] == module]
            assert matching == [pin["original_acceptance_record"]]
            assert pin["accepted_key"] == pins[module]["key"]
            assert pin["available_generated_companions"] == [".olean", ".trace"]
            continue
        row_raw = data[pin["original_result_member"]]
        assert sha(row_raw) == pin["original_result_sha256"]
        row = json.loads(row_raw)
        aggregate_row = dict(accepted_rows[module])
        assert aggregate_row.pop("result_path") == pin["original_result_member"]
        assert aggregate_row.pop("result_sha256") == pin["original_result_sha256"]
        assert aggregate_row == row
        assert row["status"] == PASS and row["module"] == module
        assert row["source_sha256"] == pins[module]["source_sha256"]
        assert row["object_sha256"] == pins[module]["object_sha256"] and row["object_bytes"] == pins[module]["object_bytes"]
        assert row["source_commit"] == peer["source_commit"] and int(row["workflow_run"]) == peer["workflow_run"]
        assert row["dependency_compilations"] == row["dependency_replays"] == 0
        assert row["records"] == pin["native_records"]
        assert row["endpoints"] == pin["endpoints"] and row["axioms"] == pin["axioms"]
        assert all(set(a) <= ALLOWED for a in row["axioms"].values())
        assert row["explicit_type_examples"] == pin["explicit_type_examples"]
        assert row["full_type_examples"] == len(pin["endpoints"])
        directory = str(pathlib.PurePosixPath(pin["original_result_member"]).parent)
        audit = data[directory + "/ImportedAudit.lean"]
        assert sha(audit) == row["audit_sha256"]
        assert all(example.encode() in audit for example in pin["explicit_type_examples"])
        for original in pin["native_records"]:
            stage = original["stage"]
            receipt = json.loads(data[directory + "/evidence/" + stage + ".json"])
            log = data[directory + "/evidence/" + stage + ".log"]
            assert receipt == original and receipt["log_sha256"] == sha(log)
            assert receipt["status"] == "PASS" and receipt["exit_code"] == 0
            assert receipt["LEAN_NUM_THREADS"] == "1"
            assert receipt["limits"] == {"memory_bytes": 8589934592, "cpu_seconds": 1200, "wall_seconds": 1200}
            assert receipt["source_sha256"] == row["source_sha256"]
            assert receipt["object_sha256"] == row["object_sha256"]
            if stage != "compile":
                assert receipt["input_object_sha256"] == row["object_sha256"]
    bind("peer", data)
    (OUT / "accepted-peer-publication-manifest.json").write_bytes(manifest_raw)
    (OUT / "accepted-peer-result.json").write_bytes(data["result.json"])
    (OUT / "accepted-peer-handoff.json").write_bytes(hand_raw)
    carrier_reports["peer"] = {"authenticated_payload_records": len(records),
        "accepted_target_modules": sorted(accepted_rows), "original_A6_trace_pairs": sorted(spec["traced"]),
        "complete_original_publication_tree_retained": True,
        "old_modules_built": [], "old_modules_replayed": []}
    del data

    assert set(sources) == set(pins) and len(products) == 159
    expected_products = {name: product for pin in pins.values() for name, product in pin["products"].items()}
    assert set(products) == set(expected_products)
    restored = {}
    for module, data in sources.items():
        path = OUT / "accepted-sources" / (module.replace(".", "/") + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    for name, data in products.items():
        checked(data, expected_products[name], sha)
        destination = ROOT / name
        assert not destination.exists(), "Existing product must not be overwritten"
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(data)
        restored[name] = {"bytes": len(data), "sha256": sha(data)}
    assert ledger is not None
    ledger_path = LEAN / ".lake/kernel-replay-ok.json"
    assert not ledger_path.exists()
    ledger_path.parent.mkdir(parents=True, exist_ok=True)
    ledger_path.write_bytes(ledger)
    (OUT / "original-kernel-replay-ok.json").write_bytes(ledger)
    for module, pin in pins.items():
        stem = module.replace(".", "/")
        p = LEAN / ".lake/build/lib/lean" / stem
        obj = checked(p.with_suffix(".olean").read_bytes(),
            {"bytes": pin["object_bytes"], "sha256": pin["object_sha256"]}, sha)
        if module in spec["lake"] or module in spec["traced"]:
            trace = checked(p.with_suffix(".trace").read_bytes(),
                {"bytes": pin["trace_bytes"], "sha256": pin["trace_sha256"]}, sha)
            key = hashlib.sha256((LEAN / "lean-toolchain").read_text().strip().encode() + obj + trace).hexdigest()
            assert key == pin["key"]
        if module not in spec["lake"]:
            extensions = [".olean.hash", ".ilean", ".ilean.hash"]
            if module not in spec["traced"]:
                extensions.append(".trace")
            for ext in extensions:
                assert not p.with_suffix(ext).exists(), "No fabricated companion"
            for ext in [".c", ".c.hash"]:
                assert not (LEAN / ".lake/build/ir" / stem).with_suffix(ext).exists()
    intake = {"status": "passed", "intake_completed": True,
        "accepted_import_modules": 48, "genuine_lake_import_modules": 18,
        "genuine_bare_import_modules": 27, "original_object_trace_import_modules": 3,
        "restored_files": restored, "source_carriers": origins,
        "active_source_presence": presence, "carrier_authentication": carrier_reports,
        "original_ledger_sha256": spec["ledger"]["sha256"], "ledger_manually_changed": False,
        "old_modules_built": [], "old_modules_replayed": [], "new_mathematical_credit": 0}
    save("import-intake.json", intake)
    return intake

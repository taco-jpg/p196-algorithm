def authenticate_recent_originals(manifest, gate, output):
    require(manifest["recent_originals_api"] == RECENT_ORIGINALS_API and
            manifest["recent_metadata_bindings"] == RECENT_METADATA_BINDINGS and
            manifest["selected_recent_modules"] == list(SELECTED_RECENT_MODULES),
            "exact recent original metadata contract")
    raw = (gate / "RECENT_ORIGINALS_API.json").read_bytes()
    verify_bytes(raw, RECENT_ORIGINALS_API, "recent originals API")
    api = strict_json(raw)
    require(api["selected_modules"] == list(SELECTED_RECENT_MODULES) and
            api["metadata_bindings"] == RECENT_METADATA_BINDINGS and
            set(api["batches"]) == set(RECENT_BATCH_CONTRACT),
            "exact recent batch selection and staged files")
    require(not set(SELECTED_RECENT_MODULES).intersection(dict(SUBJECTS)),
            "successful originals excluded from compilation subjects")
    rows = {r["module"]: r for r in api["original_objects"]}
    originals = {r["module"]: r for r in manifest["original_objects"]}
    require(len(rows) == len(api["original_objects"]) == len(SELECTED_RECENT_MODULES) and
            set(rows) == set(SELECTED_RECENT_MODULES) and
            all(originals.get(module) == row for module, row in rows.items()),
            "complete selected original rows")
    binding_raw = (gate / "FORWARD_PROVENANCE_BINDING.json").read_bytes()
    verify_bytes(binding_raw, FORWARD_PROVENANCE_BINDING, "official Forward provenance binding")
    binding = strict_json(binding_raw)
    forward = rows["P196.W20ScalarT240.ActualPrefixForward"]
    require(binding["historical_original_row"] == HISTORICAL_FORWARD_ROW and
            binding["current_official_original_row"] == forward and
            binding["evidence"]["source_and_raw_identity_equal"] is True and
            binding["binding_rules"]["historical_records_rewritten"] is False and
            binding["binding_rules"]["automatic_global_adoption"] is False,
            "same-object Forward overlay without historical or other-import changes")
    review_raw = (gate / "FORWARD_PROVENANCE_REVIEW.json").read_bytes()
    verify_bytes(review_raw, FORWARD_PROVENANCE_REVIEW, "Forward provenance independent release")
    review = strict_json(review_raw)
    require(review["schema"] == "p196-forward-official-root-custody-and-binding-release-v1" and
            review["status"] == "RELEASED_EXACT_CUSTODY_PUBLICATION_AND_IDENTICAL_OBJECT_PROVENANCE" and
            review["binding_proposal"] == FORWARD_PROVENANCE_BINDING and
            review["candidate"] == forward["transport"]["retained_commit"] and
            review["exact_source"] == forward["source"] and review["exact_raw"] == forward["object"] and
            review["exact_compressed"] == forward["transport"]["pin"] and review["failed"] == 0 and
            review["historical_records_rewritten"] is False and
            review["canonical_acceptance"] is False and review["ledger_adoption"] is False,
            "explicit independent same-object provenance authorization")
    directory = output / "recent-original-metadata"
    directory.mkdir(parents=True)
    docs = {}
    for name, pin in RECENT_METADATA_BINDINGS.items():
        require(Path(name).name == name and name.endswith(".json"), "bounded metadata filename")
        data = (gate / name).read_bytes()
        verify_bytes(data, pin, "recent original metadata " + name)
        docs[name] = strict_json(data)
        (directory / name).write_bytes(data)
    (directory / "RECENT_ORIGINALS_API.json").write_bytes(raw)
    (directory / "FORWARD_PROVENANCE_BINDING.json").write_bytes(binding_raw)
    (directory / "FORWARD_PROVENANCE_REVIEW.json").write_bytes(review_raw)
    selected = {}
    for key, contract in RECENT_BATCH_CONTRACT.items():
        batch = api["batches"][key]
        require(batch["modules"] == contract["modules"] and
                batch["original_run"] == contract["original_run"],
                "exact batch membership and original execution identity")
        result = docs[batch["result_file"]]
        auth = docs[batch["authentication_file"]]
        locators = docs[batch["object_inventory_file"]]
        require(result["schema"] == contract["result_schema"] and
                result["status"] == contract["result_status"] and
                result["subjects"] == batch["original_subjects"] and
                result["toolchain"] == batch["original_toolchain"] and
                result["official_subjects"] == result["native_invocations"] == contract["subject_count"] and
                result["restored_original_count"] == contract["restored_original_count"],
                "complete original result subjects toolchain and scope")
        require(result["activation"] == contract["original_activation"] and
                result["activation"]["run_attempt"] == 1 and
                result["activation"]["ready_only_inverse"] is True and
                result["activation"]["workflow_hash_only_inverse"] is True,
                "original activation and immutable ready-only boundary")
        identity = auth if key == "forest7" else auth["identity"]
        require(identity["run_id"] == contract["run_id"] and
                identity["job_id"] == contract["job_id"] and identity["run_attempt"] == 1 and
                identity["head_sha"] == result["activation"]["commit"],
                "original run job attempt and head cross-binding")
        locator_identity = locators["original_run"]
        require(locator_identity["run_id"] == contract["run_id"] and
                locator_identity["job_id"] == contract["job_id"] and
                locator_identity.get("run_attempt", locator_identity.get("attempt")) == 1 and
                locator_identity["head_sha"] == result["activation"]["commit"],
                "original object inventory run identity")
        result_key = "original_result" if key == "forest7" else "source_result"
        auth_key = "metadata_authentication" if key == "forest7" else "source_authentication"
        require(locators[result_key] == RECENT_METADATA_BINDINGS[batch["result_file"]] and
                locators[auth_key] == RECENT_METADATA_BINDINGS[batch["authentication_file"]],
                "original object inventory result and authentication pins")
        full = {s["module"]: s for s in result["subjects"]}
        require(len(full) == len(result["subjects"]) == contract["subject_count"] and
                set(result["successful_subjects"]) == set(full) and
                len(result["successful_subjects"]) == len(full) and
                set(result["verified_original_cohort"]) == set(full) and
                set(batch["modules"]) <= set(full),
                "all original results passed and selected modules are exact")
        require(result["old_source_compiles"] == result["old_proof_replays"] ==
                result["old_kernel_object_keys_recomputed"] == 0 and
                result["canonical_acceptance"] is False and result["ledger_changed"] is False and
                result["original_actions_artifact_downloads"] == 0,
                "original verification preserved prior proof and acquisition boundaries")
        toolchain = result["toolchain"]
        require(toolchain["asset_id"] == 250981932 and toolchain["bytes"] == 343842845 and
                toolchain["observed_archive_sha256"] ==
                "6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe" and
                toolchain["version"] ==
                "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)\n" and
                toolchain["version_process"]["returncode"] == 0 and
                toolchain["decompression"]["returncode"] == 0,
                "original official Lean distribution identity")
        require(auth["schema"] == contract["authentication_schema"] and
                auth["status"] == contract["authentication_status"],
                "original authentication schema and qualification")
        if key == "forest7":
            authentication_rows = auth["successful_originals"]
            require(auth["original_result"] == RECENT_METADATA_BINDINGS[batch["result_file"]] and
                    auth["original_toolchain"] == toolchain and
                    auth["counts"]["passed"] == auth["counts"]["invocations"] == 7 and
                    auth["counts"]["failed"] == auth["counts"]["blocked"] == 0 and
                    auth["counts"]["printed_axioms"] == 23 and
                    auth["new_native_invocations"] == auth["old_proof_replays"] == 0 and
                    auth["raw_installations"] == 0 and auth["canonical_acceptance"] is False and
                    auth["ledger_adoption"] is False and auth["checks_total"] == 113 and
                    len(auth["checks"]) == 113 and all(x["pass"] is True for x in auth["checks"]),
                    "complete seven-original authentication history")
        elif key == "local2":
            authentication_rows = auth["subjects"]
            require(auth["result"] == RECENT_METADATA_BINDINGS[batch["result_file"]] and
                    auth["toolchain"] == toolchain and auth["checks"] == 915 and auth["failures"] == 0 and
                    auth["original_native_invocations"] == 2 and
                    auth["authentication_subject_invocations"] ==
                    auth["authentication_fixture_invocations"] ==
                    auth["authentication_parser_reinvocations"] == 0 and
                    auth["qualification"]["new_raw_objects_installed"] is False and
                    auth["qualification"]["canonical_acceptance"] is False and
                    auth["qualification"]["ledger_adoption"] is False,
                    "complete two-original authentication history")
        else:
            require(key == "forward_official", "unknown original batch")
            authentication_rows = [auth["subject"]]
            require(auth["result"] == RECENT_METADATA_BINDINGS[batch["result_file"]] and
                    auth["toolchain"] == toolchain and
                    auth["checks"] == {"total": 576, "passed": 576, "failed": 0} and
                    auth["qualification"]["unchanged_source_official_producer"] == "AUTHENTICATED" and
                    auth["qualification"]["old_historical_object_installed_in_this_job"] is False and
                    auth["qualification"]["automatic_downstream_adoption"] is False and
                    auth["qualification"]["accepted_dependency_recompiles"] == 0 and
                    auth["qualification"]["canonical_acceptance"] is False and
                    auth["qualification"]["ledger_changed"] is False,
                    "official Forward original producer and preserved history")
            require(auth["historical_diagnostic"]["history"]["original_row"] == HISTORICAL_FORWARD_ROW and
                    auth["historical_diagnostic"]["history"]["qualified_forward_original"] ==
                    manifest["qualified_forward_original"],
                    "complete historical Forward row and local qualification unchanged")
            comparison = result["historical_object_comparison"]
            require(comparison == auth["historical_object_comparison"] and comparison["status"] == "MATCH" and
                    comparison["historical_raw_object"] == comparison["new_official_raw_object"] and
                    comparison["source"] == full[contract["modules"][0]]["source"] and
                    comparison["official_producer_authenticated"] is True and
                    comparison["producer_gap_resolved_for_identical_bytes"] is True and
                    comparison["automatic_downstream_adoption"] is False,
                    "exact historical and official Forward object identity")
        require(sum(len(s["axioms"]) for s in result["subjects"]) == contract["printed_axioms"],
                "complete original axiom-report count")
        authenticated = {r["module"]: r for r in authentication_rows}
        located = {r["module"]: r for r in locators["objects"]}
        require(len(authenticated) == len(authentication_rows) == len(full) and
                len(located) == len(locators["objects"]) == len(full) and
                set(authenticated) == set(located) == set(full),
                "complete unique original authentication and object inventories")
        for module, subject in full.items():
            process, audit = subject["execution"], subject["axioms"]
            record, locator = authenticated[module], located[module]
            require(subject["status"] == "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS" and
                    subject["source_changed"] is False and
                    subject["source_git_blob"] == subject["source"]["git_blob"] and
                    subject["object"] == subject["retained_original_object"] and
                    process["returncode"] == 0 and process["termination"] is None and
                    process["wall_limit_seconds"] == 1200 and
                    process["address_space_limit_bytes"] == 6442450944 and
                    0 <= process["elapsed_seconds"] <= 1200 and process["peak_rss_kib"] > 0 and
                    process["command"][1] == "-j1" and
                    process["command"][-1] == module_file(module, ".lean").as_posix(),
                    "successful unchanged original source and complete bounded process")
            require(all(set(item["axioms"]) <= ALLOWED_AXIOMS for item in audit) and
                    len({item["declaration"] for item in audit}) == len(audit),
                    "unique permitted printed axiom declarations")
            original_process = record["original_execution"] if key == "forward_official" else record["execution"]
            original_audit = record["printed_axioms"] if key == "forward_official" else record["axioms"]
            original_raw = record["raw_object_declared"] if key == "forward_official" else record["raw_object"]
            status_key = "current_status" if key == "forward_official" else "original_status"
            require(record[status_key] == subject["status"] and record["prior_status"] == subject["prior_status"] and
                    locator["canonical_acceptance"] is False and locator["ledger_adoption"] is False,
                    "original outcome history and unadopted custody")
            require(record["source"] == subject["source"] and original_process == process and
                    original_audit == audit and original_raw == subject["object"] and
                    record["stdout"] == process["stdout"] and record["stderr"] == process["stderr"] and
                    locator["source"] == subject["source"] and
                    locator["raw_object"] == subject["object"] and
                    locator["original_execution"] == process and locator["printed_axioms"] == audit and
                    locator["compressed"] == record["compressed"],
                    "full source object process output and axiom joins")
            if module in batch["modules"]:
                require(module not in selected, "no overlapping selected batches")
                row = rows[module]
                retained_path = locator.get("retained_path", locator.get("compressed_path"))
                require(row["source"] == subject["source"] and row["object"] == subject["object"] and
                        row["original_execution"] == process and row["printed_axioms"] == audit and
                        row["qualification"] == "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS" and
                        row["transport"]["kind"] == "gzip" and
                        row["transport"]["pin"] == locator["compressed"] and
                        row["transport"]["retained_path"] == retained_path and
                        row["transport"]["retained_commit"] == batch["custody"]["commit"],
                        "exact selected original gzip and process metadata")
                selected[module] = {"module": module, "source": row["source"], "object": row["object"],
                    "transport": row["transport"], "original_execution": process, "printed_axioms": audit,
                    "batch": key, "raw_decode_and_identity_verification": "REQUIRED_BEFORE_INSTALL"}
        publication = docs[batch["publication_file"]]
        require(publication["commit"] == batch["custody"]["commit"] and
                publication["reference"] == batch["custody"]["reference"] and
                publication["post_reference"]["object"]["sha"] == batch["custody"]["commit"] and
                publication["tree"] == batch["custody"]["tree"] and
                publication["sole_parent"] == batch["custody"]["sole_parent"] and
                publication["status"] == contract["publication_status"],
                "published immutable original custody identity")
    require(set(selected) == set(SELECTED_RECENT_MODULES), "exact five selected recent originals")
    receipt = {"schema": "p196-fresh18-eleven-recent-originals-authentication-v1",
        "status": "EXACT_FIVE_ORIGINAL_METADATA_ROWS_AUTHENTICATED_RAW_VERIFICATION_PENDING",
        "api": RECENT_ORIGINALS_API, "metadata_bindings": RECENT_METADATA_BINDINGS,
        "objects": [selected[m] for m in SELECTED_RECENT_MODULES],
        "historical_batch_subjects": 10, "selected_originals": 5,
        "new_compile_count": 0, "old_proof_replays": 0,
        "raw_decode_and_identity_verification": "REQUIRED_BEFORE_INSTALL",
        "canonical_acceptance": False, "ledger_adoption": False}
    atomic_json(output / "RECENT_ORIGINAL_AUTHENTICATION.json", receipt)
    return receipt

def authenticate_native65_originals(manifest, metadata_bytes):
    require(isinstance(metadata_bytes, dict) and set(metadata_bytes) == set(NATIVE65_METADATA_PINS),
            "exact seven original Native65 metadata inputs")
    parsed = {}
    for name, expected in NATIVE65_METADATA_PINS.items():
        data = metadata_bytes[name]
        verify_bytes(data, expected, "original Native65 " + name)
        parsed[name] = strict_json(data)
    prior = manifest["prior_native65_verification"]
    require(manifest["native65_metadata_bindings"] == NATIVE65_METADATA_BINDINGS,
            "fixed Native65 metadata file paths and pins")
    for key, value in NATIVE65_PRIOR_REQUIRED.items():
        if key == "custody":
            require(all(prior["custody"].get(k) == v for k, v in value.items()),
                    "exact published Native65 custody bindings")
        else:
            require(prior.get(key) == value, "exact original Native65 run and receipt binding")
    require(type(prior["run_attempt"]) is int and prior["run_attempt"] == 1 and
            manifest["selected_native65_modules"] == list(SELECTED_NATIVE65_MODULES),
            "original Native65 attempt and exact selected18")
    original, auth, previous = parsed["result"], parsed["authentication"], parsed["restoration"]
    custody, locators = parsed["custody_manifest"], parsed["object_locators"]
    history, publication = parsed["acquisition_history"], parsed["publication"]
    require(original["schema"] == "p196-terminal53-65-source-verification-result-v1" and
            original["status"] == "SUBJECT_FAILURES_PRESERVED" and
            original["official_subjects"] == 65 and original["native_invocations"] == 51 and
            original["old_source_compiles"] == 0 and original["old_proof_replays"] == 0 and
            original["canonical_acceptance"] is False and original["ledger_changed"] is False,
            "complete original Native65 outcome and qualification")
    require(auth["schema"] == "p196-native65-original-outcome-and-object-authentication-v1" and
            auth["status"] == "18_ORIGINAL_SUCCESSES_RAW_ENVELOPE_AND_AXIOMS_REVALIDATED" and
            auth["counts"] == NATIVE65_ORIGINAL_AUTH_COUNTS and
            auth["result"] == NATIVE65_METADATA_PINS["result"] and
            auth["restoration"] == NATIVE65_METADATA_PINS["restoration"] and
            auth["canonical_acceptance"] is False and auth["ledger_changed"] is False,
            "original Native65 complete object authentication")
    require(auth["run_id"] == prior["run_id"] and auth["job_id"] == prior["job_id"] and
            auth["attempt"] == prior["run_attempt"] and auth["head_sha"] == prior["head_sha"],
            "original Native65 run identity")
    old_subjects = {row["module"]: row for row in original["subjects"]}
    old_sources = {row["module"]: row for row in previous["subjects"]}
    require(len(original["subjects"]) == 65 and len(old_subjects) == 65 and
            len(previous["subjects"]) == 65 and set(old_subjects) == set(old_sources),
            "complete original65 source and outcome rows")
    passed = {m for m, row in old_subjects.items()
              if row["status"] == "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"}
    failed = {m for m, row in old_subjects.items() if row["status"] == "OFFICIAL_COMPILE_FAILED"}
    blocked = {m for m, row in old_subjects.items() if row["status"] == "BLOCKED_BY_FAILED_SUBJECT"}
    require(len(passed) == 18 and len(failed) == 33 and len(blocked) == 14 and
            passed | failed | blocked == set(old_subjects) and
            sorted(passed) == list(SELECTED_NATIVE65_MODULES) == original["successful_subjects"],
            "exact original18/33/14 partition")
    require([row["module"] for row in manifest["subjects"]] ==
            [row["module"] for row in previous["subjects"] if row["module"] not in passed],
            "only original failures and blocked dependents are current subjects")
    for row in manifest["subjects"]:
        old = old_subjects[row["module"]]
        require(row["prior_status"] == old["status"] and
                PREVIOUS_SOURCE_PINS[row["module"]] == old_sources[row["module"]]["source"]["git_blob"] and
                row["axiom_commands"] == old_sources[row["module"]]["axiom_commands"],
                "complete prior outcomes, source identities and axiom names")
    require(previous["prior_official"] == manifest["prior_official"] and
            previous["official_success_authentication_basis"] == manifest["official_success_authentication_basis"] and
            previous["limits"] == manifest["limits"] and
            previous["foundation_bundle"] == manifest["foundation_bundle"],
            "unchanged old history, foundation carrier and limits")
    require(original["prior_native103_unknown"] == previous["prior_native103_unknown"] and
            auth["prior_native103_unknown_preserved"] is True,
            "earlier Native103 UNKNOWN remains unchanged")
    require(prior["original_counts"] == {"subjects": 65, "successful": 18,
                "failed": 33, "blocked": 14, "actual_invocations": 51} and
            prior["complete_original_subject_results"] == original["subjects"] and
            prior["complete_original_authentication"] == auth and
            prior["complete_original_subject_plan"] == previous["subjects"],
            "complete original outcomes, authentication and source plan preserved")
    require(original["activation"]["commit"] == prior["head_sha"] and
            original["activation"]["run_id"] == str(prior["run_id"]) and
            original["activation"]["run_attempt"] == 1 and
            original["restored_original_count"] == 55 and
            original["shared_import_root"]["original_imports"] == 55 and
            original["shared_import_root"]["new_subject_destinations"] == 65 and
            len(original["shared_import_root"]["links"]) == 120,
            "original activation and complete restored import scope")
    for field, expected in (("toolchain", auth["official_toolchain"]),
                            ("foundation", auth["foundation"])):
        verify_bytes((json.dumps(original[field], indent=2, sort_keys=True) + "\n").encode(),
                     expected, "original Native65 global " + field)
    require(original["toolchain"]["asset_id"] == 250981932 and
            original["toolchain"]["bytes"] == 343842845 and
            original["toolchain"]["observed_archive_sha256"] ==
                "6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe" and
            original["toolchain"]["version_process"]["returncode"] == 0 and
            original["toolchain"]["historical_research_dependencies_reauthenticated_as_compiled"] is False,
            "original official compiler receipt and unchanged historical qualification")
    old_rows = {row["module"]: row for row in previous["original_objects"]}
    retained_rows = {row["module"]: row for row in manifest["original_objects"]
                     if row["module"] not in passed}
    require(retained_rows == old_rows and
            auth["original_55_import_qualifications_preserved"] is True and
            locators["original_55_import_qualifications_preserved"] is True,
            "all old55 import qualifications remain exact")
    require(history["first_log_outcome"] == "UNKNOWN_TRANSPORT_CLOSED_NO_CONTENT" and
            history["original_job_log_requests"] == 1 and
            history["original_GitHub_artifact_acquisitions"] == 1 and
            history["file_reference_materialization_requests"] == 2 and
            history["raw_verification"] == NATIVE65_METADATA_PINS["authentication"] and
            history["original_native_counts"] == NATIVE65_ORIGINAL_AUTH_COUNTS and
            history["prior_native103_unknown_preserved"] is True,
            "complete original acquisition qualification")
    require(publication["status"] == "EXACT_REVIEWED_CUSTODY_PUBLISHED" and
            all(publication[k] == prior["custody"][k] for k in
                ("commit", "tree", "sole_parent", "owned_prefix", "owned_tree")) and
            publication["owned_leaves"] == 459 and
            publication["first_log_outcome"] == history["first_log_outcome"] and
            publication["original_GitHub_artifact_acquisitions"] == 1 and
            publication["file_reference_materialization_requests"] == 2 and
            publication["canonical_acceptance"] is False and
            publication["ledger_adoption"] is False,
            "exact published original custody without promotion")
    require(custody["original_result"] == NATIVE65_METADATA_PINS["result"] and
            custody["authentication"] == NATIVE65_METADATA_PINS["authentication"] and
            custody["object_locators"] == NATIVE65_METADATA_PINS["object_locators"] and
            custody["acquisition_history"] == NATIVE65_METADATA_PINS["acquisition_history"] and
            custody["owned_prefix"] == prior["custody"]["owned_prefix"] and
            custody["canonical_acceptance"] is False and custody["ledger_adoption"] is False,
            "complete original custody joins")
    require(locators["result"] == NATIVE65_METADATA_PINS["result"] and
            locators["authentication"] == NATIVE65_METADATA_PINS["authentication"] and
            locators["original_counts"] == NATIVE65_ORIGINAL_AUTH_COUNTS and
            locators["new_native_invocations"] == 0 and
            locators["canonical_acceptance"] is False and locators["ledger_adoption"] is False,
            "original locator qualification")
    authenticated = {row["module"]: row for row in auth["successful_originals"]}
    located = {row["module"]: row for row in locators["objects"]}
    selected = {row["module"]: row for row in manifest["original_objects"]
                if row["module"] in passed}
    require(len(auth["successful_originals"]) == len(locators["objects"]) == 18 and
            set(authenticated) == set(located) == set(selected) == passed and
            not passed.intersection(row["module"] for row in manifest["subjects"]),
            "exact18 originals and no rebuild overlap")
    objects = []
    for module in SELECTED_NATIVE65_MODULES:
        old, source = old_subjects[module], old_sources[module]
        record, locator, row = authenticated[module], located[module], selected[module]
        require(all(locator.get(k) == v for k, v in record.items()) and
                row["native65_authentication_record"] == record and
                row["native65_original_locator"] == locator,
                "complete original authentication and locator records")
        require(old["source"] == source["source"] == record["source"] == row["source"] and
                old["source_git_blob"] == source["source"]["git_blob"] and
                old["object"] == old["retained_original_object"] ==
                    record["raw_object"] == row["object"] and
                old["execution"] == record["execution"] == row["execution"] and
                old["axioms"] == record["axioms"] == row["axioms"] and
                old["prior_status"] == record["prior_status"] == row["prior_status"],
                "exact original source, raw object, costs, outputs, axioms and prior status")
        execution = old["execution"]
        require(execution["returncode"] == 0 and execution["termination"] is None and
                execution["wall_limit_seconds"] == 1200 and
                execution["address_space_limit_bytes"] == 6442450944 and
                "-j1" in execution["command"] and
                execution["command"][-1] == module_file(module, ".lean").as_posix(),
                "original successful bounded process")
        require(record["original_status"] == row["original_status"] ==
                    row["qualification"] == "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS" and
                record["expected_commands"] == source["axiom_commands"] and
                len(record["axioms"]) == len(source["axiom_commands"]) and
                record["bounded_gzip_raw_identity"] == "PASS",
                "original successful audit scope")
        for audit, command in zip(record["axioms"], source["axiom_commands"]):
            require((audit["declaration"] == command or
                     audit["declaration"].endswith("." + command)) and
                    set(audit["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"},
                    "exact original printed declaration and permitted axioms")
        require(set(record["new_subject_dependencies"]) <= passed and
                row["transport"]["kind"] == "gzip" and
                row["transport"]["pin"] == record["compressed"] and
                row["transport"]["retained_commit"] == prior["custody"]["commit"] and
                row["transport"]["retained_path"] ==
                    prior["custody"]["owned_prefix"] + "/" + locator["transport"]["path"] and
                row["canonical_acceptance"] is False and row["ledger_adoption"] is False,
                "exact original gzip locator and qualification")
        objects.append({"module": module, "source": row["source"], "object": row["object"],
                        "transport": row["transport"], "original_execution": execution,
                        "printed_axioms": old["axioms"], "original_subject_result": old,
                        "authentication_record": record, "original_locator": locator,
                        "raw_decode_and_identity_verification": "REQUIRED_BEFORE_INSTALL",
                        "new_compile_requested": False, "proof_replay_requested": False})
    return {"schema": "p196-native65-eighteen-successful-originals-reuse-v1",
            "status": "EXACT_18_NATIVE65_ORIGINALS_AUTHENTICATED",
            "metadata_bindings": NATIVE65_METADATA_BINDINGS,
            "run_id": prior["run_id"], "job_id": prior["job_id"],
            "run_attempt": prior["run_attempt"], "head_sha": prior["head_sha"],
            "source_result": NATIVE65_METADATA_PINS["result"],
            "authentication": NATIVE65_METADATA_PINS["authentication"],
            "published_custody": prior["custody"],
            "selected_modules": list(SELECTED_NATIVE65_MODULES), "objects": objects,
            "original_counts": prior["original_counts"],
            "complete_original_subject_results": original["subjects"],
            "complete_original_subject_plan": previous["subjects"],
            "original_toolchain": original["toolchain"],
            "original_foundation": original["foundation"],
            "original_shared_import_root": original["shared_import_root"],
            "original_old_import_qualifications": {
                "foundation": previous["foundation_bundle"]["selected"],
                "other_originals": previous["original_objects"]},
            "original_acquisition_history": history,
            "prior_native103_unknown": previous["prior_native103_unknown"],
            "all_old_qualifications_preserved": True,
            "raw_decode_and_identity_verification": "REQUIRED_BEFORE_INSTALL",
            "new_compile_count": 0, "proof_replay_count": 0,
            "canonical_acceptance": False, "ledger_changed": False}


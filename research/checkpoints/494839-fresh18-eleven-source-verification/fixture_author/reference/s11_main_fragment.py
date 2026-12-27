def main():
    root = Path(os.environ.get("GITHUB_WORKSPACE", ".")).resolve()
    output = Path(os.environ["RUNNER_TEMP"]) / "p196-fresh18-eleven-source-evidence"
    require(not output.exists(), "existing run output refused")
    output.mkdir(parents=True)
    work = Path(os.environ["RUNNER_TEMP"]) / "p196-fresh18-eleven-source-work"
    result = {"schema": "p196-fresh18-eleven-source-verification-result-v1", "status": "SETUP_STARTED",
        "official_subjects": 11,
        "old_source_compiles": 0, "old_proof_replays": 0, "old_kernel_object_keys_recomputed": 0,
        "canonical_acceptance": False, "ledger_changed": False,
        "subjects": [{"module": m, "source_git_blob": s, "prior_status": SUBJECT_PRIOR_STATUS[m],
                      "status": "NOT_INVOKED"} for m, s in SUBJECTS]}
    signal.signal(signal.SIGTERM, terminate)
    signal.signal(signal.SIGINT, terminate)
    atomic_json(output / "RESULT.json", result)
    exit_code = 2
    try:
        require(not work.exists(), "existing work directory refused")
        work.mkdir()
        gate = root / GATE / "gate"
        config_raw = (gate / "INPUTS.json").read_bytes()
        cfg = strict_json(config_raw)
        result["activation"] = validate_activation(config_raw, cfg, root)
        require(cfg["schema"] == "p196-fresh18-eleven-source-verification-inputs-v1", "configuration schema")
        require(cfg["source_checkpoint"] == "130feab403bfa0d560edc23841cae879d0edba92",
                "source checkpoint")
        verify_bytes(Path(__file__).read_bytes(), cfg["controller"], "controller")
        verify_bytes((gate / "tests.py").read_bytes(), cfg["tests"], "controller fixtures")
        raw = (gate / "RESTORATION.json").read_bytes()
        verify_bytes(raw, cfg["restoration"], "restoration manifest")
        manifest = strict_json(raw)
        restored_modules = validate_scope(manifest)
        require(cfg["scope"] == manifest["scope"], "configuration and restoration scope")
        require(shutil.which("zstd") is not None and sys.version_info >= (3, 12),
                "Python3.12 and zstd prerequisites")
        (output / "INPUTS.original.json").write_bytes(config_raw)
        (output / "RESTORATION.original.json").write_bytes(raw)
        token = os.environ.get("GH_TOKEN", "")
        require(token, "read-only repository token missing")
        basis_raw = (gate / "OFFICIAL_AUTHENTICATION_BASIS.json").read_bytes()
        verify_bytes(basis_raw, OFFICIAL_AUTHENTICATION_BASIS, "official authentication basis")
        basis = strict_json(basis_raw)
        (output / "OFFICIAL_AUTHENTICATION_BASIS.original.json").write_bytes(basis_raw)
        prior_result_raw = git_blob(PRIOR_OFFICIAL_RESULT, token)
        prior_auth_raw = git_blob(PRIOR_OFFICIAL_AUTHENTICATION, token)
        earlier_manifest = dict(basis)
        earlier_manifest["prior_official"] = basis["prior_official"]["previous_prior_official"]
        earlier_reuse = authenticate_reused_official(
            earlier_manifest, strict_json(prior_result_raw), strict_json(prior_auth_raw))
        current_result_raw = git_blob(CURRENT_OFFICIAL_RESULT, token)
        current_auth_raw = git_blob(CURRENT_OFFICIAL_AUTHENTICATION, token)
        result["authenticated_prior_official_originals"] = authenticate_current_official(
            basis, strict_json(current_result_raw), strict_json(current_auth_raw), earlier_reuse)
        result["reused_official_originals"] = select_official_originals(
            manifest, basis, result["authenticated_prior_official_originals"])
        (output / "PRIOR_OFFICIAL_RESULT.json").write_bytes(prior_result_raw)
        (output / "PRIOR_OFFICIAL_AUTHENTICATION.json").write_bytes(prior_auth_raw)
        (output / "CURRENT_OFFICIAL_RESULT.json").write_bytes(current_result_raw)
        (output / "CURRENT_OFFICIAL_AUTHENTICATION.json").write_bytes(current_auth_raw)
        atomic_json(output / "OFFICIAL_ORIGINAL_REUSE.json", result["reused_official_originals"])
        atomic_json(output / "HISTORICAL_FOUR_ORIGINAL_AUTHENTICATION.json",
                    result["authenticated_prior_official_originals"])
        source_root, old_library, new_library = work / "src", work / "original-lib", work / "new-lib"
        source_root.mkdir()
        old_library.mkdir()
        new_library.mkdir()
        for subject in manifest["subjects"]:
            data = (root / GATE / subject["stored_source"]).read_bytes()
            verify_bytes(data, subject["source"], "selected source")
            destination = source_root / module_file(subject["module"], ".lean")
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(data)
            evidence_source = output / "sources" / (subject["module"] + ".lean.txt")
            evidence_source.parent.mkdir(parents=True, exist_ok=True)
            evidence_source.write_bytes(data)
        for review in manifest["source_reviews"]:
            data = git_blob(review, token)
            path = output / "source-reviews" / (review["git_blob"] + ".json")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        result["late_original"] = authenticate_late_original(manifest, gate, output)
        result["recent_originals"] = authenticate_recent_originals(manifest, gate, output)
        result["historical_forward_original_row"] = HISTORICAL_FORWARD_ROW
        result["legacy_qualified_originals"] = []
        result["status"] = "RESTORING_ORIGINAL_IMPORTS"
        atomic_json(output / "RESULT.json", result)
        restore_started = time.monotonic()
        result["foundation"] = restore_foundation(manifest["foundation_bundle"], work, output,
                                                  old_library, token, restore_started + 1800)
        original_records = []
        recent_records = {row["module"]: row for row in result["recent_originals"]["objects"]}
        legacy_records = {row["module"]: row for row in LEGACY_QUALIFIED_ROWS}
        for row in manifest["original_objects"]:
            require(time.monotonic()-restore_started <= 1800, "original restoration wall limit")
            data = git_blob(row["transport"]["pin"], token)
            module = row["module"]
            if module in recent_records:
                recent = recent_records[module]
                require(recent["source"] == row["source"] and recent["object"] == row["object"] and
                        recent["transport"] == row["transport"],
                        "exact preauthenticated recent original import")
            elif module == LATE_MODULE:
                require(row == LATE_ORIGINAL_ROW, "exact previously authenticated Late original")
            else:
                require(legacy_records.get(module) == row, "exact unchanged legacy qualified original")
            original = decode_object(row["transport"], data, row["module"], row["object"], row["source"])
            copy_original(original, old_library / module_file(row["module"], ".olean"), row["object"])
            if module in recent_records:
                recent_records[module]["raw_decode_and_identity_verification"] = "EXACT_BEFORE_INSTALL"
                atomic_json(output / "RECENT_ORIGINAL_AUTHENTICATION.json", result["recent_originals"])
                if module == "P196.W20ScalarT240.ActualPrefixForward":
                    result["official_forward_original"] = {
                        "original": recent_records[module], "binding": FORWARD_PROVENANCE_BINDING,
                        "independent_release": FORWARD_PROVENANCE_REVIEW,
                        "historical_row": HISTORICAL_FORWARD_ROW,
                        "status": "OFFICIAL_PRODUCER_AND_IDENTICAL_RAW_OBJECT_VERIFIED_BEFORE_INSTALL",
                        "automatic_downstream_adoption": False,
                        "canonical_acceptance": False, "ledger_adoption": False}
                    atomic_json(output / "OFFICIAL_FORWARD_ORIGINAL_AUTHENTICATION.json",
                                result["official_forward_original"])
            elif module == LATE_MODULE:
                result["late_original"]["raw_decode_and_identity_verification"] = "EXACT_BEFORE_INSTALL"
                atomic_json(output / "LATE_ORIGINAL_AUTHENTICATION.json", result["late_original"])
            else:
                result["legacy_qualified_originals"].append({
                    "module": module, "basis_record": row,
                    "raw_decode_and_identity_verification": "EXACT_BEFORE_INSTALL",
                    "qualification_changed": False, "official_producer_inferred": False})
                atomic_json(output / "LEGACY_QUALIFIED_ORIGINALS.json", result["legacy_qualified_originals"])
            original_records.append({"module": row["module"], "source": row["source"],
                "object": row["object"], "transport": row["transport"]["pin"],
                "qualification": row["qualification"], "new_compile": False})
            atomic_json(output / "RESEARCH_RESTORATION.json",
                        {"status": "IN_PROGRESS", "restored": original_records})
        require(all(record["raw_decode_and_identity_verification"] == "EXACT_BEFORE_INSTALL"
                    for record in recent_records.values()) and len(recent_records) == 5,
                "all five selected recent raw identities exact before installation")
        result["recent_originals"]["status"] = "ALL_FIVE_SELECTED_ORIGINAL_RAW_IDENTITIES_EXACT_BEFORE_INSTALL"
        result["recent_originals"]["raw_decode_and_identity_verification"] = "EXACT_BEFORE_INSTALL"
        atomic_json(output / "RECENT_ORIGINAL_AUTHENTICATION.json", result["recent_originals"])
        actual_files = {p.relative_to(old_library).as_posix() for p in old_library.rglob("*") if p.is_file()}
        require(actual_files == {module_file(m, ".olean").as_posix() for m in restored_modules},
                "exact 31 restored import files")
        for path in old_library.rglob("*"):
            if path.is_dir():
                path.chmod(0o555)
        old_library.chmod(0o555)
        atomic_json(output / "RESEARCH_RESTORATION.json",
                    {"status": "EXACT_8_ORIGINALS_RESTORED", "restored": original_records,
                     "source_compiles": 0, "proof_replays": 0, "canonical_acceptance": False})
        result["restored_original_count"] = 31
        result["restored_recent_original_success_count"] = 5
        result["restored_legacy_qualified_original_count"] = 2
        result["restored_late_original_success_count"] = 1
        result["restored_prior_official_success_count"] = 0
        import_library = work / "import-lib"
        result["shared_import_root"] = prepare_shared_import_root(
            old_library, new_library, import_library, restored_modules, set(dict(SUBJECTS)))
        atomic_json(output / "IMPORT_ROOT.json", result["shared_import_root"])
        lean, toolchain = download_toolchain(cfg["toolchain"], work, output, token)
        result["toolchain"] = toolchain
        result["status"] = "VERIFYING_ELEVEN_FRESH18_SOURCES"
        atomic_json(output / "RESULT.json", result)
        env = dict(os.environ)
        env.pop("GH_TOKEN", None)
        env.pop("GITHUB_TOKEN", None)
        env["LEAN_PATH"] = str(import_library)
        passed = set()
        subject_names = set(dict(SUBJECTS))
        for index, subject in enumerate(manifest["subjects"]):
            row = result["subjects"][index]
            module = subject["module"]
            prerequisites = subject_names.intersection(manifest["imports"][module])
            if not prerequisites <= passed:
                row.update(status="BLOCKED_BY_FAILED_SUBJECT", unmet_dependencies=sorted(prerequisites-passed))
                atomic_json(output / "RESULT.json", result)
                continue
            relative = module_file(module, ".lean")
            source = source_root / relative
            require(not (new_library / module_file(module, ".olean")).exists(), "subject object already exists")
            object_path = new_library / module_file(module, ".olean")
            object_path.parent.mkdir(parents=True, exist_ok=True)
            verify_bytes(source.read_bytes(), subject["source"], "pre-invocation source")
            directory = output / "subjects" / module
            directory.mkdir(parents=True)
            row.update(status="OFFICIAL_INVOCATION_STARTED", source=subject["source"],
                       prior_status=subject["prior_status"],
                       source_changed=(subject["source"]["git_blob"] != PREVIOUS_SOURCE_PINS[module]))
            atomic_json(output / "RESULT.json", result)
            atomic_json(directory / "STARTED.json", row)
            process = run_process([str(lean), "-j1", "-o", str(object_path), relative.as_posix()],
                source_root, env, directory / "STDOUT.txt", directory / "STDERR.txt",
                1200, 6442450944, 67108864, 33554432)
            row["execution"] = process
            atomic_json(directory / "PROCESS.json", process)
            atomic_json(output / "RESULT.json", result)
            verify_bytes(source.read_bytes(), subject["source"], "post-invocation source")
            if process["returncode"] != 0 or process["termination"] is not None:
                row["status"] = "OFFICIAL_COMPILE_FAILED"
                if object_path.exists():
                    row["partial_object"] = pin_file(object_path)
                    shutil.copyfile(object_path, directory / "PARTIAL_UNACCEPTED.olean.bin")
                    object_path.unlink()
            else:
                require(object_path.is_file(), "successful compiler output missing")
                data = object_path.read_bytes()
                require(len(data) <= 67108864, "subject object size limit")
                row["object"] = pin_bytes(data)
                retained_object = directory / "ORIGINAL.olean.bin"
                shutil.copyfile(object_path, retained_object)
                require(pin_file(retained_object) == row["object"], "retained original object copy")
                retained_object.chmod(0o444)
                row["retained_original_object"] = row["object"]
                try:
                    audit = audit_axioms((directory / "STDOUT.txt").read_text(),
                                         module, subject["axiom_commands"])
                    object_path.chmod(0o444)
                    row.update(status="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS", axioms=audit)
                    passed.add(module)
                except BaseException as error:
                    if isinstance(error, (KeyboardInterrupt, SystemExit)) or (
                            isinstance(error, RuntimeError) and
                            str(error).startswith("controller interrupted by signal ")):
                        raise
                    passed.discard(module)
                    row.update(status="OFFICIAL_AXIOM_OUTPUT_REJECTED", audit_error=str(error))
                    object_path.unlink()
                atomic_json(directory / "ORIGINAL_OBJECT.json",
                            original_envelope(data, module, subject["source"], process))
            row["retained_log_copies"] = [
                emit_retained_text("stdout", module, directory / "STDOUT.txt", 2 * 1024 * 1024),
                emit_retained_text("stderr", module, directory / "STDERR.txt", 2 * 1024 * 1024)]
            if (directory / "ORIGINAL_OBJECT.json").is_file():
                row["retained_log_copies"].append(emit_retained_text(
                    "original_object_envelope", module, directory / "ORIGINAL_OBJECT.json",
                    8 * 1024 * 1024))
            atomic_json(directory / "EXECUTION.json", row)
            atomic_json(output / "RESULT.json", result)
        result["status"] = "FRESH18_ELEVEN_OFFICIAL_VERIFICATION_PASS" if len(passed) == 11 else "SUBJECT_FAILURES_PRESERVED"
        result["successful_subjects"] = sorted(passed)
        result["verified_original_cohort"] = sorted(passed | set(SELECTED_OFFICIAL_MODULES))
        result["native_invocations"] = sum("execution" in row for row in result["subjects"])
        exit_code = 0 if len(passed) == 11 else 1
    except BaseException as error:
        result["status"] = "STOPPED_WITH_PRESERVED_EVIDENCE"
        result["error"] = {"type": type(error).__name__, "message": str(error)}
        (output / "CONTROLLER_TRACEBACK.txt").write_text(traceback.format_exc())
    finally:
        for pid in tuple(ACTIVE):
            kill_group(pid)
        result["controller_elapsed_seconds"] = time.monotonic()-START
        result["github_metadata_or_retained_blob_requests"] = len(HTTP_CALLS)
        result["original_actions_artifact_downloads"] = 0
        result["permanent_intake_owner"] = "runtime_setup; one original outcome intake after this job"
        atomic_json(output / "HTTP_READS.json", HTTP_CALLS)
        atomic_json(output / "RESULT.json", result)
        encoded = base64.b64encode((output / "RESULT.json").read_bytes()).decode()
        require(len(encoded) <= 2 * 1024 * 1024, "result envelope limit")
        print("P196_FRESH18_ELEVEN_SOURCE_RESULT_BASE64=" + encoded, flush=True)
    return exit_code

if __name__ == "__main__":
    sys.exit(main())

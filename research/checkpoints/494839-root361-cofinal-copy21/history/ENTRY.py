def restore_root361_cofinal_copy(descriptor_pin, imports, ready, evidence_root,
                                  get_blob, api_json, download, token):
    """Copy twenty-one original objects without invoking Lean or a checker.

    The three callbacks have the unchanged bounded Guard17 interfaces.
    A separately reviewed activated runner must authorize this one-use entry.
    """
    global _STARTED, _READ_BLOB, _API_JSON, _DOWNLOAD, _TEXT_PINS, _TEXT_BYTES, _DONOR_IDS
    global ROOT, EVIDENCE, CONTEXT, TOKEN, M, PROVIDERS, PROVIDER_PINS, INITIAL_PROVIDER_MODULES
    if _STARTED:
        raise RuntimeError("This exact copy component is one-use; no automatic retry")
    _STARTED = True
    if not all(callable(x) for x in (get_blob, api_json, download)) or not token:
        raise RuntimeError("The reviewed read-only transport interfaces are required")
    _READ_BLOB, _API_JSON, _DOWNLOAD, TOKEN = get_blob, api_json, download, token
    descriptor_raw = get_blob(descriptor_pin)
    checked(descriptor_raw, descriptor_pin, "Exact frozen copy descriptor")
    descriptor = json.loads(descriptor_raw)
    pins = descriptor["text_pins"]
    if not isinstance(pins, list) or len(pins) != 67:
        raise RuntimeError("Exact original text-input catalogue differs")
    _TEXT_PINS = {}
    _TEXT_BYTES = {}
    for pin in pins:
        if (set(("git_blob", "bytes", "sha256")) - set(pin)
                or not re.fullmatch(r"[0-9a-f]{40}", pin["git_blob"])
                or not re.fullmatch(r"[0-9a-f]{64}", pin["sha256"])
                or type(pin["bytes"]) is not int or not 0 <= pin["bytes"] <= 8 * 1024**2
                or pin["git_blob"] in _TEXT_PINS):
            raise RuntimeError("Invalid or duplicated bounded immutable text input")
        _TEXT_PINS[pin["git_blob"]] = pin
    if descriptor["counts"] != {
            "closure_modules": 22, "copy_modules": 21, "reuse_existing_modules": 1,
            "accepted_archive_pairs": 3, "original_three_stage_pairs": 18, "donors": 19,
            "copied_object_bytes": 8934672, "outer_download_bytes": 135609467,
            "full_public_type_audits_granted": 0}:
        raise RuntimeError("Copy-only descriptor counts differ")
    if any(value != 0 for value in descriptor["execution"].values()):
        raise RuntimeError("No mathematical execution or publication belongs to this component")
    if descriptor["transport"] != {
            "metadata_requests": 19, "archive_redirect_requests": 19,
            "bounded_public_downloads": 19, "one_attempt_per_request": True,
            "no_signed_url_persistence": True, "no_authorization_on_redirect_download": True,
            "git_binary_requests": 0, "author_original_endpoint_requests": 0}:
        raise RuntimeError("The exact read-only original transport differs")
    CONTEXT = Path(imports).resolve()
    if not CONTEXT.is_dir():
        raise RuntimeError("The caller's already-restored import directory is absent")
    ROOT = Path(evidence_root).resolve()
    ROOT.mkdir(parents=True, exist_ok=False)
    EVIDENCE = ROOT / "evidence"
    EVIDENCE.mkdir(exist_ok=False)
    (EVIDENCE / "COPY_DESCRIPTOR.original.json").write_bytes(descriptor_raw)
    plan, PROVIDERS, M, by_module = validate_copy_descriptor(descriptor)
    foundation = by_module[descriptor["overlap"]["module"]]
    if foundation["module"] not in ready:
        raise RuntimeError("The exact already-qualified Foundation must be installed first")
    for kind in ("source", "object"):
        identity_fields_match(ready[foundation["module"]][kind], foundation[kind], "Existing Foundation " + kind)
    foundation_path = module_path(foundation["module"], ".olean")
    check_file(foundation_path, foundation["object"], "Already-installed exact Foundation")
    if any(module in ready or module_path(module, ".lean").exists() or module_path(module, ".olean").exists()
           for module in descriptor["copy_modules"]):
        raise RuntimeError("An exact copy target is already present; no replacement or replay")
    _DONOR_IDS = {d["artifact_id"] for d in PROVIDERS["donors"]}
    PROVIDER_PINS = {}
    INITIAL_PROVIDER_MODULES = set()
    receipts = {}
    for provider in PROVIDERS["compiled_proof_providers"]:
        receipts[provider["module"]] = validate_owned_receipt(provider)
    originals = EVIDENCE / "original-text"
    originals.mkdir(exist_ok=False)
    for sha, data in sorted(_TEXT_BYTES.items()):
        with (originals / (sha + ".txt")).open("xb") as stream:
            stream.write(data)
            stream.flush()
            os.fsync(stream.fileno())
    write_json("PREFLIGHT.json", {
        "status": "EXACT_21_ORIGINAL_PAIRS_AND_FOUNDATION_REUSE_QUALIFIED_FOR_COPY",
        "descriptor": descriptor_pin, "original_text_pins": [
            _TEXT_PINS[sha] for sha in sorted(_TEXT_BYTES)],
        "original_three_stage_receipts": len(receipts),
        "existing_foundation_object": foundation["object"],
        "source_compiler_invocations": 0, "provider_compiler_invocations": 0,
        "checker_invocations": 0, "imported_audit_invocations": 0})
    archives, restoration = {}, []
    accepted_modules = {p["module"] for p in PROVIDERS["accepted_pairs"]}
    try:
        for donor in PROVIDERS["donors"]:
            outer_path = download_exact_donor(donor)
            with zipfile.ZipFile(outer_path) as outer:
                if donor["kind"] == "ACTIONS_OUTER_ZIP_CONTAINING_INNER_PROVIDER_ZIP":
                    inner_path = ROOT / ("inner-" + donor["donor_id"] + ".zip")
                    unique_zip_member(outer, donor["inner_archive_member_suffix"], donor["inner_archive"], inner_path)
                    archives[donor["donor_id"]] = zipfile.ZipFile(inner_path)
                elif donor["kind"] == "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ":
                    inner_path = ROOT / ("inner-" + donor["donor_id"] + ".tar.gz")
                    unique_zip_member(outer, donor["inner_archive_member_suffix"], donor["inner_archive"], inner_path)
                    archives[donor["donor_id"]] = tarfile.open(inner_path, "r:gz")
                else:
                    raise RuntimeError("Unsupported immutable original donor")
        installed = {foundation["module"]}
        for module in descriptor["copy_modules"]:
            provider = by_module[module]
            if any(dep.startswith("P196.") and dep not in installed for dep in provider["imports"]):
                raise RuntimeError("A literal dependency is not installed in this exact cone")
            for dependency in provider["imports"]:
                if dependency.startswith("P196."):
                    check_file(module_path(dependency, ".olean"), by_module[dependency]["object"],
                               "Unchanged exact original dependency")
            archive = archives[provider["donor_id"]]
            if module in accepted_modules:
                source = unique_zip_member(archive, provider["source_member_suffix"], provider["source"])
                obj = unique_zip_member(archive, provider["object_member_suffix"], provider["object"])
                origin = {"kind": "UNCHANGED_ACCEPTED_PAIR",
                          "authority": provider["accepted_authority"],
                          "donor_id": provider["donor_id"], "no_compile": True, "no_replay": True,
                          "full_public_type_audits_granted": 0}
            else:
                source, obj = original_compile_payload(provider, receipts[module], archive)
                origin = {
                    "kind": "UNCHANGED_ORIGINAL_THREE_GATE_PASS",
                    "receipt": provider["receipt"], "runtime_receipt": provider["runtime_receipt"],
                    "literal_recorded_status": provider["recorded_status"],
                    "compile_artifact": provider["compile_artifact"],
                    "official_checker_claim": provider["official_checker_claim"],
                    "verification_scope": provider.get("verification_scope", "PUBLIC_THEOREM_AUDITS"),
                    "source_inline_audit_count": len(provider["exact_ordered_audit_names"]),
                    "imported_api_type_checks": provider.get("imported_type_check_names", []),
                    "full_public_type_audits_granted": 0,
                    "no_compile": True, "no_replay": True}
            row = install_provider(module, source, obj, provider["source"], provider["object"],
                                   provider["imports"], origin)
            module_path(module, ".lean").chmod(0o444)
            module_path(module, ".olean").chmod(0o444)
            restoration.append(row)
            installed.add(module)
    finally:
        for archive in archives.values():
            archive.close()
    if (len(PROVIDER_PINS) != 21 or len(INITIAL_PROVIDER_MODULES) != 21
            or [row["module"] for row in restoration] != descriptor["copy_modules"]
            or sum(row["object"]["bytes"] for row in restoration) != 8934672):
        raise RuntimeError("The exact twenty-one copied original pairs are incomplete")
    assert_provider_integrity()
    check_file(foundation_path, foundation["object"], "Existing Foundation remains unchanged")
    updated = dict(ready)
    for row in restoration:
        updated[row["module"]] = {
            "source": row["source"], "object": row["object"],
            "origin": "ROOT361_ORIGINAL_QUALIFIED_OBJECT_COPIED",
            "original_verification": row["origin"],
            "new_full_public_type_audits": 0}
    write_json("ROOT361_COPY_RESULT.json", {
        "schema": "P196_ROOT494839_ROOT361_COFINAL_COPY_RESULT_V1",
        "status": "EXACT_ORIGINAL_OBJECTS_COPIED_WITH_RETAINED_QUALIFICATION",
        "descriptor": descriptor_pin, "installed": restoration,
        "reused_foundation": {"module": foundation["module"], "source": foundation["source"],
                             "object": foundation["object"],
                             "verification_scope": foundation["verification_scope"],
                             "recompiled": False, "copied_again": False},
        "copied_modules": 21, "copied_object_bytes": 8934672,
        "source_compiler_invocations": 0, "provider_compiler_invocations": 0,
        "checker_invocations": 0, "imported_audit_invocations": 0,
        "new_full_public_type_audits": 0, "source_entry_claims": 0,
        "git_writes": 0, "original_metadata_reads": 19,
        "original_archive_downloads": 19, "original_archive_retries": 0})
    return updated, restoration

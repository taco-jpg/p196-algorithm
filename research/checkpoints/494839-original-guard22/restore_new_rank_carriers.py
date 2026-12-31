def restore_new_rank_carriers(m, imports, ready):
    """First-copy the exact three reviewed rank carriers; any failure stops source entry."""
    component=m["copy_only_carrier_import"]
    helper=get_blob(component["helper"])
    folder=OUT/"control_components";folder.mkdir(exist_ok=True)
    helper_path=folder/"copy_only_carrier_import.py"
    with helper_path.open("xb") as stream:
        stream.write(helper);stream.flush();os.fsync(stream.fileno())
    check(helper_path.read_bytes(),component["helper"],"Exact reviewed first-copy helper")
    namespace={"__name__":"p196_guard22_copy_only_rank_carriers","__file__":str(helper_path)}
    exec(compile(helper.decode("utf-8"),str(helper_path),"exec"),namespace)
    require(namespace["DESCRIPTOR_PIN"]==component["descriptor"] and
            list(namespace["ARTIFACT_IDS"])==component["artifact_ids"],
            "Exact reviewed first-copy entry and artifact allowlist")
    evidence=OUT/component["evidence_directory"]
    require(evidence.parent==OUT and not evidence.exists(),
            "Fresh first-copy evidence root is directly inside OUT")
    original_ready={name:dict(row) for name,row in ready.items()}
    new_ready,records=namespace["restore_rank_carriers"](
        component["descriptor"],imports,ready,evidence,get_blob,api_json,download,TOKEN,m["runtime"])
    require(new_ready is ready and len(records)==3 and len(ready)==48 and
            all(ready[name]==row for name,row in original_ready.items()) and
            [r["module"] for r in records]==component["modules"] and
            sum(r["object"]["bytes"] for r in records)==469792,
            "Exactly three original objects added; every old qualification remains unchanged")
    result_path=evidence/"COPY_ONLY_CARRIER_IMPORT_RESULT.json"
    result_raw=result_path.read_bytes();result=json.loads(result_raw)
    expected_counts={
        "new_external_archive_acquisition_attempts":3,
        "artifact_metadata_requests":3,"artifact_redirect_requests":3,
        "bounded_public_download_attempts":3,"new_external_archive_acquisitions":3,
        "providers_installed":3,"existing_guard_1_through_21_endpoint_rereads":0,
        "source_compiler_invocations":0,"provider_compiler_invocations":0,
        "imported_type_audit_invocations":0,"official_checker_invocations":0,
        "refs_written":0,"new_full_public_type_credit":0}
    require(result["schema"]=="P196_GUARD22_COPY_ONLY_CARRIER_IMPORT_RESULT_V1" and
            result["status"]=="COMPLETE_EXACT_COPY_ONLY" and
            result["descriptor"]==component["descriptor"] and
            result["copies"]==records and result["counts"]==expected_counts and
            result["artifact_ids_started"]==component["artifact_ids"] and
            result["failure_class"] is None,
            "Complete first-copy accounting before any selected source process")
    for row in records:
        path=evidence/row["retained_object_path"]
        require(path.is_relative_to(evidence/"objects") and
                str(path.relative_to(OUT)) not in PRIOR_CARRIER_ALLOWLIST and
                row["new_object_cloud_bytes_must_be_emitted"] is True,
                "The new rank object cannot enter the old-payload omission allowlist")
        check(path.read_bytes(),row["object"],"Retained new rank object")
        check((imports/(row["module"].replace(".","/")+".olean")).read_bytes(),
              row["object"],"Installed original rank object")
    emit_cloud_files(evidence)
    for row in records:
        name=str((evidence/row["retained_object_path"]).relative_to(OUT))
        require(name in EMITTED_CLOUD_FILES and name not in OMITTED_PRIOR_CLOUD_FILES,
                "Every newly acquired rank object is fully cloud-emitted before source entry")
    locator={"path":str(result_path.relative_to(OUT)),
             "pin":{"git_blob":blobsha(result_raw),"bytes":len(result_raw),"sha256":sha(result_raw)}}
    return ready,records,locator,result["counts"]


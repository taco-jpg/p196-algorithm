def finalize_prior_cloud_inventory():
    """Record only physically retained exact prior payloads; all fresh payloads use the original emitter."""
    expected=[{"path":name,"pin":pin} for name,pin in sorted(PRIOR_CARRIER_ALLOWLIST.items())]
    retained=[]
    for name,pin in sorted(OMITTED_PRIOR_CLOUD_FILES.items()):
        require(name in PRIOR_CARRIER_ALLOWLIST and
                PRIOR_CARRIER_ALLOWLIST[name]==pin and name not in EMITTED_CLOUD_FILES,
                "Only exact prior payloads are omitted")
        path=OUT/name
        require(path.is_file(),"Omitted payload remains in the uploaded artifact")
        check(path.read_bytes(),pin,"Final retained prior payload "+name)
        retained.append({"path":name,"pin":pin})
    catalogue=None
    if PRIOR_CARRIER_CATALOG_PIN is not None:
        path=OUT/"prior_object_carriers/CARRIER_CATALOG.json"
        check(path.read_bytes(),PRIOR_CARRIER_CATALOG_PIN,"Exact emitted carrier catalogue")
        require("prior_object_carriers/CARRIER_CATALOG.json" in EMITTED_CLOUD_FILES,
                "Catalogue metadata is emitted in full")
        catalogue={"path":"prior_object_carriers/CARRIER_CATALOG.json",
                   "pin":PRIOR_CARRIER_CATALOG_PIN}
    missing=[row["path"] for row in expected if row["path"] not in OMITTED_PRIOR_CLOUD_FILES]
    first_copy={"configured":CURRENT_MANIFEST is not None,"complete":False,
        "expected_new_objects":3,"retained_and_fully_emitted":[],"object_count":0,
        "object_bytes":0,"result":None,"scope":"NEW_FIRST_CARRIER_OBJECTS_FULL_CLOUD_BYTES"}
    result_path=OUT/"COPY_ONLY_CARRIER_IMPORT/COPY_ONLY_CARRIER_IMPORT_RESULT.json"
    if result_path.is_file():
        result_raw=result_path.read_bytes();result=json.loads(result_raw)
        require(result["schema"]=="P196_GUARD22_COPY_ONLY_CARRIER_IMPORT_RESULT_V1",
                "Exact first-copy result schema")
        first_copy["result"]={"path":str(result_path.relative_to(OUT)),
            "pin":{"git_blob":blobsha(result_raw),"bytes":len(result_raw),"sha256":sha(result_raw)}}
        require(str(result_path.relative_to(OUT)) in EMITTED_CLOUD_FILES,
                "First-copy accounting is fully emitted")
        for row in result["copies"]:
            path=OUT/"COPY_ONLY_CARRIER_IMPORT"/row["retained_object_path"]
            name=str(path.relative_to(OUT))
            require(path.is_relative_to(OUT/"COPY_ONLY_CARRIER_IMPORT/objects") and
                    name not in PRIOR_CARRIER_ALLOWLIST and name not in OMITTED_PRIOR_CLOUD_FILES and
                    name in EMITTED_CLOUD_FILES,"New first-copy object is not a prior cloud omission")
            check(path.read_bytes(),row["object"],"Final full-emitted new external object")
            first_copy["retained_and_fully_emitted"].append(
                {"module":row["module"],"path":name,"pin":row["object"]})
        first_copy["object_count"]=len(first_copy["retained_and_fully_emitted"])
        first_copy["object_bytes"]=sum(r["pin"]["bytes"] for r in first_copy["retained_and_fully_emitted"])
        first_copy["complete"]=(result["status"]=="COMPLETE_EXACT_COPY_ONLY" and
            first_copy["object_count"]==3 and first_copy["object_bytes"]==469792)
        if result["status"]=="COMPLETE_EXACT_COPY_ONLY":
            require(first_copy["complete"],"All three completed first-copy objects retained and emitted")
    save(OUT/"CLOUD_CARRIER_INVENTORY.json",{
        "schema":"P196_GUARD22_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1",
        "task":TASK,"run_id":int(os.environ["GITHUB_RUN_ID"]),"head":os.environ["GITHUB_SHA"],
        "scope":"PRIOR_PROVIDER_PAYLOADS_ONLY","catalogue":catalogue,
        "configured":PRIOR_CARRIER_CATALOG_PIN is not None,
        "complete":PRIOR_CARRIER_CATALOG_PIN is not None and not missing,
        "expected":expected,"retained_and_omitted":retained,"missing":missing,
        "expected_count":len(expected),"omitted_count":len(retained),
        "omitted_payload_bytes":sum(row["pin"]["bytes"] for row in retained),
        "artifact_retention":True,"new_source_type_object_payloads_omitted":0,
        "first_carrier_import":first_copy,
        "source_or_provider_or_type_execution":0})
    evidence=OUT/"control_evidence"
    shutil.copyfile(OUT/"CLOUD_CARRIER_INVENTORY.json",evidence/"CLOUD_CARRIER_INVENTORY.json")
    emit_cloud_files(evidence)


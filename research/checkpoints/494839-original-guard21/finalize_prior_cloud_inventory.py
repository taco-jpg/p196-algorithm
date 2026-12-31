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
    save(OUT/"CLOUD_CARRIER_INVENTORY.json",{
        "schema":"P196_GUARD21_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1",
        "task":TASK,"run_id":int(os.environ["GITHUB_RUN_ID"]),"head":os.environ["GITHUB_SHA"],
        "scope":"PRIOR_PROVIDER_PAYLOADS_ONLY","catalogue":catalogue,
        "configured":PRIOR_CARRIER_CATALOG_PIN is not None,
        "complete":PRIOR_CARRIER_CATALOG_PIN is not None and not missing,
        "expected":expected,"retained_and_omitted":retained,"missing":missing,
        "expected_count":len(expected),"omitted_count":len(retained),
        "omitted_payload_bytes":sum(row["pin"]["bytes"] for row in retained),
        "artifact_retention":True,"new_source_type_object_payloads_omitted":0,
        "source_or_provider_or_type_execution":0})
    evidence=OUT/"control_evidence"
    shutil.copyfile(OUT/"CLOUD_CARRIER_INVENTORY.json",evidence/"CLOUD_CARRIER_INVENTORY.json")
    emit_cloud_files(evidence)


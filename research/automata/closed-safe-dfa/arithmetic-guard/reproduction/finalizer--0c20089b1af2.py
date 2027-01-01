def finalize_prior_cloud_inventory():
    expected=[{"path":name,"pin":pin} for name,pin in sorted(PRIOR_CARRIER_ALLOWLIST.items())]
    retained=[]
    for name,pin in sorted(OMITTED_PRIOR_CLOUD_FILES.items()):
        require(name in PRIOR_CARRIER_ALLOWLIST and PRIOR_CARRIER_ALLOWLIST[name]==pin and
            name not in EMITTED_CLOUD_FILES,"Only exact prior binary payloads are omitted")
        path=OUT/name
        require(path.is_file(),"Omitted prior payload remains in the artifact")
        check(path.read_bytes(),pin,"Final retained prior payload")
        retained.append({"path":name,"pin":pin})
    catalogue=None
    if PRIOR_CARRIER_CATALOG_PIN is not None:
        path=OUT/"prior_object_carriers/CARRIER_CATALOG.json"
        check(path.read_bytes(),PRIOR_CARRIER_CATALOG_PIN,"Exact emitted saved38 catalogue")
        require("prior_object_carriers/CARRIER_CATALOG.json" in EMITTED_CLOUD_FILES,
            "Prior catalogue is emitted in full")
        catalogue={"path":"prior_object_carriers/CARRIER_CATALOG.json","pin":PRIOR_CARRIER_CATALOG_PIN}
    adopted=None
    if CURRENT_MANIFEST is not None:
        spec=CURRENT_MANIFEST["adopted_guard25_retention"]
        path=OUT/spec["path"];retained_new=path.is_file()
        if retained_new: check(path.read_bytes(),spec["pin"],"Final retained admitted RunPairing object")
        emitted_new=spec["path"] in EMITTED_CLOUD_FILES
        require(spec["path"] not in PRIOR_CARRIER_ALLOWLIST and
            spec["path"] not in OMITTED_PRIOR_CLOUD_FILES,
            "The additional saved object never enters the original38 omission allowlist")
        result_path=OUT/"RESTORED_ADOPTED_GUARD25.json";result_pin=None
        if result_path.is_file():
            result_raw=result_path.read_bytes();result=json.loads(result_raw)
            require(result["schema"]=="P196_GUARD26_ADOPTED_GUARD25_COPY_RESULT_V1" and
                result["status"]=="COMPLETE_EXACT_COPY_ONLY" and
                result["descriptor"]==CURRENT_MANIFEST["adopted_guard25_descriptor"] and
                result["retained_and_fully_emitted"]==[spec] and
                result["new_source_provider_or_type_invocations"]==0 and
                result["new_external_archive_acquisitions"]==0,
                "Exact additive saved-object copy result")
            result_pin={"git_blob":blobsha(result_raw),"bytes":len(result_raw),"sha256":sha(result_raw)}
        adopted={**spec,"retained":retained_new,"fully_emitted":emitted_new,
            "copy_result":result_pin,"complete":retained_new and emitted_new and result_pin is not None}
    adopted26=None
    if CURRENT_MANIFEST is not None:
        spec=CURRENT_MANIFEST["adopted_guard26_retention"]
        path=OUT/spec["path"];retained_new=path.is_file()
        if retained_new: check(path.read_bytes(),spec["pin"],"Final retained admitted RunControl object")
        emitted_new=spec["path"] in EMITTED_CLOUD_FILES
        require(spec["path"] not in PRIOR_CARRIER_ALLOWLIST and
            spec["path"] not in OMITTED_PRIOR_CLOUD_FILES,
            "The second additional saved object never enters the original38 omission allowlist")
        result_path=OUT/"RESTORED_ADOPTED_GUARD26.json";result_pin=None
        if result_path.is_file():
            result_raw=result_path.read_bytes();result=json.loads(result_raw)
            require(result["schema"]=="P196_GUARD27_ADOPTED_GUARD26_COPY_RESULT_V1" and
                result["status"]=="COMPLETE_EXACT_COPY_ONLY" and
                result["descriptor"]==CURRENT_MANIFEST["adopted_guard26_descriptor"] and
                result["retained_and_fully_emitted"]==[spec] and
                result["new_source_provider_or_type_invocations"]==0 and
                result["new_external_archive_acquisitions"]==0,
                "Exact additive saved-object copy result")
            result_pin={"git_blob":blobsha(result_raw),"bytes":len(result_raw),"sha256":sha(result_raw)}
        adopted26={**spec,"retained":retained_new,"fully_emitted":emitted_new,
            "copy_result":result_pin,"complete":retained_new and emitted_new and result_pin is not None}
    adopted27=None
    if CURRENT_MANIFEST is not None:
        spec=CURRENT_MANIFEST["adopted_guard27_retention"]
        path=OUT/spec["path"];retained_new=path.is_file()
        if retained_new: check(path.read_bytes(),spec["pin"],"Final retained admitted ProfileFragments object")
        emitted_new=spec["path"] in EMITTED_CLOUD_FILES
        require(spec["path"] not in PRIOR_CARRIER_ALLOWLIST and
            spec["path"] not in OMITTED_PRIOR_CLOUD_FILES,
            "The third additional saved object never enters the original38 omission allowlist")
        result_path=OUT/"RESTORED_ADOPTED_GUARD27.json";result_pin=None
        if result_path.is_file():
            result_raw=result_path.read_bytes();result=json.loads(result_raw)
            require(result["schema"]=="P196_GUARD28_ADOPTED_GUARD27_COPY_RESULT_V1" and
                result["status"]=="COMPLETE_EXACT_COPY_ONLY" and
                result["descriptor"]==CURRENT_MANIFEST["adopted_guard27_descriptor"] and
                result["retained_and_fully_emitted"]==[spec] and
                result["new_source_provider_or_type_invocations"]==0 and
                result["new_external_archive_acquisitions"]==0,
                "Exact additive saved-object copy result")
            result_pin={"git_blob":blobsha(result_raw),"bytes":len(result_raw),"sha256":sha(result_raw)}
        adopted27={**spec,"retained":retained_new,"fully_emitted":emitted_new,
            "copy_result":result_pin,"complete":retained_new and emitted_new and result_pin is not None}
    adopted28=None
    if CURRENT_MANIFEST is not None:
        spec=CURRENT_MANIFEST["adopted_guard28_retention"]
        path=OUT/spec["path"];retained_new=path.is_file()
        if retained_new: check(path.read_bytes(),spec["pin"],"Final retained admitted PhysicalProfileSuccessor object")
        emitted_new=spec["path"] in EMITTED_CLOUD_FILES
        require(spec["path"] not in PRIOR_CARRIER_ALLOWLIST and
            spec["path"] not in OMITTED_PRIOR_CLOUD_FILES,
            "The fourth additional saved object never enters the original38 omission allowlist")
        result_path=OUT/"RESTORED_ADOPTED_GUARD28.json";result_pin=None
        if result_path.is_file():
            result_raw=result_path.read_bytes();result=json.loads(result_raw)
            require(result["schema"]=="P196_GUARD29_ADOPTED_GUARD28_COPY_RESULT_V1" and
                result["status"]=="COMPLETE_EXACT_COPY_ONLY" and
                result["descriptor"]==CURRENT_MANIFEST["adopted_guard28_descriptor"] and
                result["retained_and_fully_emitted"]==[spec] and
                result["new_source_provider_or_type_invocations"]==0 and
                result["new_external_archive_acquisitions"]==0,
                "Exact additive saved-object copy result")
            result_pin={"git_blob":blobsha(result_raw),"bytes":len(result_raw),"sha256":sha(result_raw)}
        adopted28={**spec,"retained":retained_new,"fully_emitted":emitted_new,
            "copy_result":result_pin,"complete":retained_new and emitted_new and result_pin is not None}
    affine=None
    if CURRENT_MANIFEST is not None:
        specs=CURRENT_MANIFEST["saved_affine_retention"];rows=[]
        for spec in specs:
            path=OUT/spec["path"];kept=path.is_file()
            if kept: check(path.read_bytes(),spec["pin"],"Final retained affine object")
            emitted=spec["path"] in EMITTED_CLOUD_FILES
            require(spec["path"] not in PRIOR_CARRIER_ALLOWLIST and
                spec["path"] not in OMITTED_PRIOR_CLOUD_FILES,
                "Five affine objects remain outside the original38 omission allowlist")
            rows.append({**spec,"retained":kept,"fully_emitted":emitted})
        result_path=OUT/"RESTORED_SAVED_AFFINE.json";result_pin=None
        if result_path.is_file():
            result_raw=result_path.read_bytes();result=json.loads(result_raw)
            require(result["schema"]=="P196_GUARD29_SAVED_AFFINE_COPY_RESULT_V1" and
                result["status"]=="COMPLETE_EXACT_COPY_ONLY" and
                result["descriptor"]==CURRENT_MANIFEST["saved_affine_descriptor"] and
                [r["retained_and_fully_emitted"] for r in result["copies"]]==specs and
                result["new_source_provider_or_type_invocations"]==0 and
                result["new_external_archive_acquisitions"]==0,
                "Exact separately admitted affine copy result")
            result_pin={"git_blob":blobsha(result_raw),"bytes":len(result_raw),"sha256":sha(result_raw)}
        affine={"objects":rows,"copy_result":result_pin,"complete":len(rows)==5 and
            all(r["retained"] and r["fully_emitted"] for r in rows) and result_pin is not None}
    adopted30=None
    if CURRENT_MANIFEST is not None:
        specs=CURRENT_MANIFEST["adopted_guard30_retention"];rows=[]
        for spec in specs:
            path=OUT/spec["path"];kept=path.is_file()
            if kept: check(path.read_bytes(),spec["pin"],"Final retained original30 admitted object")
            emitted=spec["path"] in EMITTED_CLOUD_FILES
            require(spec["path"] not in PRIOR_CARRIER_ALLOWLIST and
                spec["path"] not in OMITTED_PRIOR_CLOUD_FILES,
                "Two original30 objects remain outside the original38 omission allowlist")
            rows.append({**spec,"retained":kept,"fully_emitted":emitted})
        result_path=OUT/"RESTORED_ADOPTED_GUARD30.json";result_pin=None
        if result_path.is_file():
            result_raw=result_path.read_bytes();result=json.loads(result_raw)
            require(result["schema"]=="P196_GUARD31_ADOPTED_GUARD30_COPY_RESULT_V1" and
                result["status"]=="COMPLETE_EXACT_COPY_ONLY" and
                result["descriptor"]==CURRENT_MANIFEST["adopted_guard30_descriptor"] and
                result["retained_and_fully_emitted"]==specs and
                [r["retained_and_fully_emitted"] for r in result["copies"]]==specs and
                result["original_qualification_scope_unchanged"] is True and
                result["new_source_provider_or_type_invocations"]==0 and
                result["new_external_archive_acquisitions"]==0,
                "Exact two admitted original30 object copy result")
            result_pin={"git_blob":blobsha(result_raw),"bytes":len(result_raw),"sha256":sha(result_raw)}
        adopted30={"objects":rows,"copy_result":result_pin,"complete":len(rows)==2 and
            sum(r["pin"]["bytes"] for r in rows)==536560 and
            all(r["retained"] and r["fully_emitted"] for r in rows) and result_pin is not None}
    adopted31=None
    if CURRENT_MANIFEST is not None:
        specs=CURRENT_MANIFEST["adopted_guard31_retention"];rows=[]
        for spec in specs:
            path=OUT/spec["path"];kept=path.is_file()
            if kept: check(path.read_bytes(),spec["pin"],"Final retained original31 admitted object")
            emitted=spec["path"] in EMITTED_CLOUD_FILES
            require(spec["path"] not in PRIOR_CARRIER_ALLOWLIST and
                spec["path"] not in OMITTED_PRIOR_CLOUD_FILES,
                "The original31 object remains outside the original38 omission allowlist")
            rows.append({**spec,"retained":kept,"fully_emitted":emitted})
        result_path=OUT/"RESTORED_ADOPTED_GUARD31.json";result_pin=None
        if result_path.is_file():
            result_raw=result_path.read_bytes();result=json.loads(result_raw)
            require(result["schema"]=="P196_GUARD32_ADOPTED_GUARD31_COPY_RESULT_V1" and
                result["status"]=="COMPLETE_EXACT_COPY_ONLY" and
                result["descriptor"]==CURRENT_MANIFEST["adopted_guard31_descriptor"] and
                result["retained_and_fully_emitted"]==specs and
                [r["retained_and_fully_emitted"] for r in result["copies"]]==specs and
                result["original_qualification_scope_unchanged"] is True and
                result["new_source_provider_or_type_invocations"]==0 and
                result["new_external_archive_acquisitions"]==0,
                "Exact one admitted original31 object copy result")
            result_pin={"git_blob":blobsha(result_raw),"bytes":len(result_raw),"sha256":sha(result_raw)}
        adopted31={"objects":rows,"copy_result":result_pin,"complete":len(rows)==1 and
            sum(r["pin"]["bytes"] for r in rows)==544112 and
            all(r["retained"] and r["fully_emitted"] for r in rows) and result_pin is not None}
    adopted32=None
    if CURRENT_MANIFEST is not None:
        specs=CURRENT_MANIFEST["adopted_guard32_retention"];rows=[]
        for spec in specs:
            path=OUT/spec["path"];kept=path.is_file()
            if kept: check(path.read_bytes(),spec["pin"],"Final retained original32 admitted object")
            emitted=spec["path"] in EMITTED_CLOUD_FILES
            require(spec["path"] not in PRIOR_CARRIER_ALLOWLIST and
                spec["path"] not in OMITTED_PRIOR_CLOUD_FILES,
                "The four original32 objects remain outside the original38 omission allowlist")
            rows.append({**spec,"retained":kept,"fully_emitted":emitted})
        result_path=OUT/"RESTORED_ADOPTED_GUARD32.json";result_pin=None
        if result_path.is_file():
            result_raw=result_path.read_bytes();result=json.loads(result_raw)
            require(result["schema"]=="P196_GUARD33_ADOPTED_GUARD32_COPY_RESULT_V1" and
                result["status"]=="COMPLETE_EXACT_COPY_ONLY" and
                result["descriptor"]==CURRENT_MANIFEST["adopted_guard32_descriptor"] and
                result["retained_and_fully_emitted"]==specs and
                [r["retained_and_fully_emitted"] for r in result["copies"]]==specs and
                result["original_qualification_scope_unchanged"] is True and
                result["new_source_provider_or_type_invocations"]==0 and
                result["new_external_archive_acquisitions"]==0,
                "Exact four admitted original32 objects copy result")
            result_pin={"git_blob":blobsha(result_raw),"bytes":len(result_raw),"sha256":sha(result_raw)}
        adopted32={"objects":rows,"copy_result":result_pin,"complete":len(rows)==4 and
            sum(r["pin"]["bytes"] for r in rows)==2132680 and
            all(r["retained"] and r["fully_emitted"] for r in rows) and result_pin is not None}
    adopted34=None
    if CURRENT_MANIFEST is not None:
        specs=CURRENT_MANIFEST["adopted_guard34_retention"];rows=[]
        for spec in specs:
            path=OUT/spec["path"];kept=path.is_file()
            if kept: check(path.read_bytes(),spec["pin"],"Final retained original34 admitted object")
            emitted=spec["path"] in EMITTED_CLOUD_FILES
            require(spec["path"] not in PRIOR_CARRIER_ALLOWLIST and
                spec["path"] not in OMITTED_PRIOR_CLOUD_FILES,
                "The four original34 objects remain outside the original38 omission allowlist")
            rows.append({**spec,"retained":kept,"fully_emitted":emitted})
        result_path=OUT/"RESTORED_ADOPTED_GUARD34.json";result_pin=None
        if result_path.is_file():
            result_raw=result_path.read_bytes();result=json.loads(result_raw)
            require(result["schema"]=="P196_GUARD35_ADOPTED_GUARD34_COPY_RESULT_V1" and
                result["status"]=="COMPLETE_EXACT_COPY_ONLY" and
                result["descriptor"]==CURRENT_MANIFEST["adopted_guard34_descriptor"] and
                result["retained_and_fully_emitted"]==specs and
                [r["retained_and_fully_emitted"] for r in result["copies"]]==specs and
                result["original_qualification_scope_unchanged"] is True and
                result["new_source_provider_or_type_invocations"]==0 and
                result["new_external_archive_acquisitions"]==0,
                "Exact four admitted original34 objects copy result")
            result_pin={"git_blob":blobsha(result_raw),"bytes":len(result_raw),"sha256":sha(result_raw)}
        adopted34={"objects":rows,"copy_result":result_pin,"complete":len(rows)==4 and
            sum(r["pin"]["bytes"] for r in rows)==1188328 and
            all(r["retained"] and r["fully_emitted"] for r in rows) and result_pin is not None}
    adopted36=None
    if CURRENT_MANIFEST is not None:
        specs=CURRENT_MANIFEST["adopted_guard36_retention"];rows=[]
        for spec in specs:
            path=OUT/spec["path"];kept=path.is_file()
            if kept: check(path.read_bytes(),spec["pin"],"Final retained original36 admitted object")
            emitted=spec["path"] in EMITTED_CLOUD_FILES
            require(spec["path"] not in PRIOR_CARRIER_ALLOWLIST and
                spec["path"] not in OMITTED_PRIOR_CLOUD_FILES,
                "The one original36 objects remain outside the original38 omission allowlist")
            rows.append({**spec,"retained":kept,"fully_emitted":emitted})
        result_path=OUT/"RESTORED_ADOPTED_GUARD36.json";result_pin=None
        if result_path.is_file():
            result_raw=result_path.read_bytes();result=json.loads(result_raw)
            require(result["schema"]=="P196_GUARD37_ADOPTED_GUARD36_COPY_RESULT_V1" and
                result["status"]=="COMPLETE_EXACT_COPY_ONLY" and
                result["descriptor"]==CURRENT_MANIFEST["adopted_guard36_descriptor"] and
                result["retained_and_fully_emitted"]==specs and
                [r["retained_and_fully_emitted"] for r in result["copies"]]==specs and
                result["original_qualification_scope_unchanged"] is True and
                result["new_source_provider_or_type_invocations"]==0 and
                result["new_external_archive_acquisitions"]==0,
                "Exact one admitted original36 objects copy result")
            result_pin={"git_blob":blobsha(result_raw),"bytes":len(result_raw),"sha256":sha(result_raw)}
        adopted36={"objects":rows,"copy_result":result_pin,"complete":len(rows)==1 and
            sum(r["pin"]["bytes"] for r in rows)==278872 and
            all(r["retained"] and r["fully_emitted"] for r in rows) and result_pin is not None}
    adopted37=None
    if CURRENT_MANIFEST is not None:
        specs=CURRENT_MANIFEST["adopted_guard37_retention"];rows=[]
        for spec in specs:
            path=OUT/spec["path"];kept=path.is_file()
            if kept: check(path.read_bytes(),spec["pin"],"Final retained original37 admitted object")
            emitted=spec["path"] in EMITTED_CLOUD_FILES
            require(spec["path"] not in PRIOR_CARRIER_ALLOWLIST and
                spec["path"] not in OMITTED_PRIOR_CLOUD_FILES,
                "The eighteen original37 objects remain outside the original38 omission allowlist")
            rows.append({**spec,"retained":kept,"fully_emitted":emitted})
        result_path=OUT/"RESTORED_ADOPTED_GUARD37.json";result_pin=None
        if result_path.is_file():
            result_raw=result_path.read_bytes();result=json.loads(result_raw)
            require(result["schema"]=="P196_GUARD38_ADOPTED_GUARD37_COPY_RESULT_V1" and
                result["status"]=="COMPLETE_EXACT_COPY_ONLY" and
                result["descriptor"]==CURRENT_MANIFEST["adopted_guard37_descriptor"] and
                result["retained_and_fully_emitted"]==specs and
                [r["retained_and_fully_emitted"] for r in result["copies"]]==specs and
                result["original_qualification_scope_unchanged"] is True and
                result["new_source_provider_or_type_invocations"]==0 and
                result["new_external_archive_acquisitions"]==0,
                "Exact eighteen admitted original37 objects copy result")
            result_pin={"git_blob":blobsha(result_raw),"bytes":len(result_raw),"sha256":sha(result_raw)}
        adopted37={"objects":rows,"copy_result":result_pin,"complete":len(rows)==18 and
            sum(r["pin"]["bytes"] for r in rows)==9004424 and
            all(r["retained"] and r["fully_emitted"] for r in rows) and result_pin is not None}
    missing=[r["path"] for r in expected if r["path"] not in OMITTED_PRIOR_CLOUD_FILES]
    save(OUT/"CLOUD_CARRIER_INVENTORY.json",{
        "schema":"P196_GUARD38_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1",
        "task":TASK,"run_id":int(os.environ["GITHUB_RUN_ID"]),"head":os.environ["GITHUB_SHA"],
        "scope":"PRIOR38_PROVIDER_PAYLOADS_ONLY","catalogue":catalogue,
        "configured":PRIOR_CARRIER_CATALOG_PIN is not None,
        "complete":PRIOR_CARRIER_CATALOG_PIN is not None and not missing and adopted is not None and adopted["complete"] and
            adopted26 is not None and adopted26["complete"] and adopted27 is not None and adopted27["complete"] and
            adopted28 is not None and adopted28["complete"] and affine is not None and affine["complete"] and
            adopted30 is not None and adopted30["complete"] and adopted31 is not None and adopted31["complete"] and
            adopted32 is not None and adopted32["complete"] and
            adopted34 is not None and adopted34["complete"] and
            adopted36 is not None and adopted36["complete"] and
            adopted37 is not None and adopted37["complete"],
        "adopted_guard25_saved_object":adopted,
        "adopted_guard26_saved_object":adopted26,
        "adopted_guard27_saved_object":adopted27,
        "adopted_guard28_saved_object":adopted28,"separately_restored_affine_objects":affine,
        "adopted_guard30_saved_objects":adopted30,
        "adopted_guard31_saved_objects":adopted31,
        "adopted_guard32_saved_objects":adopted32,
        "adopted_guard34_saved_objects":adopted34,
        "adopted_guard36_saved_objects":adopted36,
        "adopted_guard37_saved_objects":adopted37,
        "expected":expected,"retained_and_omitted":retained,"missing":missing,
        "expected_count":len(expected),"omitted_count":len(retained),
        "omitted_payload_bytes":sum(r["pin"]["bytes"] for r in retained),
        "artifact_retention":True,"new_source_type_object_payloads_omitted":0,
        "new_external_archive_acquisitions":0,"first_carrier_objects":0,
        "source_or_provider_or_type_execution":0})
    evidence=OUT/"control_evidence";evidence.mkdir(exist_ok=True)
    shutil.copyfile(OUT/"CLOUD_CARRIER_INVENTORY.json",evidence/"CLOUD_CARRIER_INVENTORY.json")
    emit_cloud_files(evidence)


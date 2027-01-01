def main():
    OUT.mkdir(exist_ok=False);INPUTS.mkdir(exist_ok=False)
    a=activation_guard();m=validate_inputs(a)
    imports=OUT.parent/("original-guard22-restored-cache-"+os.environ["GITHUB_RUN_ID"])
    imports.mkdir(exist_ok=False)
    ready,saved_restored=restore_guard20_reuse(m,imports)
    ready,new_carrier_restored,copy_result,copy_counts=restore_new_rank_carriers(m,imports,ready)
    restored=saved_restored+new_carrier_restored
    native_restored=[r for r in restored if r["kind"]!="ROOT361_ORIGINAL_NAMED_AUDITS"]
    external_restored=[r for r in restored if r["kind"]=="ROOT361_ORIGINAL_NAMED_AUDITS"]
    require(len(ready)==len(restored)==48 and len(native_restored)==24 and
            len(external_restored)==24 and len(saved_restored)==45 and len(new_carrier_restored)==3 and
            sum(r["object"]["bytes"] for r in restored)==39372480,
            "Exact required48 originals with their original scopes")
    lean=install_runtime(m)
    results=[];uninvoked=[];type_results=[]
    for index,target in enumerate(m["build_order"]):
        blockers=[x for x in target["imports"] if x not in OFFICIAL_SDK_MODULES and x not in ready]
        if blockers:
            folder=OUT/("source_"+str(index));folder.mkdir(exist_ok=False)
            row={"index":index,"module":target["module"],"source":target["source"],"role":target["role"],
                 "status":"EXPLICIT_UNINVOKED","blocked_imports":blockers,"compiler_invocations":0}
            save(folder/"UNINVOKED.json",row);emit_cloud_files(folder);uninvoked.append(row);continue
        for name in target["imports"]:
            if name in ready:
                check((imports/(name.replace(".","/")+".olean")).read_bytes(),
                      ready[name]["object"],"Unchanged exact dependency "+name)
        receipt=invoke_original_guard(target,m["limits"],lean,imports,index)
        final={"index":index,"module":target["module"],"source":target["source"],"role":target["role"],
            "original":receipt,"status":receipt["status"],"usable_fresh_object":False,
            "historical_object_reused":False,"historical_registry_or_ledger_writes":0,
            "evidence_kind":target["evidence_kind"]}
        if receipt["status"]=="PASS":
            dest=install_fresh_object(target,receipt,imports,index)
            descriptor=m["public_type_audits_by_module"].get(target["module"])
            if descriptor is not None:
                audit=import_type_audit(descriptor,m["limits"],lean,imports,
                                        "source_"+str(index)+"_public_types")
                final["imported_type_audit"]=audit;type_results.append(audit)
                check(dest.read_bytes(),receipt["candidate_object"],"Object unchanged by imported-type audit")
                if audit["status"]!="PASS":
                    final["status"]="IMPORT_TYPE_AUDIT_REJECTED";dest.unlink()
            if final["status"]=="PASS":
                final["usable_fresh_object"]=True
                ready[target["module"]]={"object":receipt["candidate_object"],"source":target["source"],
                                         "index":index,"origin":"ORIGINAL_GUARD22_SOURCE_BUILD"}
            if target["role"]=="dependency_cache_rebuild":
                old=target["historical_reference"]["object"]
                final["historical_object_reference"]=old
                final["fresh_object_matches_historical_identity"]=(receipt["candidate_object"]==old)
                final["fresh_receipt_scope"]="NEW_ISOLATED_DEPENDENCY_BUILD_NOT_HISTORICAL_OBJECT_REPLAY"
        save(OUT/("source_"+str(index))/"QUALIFIED_RECEIPT.json",final)
        emit_cloud_files(OUT/("source_"+str(index)));results.append(final)
    dependency_calls=sum(r["original"]["dependency_cache_compiler_invocations"] for r in results)
    new_calls=sum(r["original"]["new_guard_source_compiler_invocations"] for r in results)
    require(dependency_calls==0 and len(results)+len(uninvoked)==5 and
            new_calls==len(results) and
            len(type_results)==sum(r["original"]["status"]=="PASS" for r in results),
            "No prior provider or type entry; one current source and driver gate")
    save(OUT/"FRESH_CACHE_MANIFEST.json",{
        "schema":"P196_ORIGINAL_GUARD22_FRESH_CACHE_V1",
        "guard20_snapshot":m["guard20_snapshot"],
        "native_restored_rows":native_restored,"root361_restored_rows":external_restored,
        "restored_rows":restored,"saved_git_restored_rows":saved_restored,
        "first_carrier_import_rows":new_carrier_restored,"prior_ready_object_count":48,
        "copied_dependency_count":48,"native_objects_copied":24,
        "root361_objects_copied":24,"saved_git_objects_copied":45,
        "root361_saved_objects_copied":21,"first_carrier_objects_copied":3,
        "copy_only_carrier_import_result":copy_result,"copy_only_carrier_import_counts":copy_counts,
        "new_external_archive_acquisitions":copy_counts["new_external_archive_acquisitions"],
        "guard21_snapshot":m["guard21_snapshot"],"root361_new_full_public_type_audits":0,
        "required_prior_object_bytes":39372480,
        "dependency_compiler_invocations":0,"restored_provider_compiler_invocations":0,
        "prior_passed_type_audit_reexecutions":0,
        "rows":[],"verified_new_guard_objects":[{"module":t["module"],"fresh":ready[t["module"]]}
            for t in m["build_order"] if t["module"] in ready],
        "global_prior_qualification_scope_unchanged":True,
        "omitted_qualified_objects":50,"available_current_provider_count":50,
        "omitted_available_current":2,"historical_qualified_omissions_retained":48,"historical_registry_or_ledger_writes":0,
        "old_original_endpoint_requests":0,"old_archive_downloads":0,
        "quarantined_original_objects_copied":0,"quarantined_original_proof_recompilations":0})
    save(OUT/"BATCH_RECEIPT.json",{
        "schema":"P196_ORIGINAL_GUARD22_COMPLETE_BATCH_V1","task":TASK,
        "selection":m["selection"],"manifest":MANIFEST_PIN,
        "run_id":int(os.environ["GITHUB_RUN_ID"]),"head":os.environ["GITHUB_SHA"],"attempt":1,
        "results":results,"uninvoked":uninvoked,"restored_original_cache":restored,
        "saved_git_restored_original_cache":saved_restored,
        "first_carrier_import_original_cache":new_carrier_restored,
        "saved_git_objects_copied":45,"root361_saved_objects_copied":21,
        "first_carrier_objects_copied":3,
        "copy_only_carrier_import_result":copy_result,"copy_only_carrier_import_counts":copy_counts,
        "new_external_archive_acquisitions":copy_counts["new_external_archive_acquisitions"],
        "guard21_snapshot":m["guard21_snapshot"],
        "global_pool_accounting":m["global_pool_accounting"],
        "guard20_snapshot":m["guard20_snapshot"],"restored_provider_compiler_invocations":0,
        "dependency_cache_compiler_invocations":dependency_calls,
        "new_guard_source_compiler_invocations":new_calls,
        "source_compiler_invocations":dependency_calls+new_calls,
        "imported_type_audit_compiler_invocations":len(type_results),
        "imported_type_audit_results":type_results,
        "prior_fresh_objects_copied":len(native_restored),
        "root361_objects_copied":len(external_restored),
        "root361_restored_original_cache":external_restored,
        "root361_new_full_public_type_audits":0,"prior_passed_type_audit_reexecutions":0,
        "quarantined_original_objects_copied":0,"quarantined_original_proof_recompilations":0,
        "quarantined_imported_type_audit_compiler_invocations":0,
        "global_prior_qualification_scope_unchanged":True,
        "old_original_endpoint_requests":0,"old_archive_downloads":0,
        "historical_registry_or_ledger_writes":0,"automatic_retry_allowed":False,
        "separate_official_object_checker":False})
    return 0 if len(results)==5 and all(r["usable_fresh_object"] for r in results) else 1


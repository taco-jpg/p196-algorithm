def main():
    OUT.mkdir(exist_ok=False);INPUTS.mkdir(exist_ok=False)
    a=activation_guard();m=validate_inputs(a)
    imports=OUT.parent/("original-guard3-restored-cache-"+os.environ["GITHUB_RUN_ID"])
    imports.mkdir(exist_ok=False)
    ready,restored=restore_original_guard1(m,imports)
    ready,additional=restore_original_guard2_passes(m,imports,ready)
    restored.extend(additional)
    require(len(ready)==len(restored)==9 and
            sum(r["object"]["bytes"] for r in restored)==18538448,"Exact combined nine-object cache")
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
            "historical_object_reused":False,"historical_registry_or_ledger_writes":0}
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
                                         "index":index,"origin":"ORIGINAL_GUARD3_SOURCE_BUILD"}
            if target["role"]=="dependency_cache_rebuild":
                old=target["historical_reference"]["object"]
                final["historical_object_reference"]=old
                final["fresh_object_matches_historical_identity"]=(receipt["candidate_object"]==old)
                final["fresh_receipt_scope"]="NEW_ISOLATED_DEPENDENCY_BUILD_NOT_HISTORICAL_OBJECT_REPLAY"
        save(OUT/("source_"+str(index))/"QUALIFIED_RECEIPT.json",final)
        emit_cloud_files(OUT/("source_"+str(index)));results.append(final)
    dependency_calls=sum(r["original"]["dependency_cache_compiler_invocations"] for r in results)
    new_calls=sum(r["original"]["new_guard_source_compiler_invocations"] for r in results)
    require(dependency_calls==0 and len(results)+len(uninvoked)==6,"No dependency source entry")
    save(OUT/"FRESH_CACHE_MANIFEST.json",{"schema":"P196_ORIGINAL_GUARD3_FRESH_CACHE_V1",
        "historical_dependency_authority":m["historical_dependency_authority"],
        "prior_fresh_object_restoration":m["restoration"],
        "guard2_pass_object_restoration":m["guard2_restoration"],"restored_rows":restored,
        "dependency_compiler_invocations":0,"restored_provider_compiler_invocations":0,
        "rows":[],"copied_dependency_count":9,
        "verified_new_guard_objects":[{"module":t["module"],"fresh":ready[t["module"]]}
            for t in m["build_order"] if t["module"] in ready],
        "historical_objects_copied":0,"historical_registry_or_ledger_writes":0})
    save(OUT/"BATCH_RECEIPT.json",{"schema":"P196_ORIGINAL_GUARD3_COMPLETE_BATCH_V1","task":TASK,
        "selection":m["selection"],"manifest":MANIFEST_PIN,"run_id":int(os.environ["GITHUB_RUN_ID"]),
        "head":os.environ["GITHUB_SHA"],"attempt":1,"results":results,"uninvoked":uninvoked,
        "restored_original_cache":restored,"restored_provider_compiler_invocations":0,
        "dependency_cache_compiler_invocations":dependency_calls,"new_guard_source_compiler_invocations":new_calls,
        "source_compiler_invocations":dependency_calls+new_calls,
        "imported_type_audit_compiler_invocations":len(type_results),"imported_type_audit_results":type_results,
        "historical_objects_copied":0,"prior_fresh_objects_copied":len(restored),
        "prior_core_public_type_audit":m["prior_core_public_type_audit"]["receipt"],
        "prior_core_public_type_audit_compiler_invocations":0,
        "historical_registry_or_ledger_writes":0,"automatic_retry_allowed":False,"separate_official_object_checker":False})
    return 0 if len(results)==6 and all(r["usable_fresh_object"] for r in results) else 1

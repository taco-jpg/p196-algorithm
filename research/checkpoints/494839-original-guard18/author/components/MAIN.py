def main():
    OUT.mkdir(exist_ok=False);INPUTS.mkdir(exist_ok=False)
    a=activation_guard();m=validate_inputs(a)
    imports=OUT.parent/("original-guard18-restored-cache-"+os.environ["GITHUB_RUN_ID"])
    imports.mkdir(exist_ok=False)
    ready,restored=restore_original_guard1(m,imports)
    ready,additional=restore_original_guard2_passes(m,imports,ready)
    restored.extend(additional)
    ready,third=restore_original_guard3_passes(m,imports,ready)
    restored.extend(third)
    ready,fourth=restore_original_guard4_passes(m,imports,ready)
    restored.extend(fourth)
    ready,sixth=restore_original_guard6_passes(m,imports,ready)
    restored.extend(sixth)
    ready,seventh=restore_original_guard7_passes(m,imports,ready)
    restored.extend(seventh)
    ready,eighth=restore_original_guard8_passes(m,imports,ready)
    restored.extend(eighth)
    ready,ninth=restore_original_guard9_passes(m,imports,ready)
    restored.extend(ninth)
    ready,tenth=restore_original_guard10_passes(m,imports,ready)
    restored.extend(tenth)
    ready,eleventh=restore_original_guard11_passes(m,imports,ready)
    restored.extend(eleventh)
    ready,twelfth=restore_original_guard12_passes(m,imports,ready)
    restored.extend(twelfth)
    ready,thirteenth=restore_original_guard13_passes(m,imports,ready)
    restored.extend(thirteenth)
    ready,fourteenth=restore_original_guard14_passes(m,imports,ready)
    restored.extend(fourteenth)
    ready,fifteenth=restore_original_guard15_return(m,imports,ready)
    restored.extend(fifteenth)
    ready,sixteenth=restore_original_guard16_passes(m,imports,ready)
    restored.extend(sixteenth)
    ready,seventeenth=restore_original_guard17_passes(m,imports,ready)
    restored.extend(seventeenth)
    native_restored=list(restored)
    ready,external_restored=restore_root361_qualified_providers(m,imports,ready)
    restored.extend(external_restored)
    require(len(ready)==len(restored)==83 and len(native_restored)==62 and len(external_restored)==21 and
            sum(r["object"]["bytes"] for r in restored)==55186880,"Exact combined83-object cache with original scopes")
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
                                         "index":index,"origin":"ORIGINAL_GUARD18_SOURCE_BUILD"}
            if target["role"]=="dependency_cache_rebuild":
                old=target["historical_reference"]["object"]
                final["historical_object_reference"]=old
                final["fresh_object_matches_historical_identity"]=(receipt["candidate_object"]==old)
                final["fresh_receipt_scope"]="NEW_ISOLATED_DEPENDENCY_BUILD_NOT_HISTORICAL_OBJECT_REPLAY"
        save(OUT/("source_"+str(index))/"QUALIFIED_RECEIPT.json",final)
        emit_cloud_files(OUT/("source_"+str(index)));results.append(final)
    dependency_calls=sum(r["original"]["dependency_cache_compiler_invocations"] for r in results)
    new_calls=sum(r["original"]["new_guard_source_compiler_invocations"] for r in results)
    require(dependency_calls==0 and len(results)+len(uninvoked)==m["counts"]["new_guard_sources"],"No dependency source entry")
    save(OUT/"FRESH_CACHE_MANIFEST.json",{"schema":"P196_ORIGINAL_GUARD18_FRESH_CACHE_V1",
        "historical_dependency_authority":m["historical_dependency_authority"],
        "prior_fresh_object_restoration":m["restoration"],
        "guard2_pass_object_restoration":m["guard2_restoration"],
        "guard3_pass_object_restoration":m["guard3_restoration"],
        "guard4_pass_object_restoration":m["guard4_restoration"],
        "guard6_pass_object_restoration":m["guard6_restoration"],
        "guard7_pass_object_restoration":m["guard7_restoration"],
        "guard8_pass_object_restoration":m["guard8_restoration"],
        "guard9_pass_object_restoration":m["guard9_restoration"],
        "guard10_pass_object_restoration":m["guard10_restoration"],
        "guard11_pass_object_restoration":m["guard11_restoration"],
        "guard12_pass_object_restoration":m["guard12_restoration"],
        "guard13_pass_object_restoration":m["guard13_restoration"],
        "guard14_pass_object_restoration":m["guard14_restoration"],
        "guard15_pass_object_restoration":m["guard15_restoration"],
        "guard16_pass_object_restoration":m["guard16_restoration"],
        "guard17_pass_object_restoration":m["guard17_restoration"],
        "root361_copy":m["root361_copy"],"root361_restored_rows":external_restored,
        "root361_objects_copied":21,"root361_new_full_public_type_audits":0,
        "native_restored_rows":native_restored,"restored_rows":restored,
        "historical_guard15_same_object_qualification":m["historical_guard15_same_object_qualification"],
        "historical_guard9_quarantine_qualification":m["prior_guard9_public_type_audits"][0]["qualified_receipt"],
        "quarantined_original_objects_copied":0,"quarantined_original_proof_recompilations":0,
        "prior_same_object_qualification_copied":1,"prior_ready_object_count":83,"dependency_compiler_invocations":0,
        "restored_provider_compiler_invocations":0,"prior_passed_type_audit_reexecutions":0,
        "rows":[],"copied_dependency_count":83,
        "verified_new_guard_objects":[{"module":t["module"],"fresh":ready[t["module"]]}
            for t in m["build_order"] if t["module"] in ready],
        "historical_objects_copied":0,"historical_registry_or_ledger_writes":0})
    save(OUT/"BATCH_RECEIPT.json",{"schema":"P196_ORIGINAL_GUARD18_COMPLETE_BATCH_V1","task":TASK,
        "selection":m["selection"],"manifest":MANIFEST_PIN,"run_id":int(os.environ["GITHUB_RUN_ID"]),
        "head":os.environ["GITHUB_SHA"],"attempt":1,"results":results,"uninvoked":uninvoked,
        "restored_original_cache":restored,"restored_provider_compiler_invocations":0,
        "dependency_cache_compiler_invocations":dependency_calls,"new_guard_source_compiler_invocations":new_calls,
        "source_compiler_invocations":dependency_calls+new_calls,
        "imported_type_audit_compiler_invocations":len(type_results),"imported_type_audit_results":type_results,
        "historical_objects_copied":0,"prior_fresh_objects_copied":len(native_restored),
        "root361_objects_copied":len(external_restored),"root361_restored_original_cache":external_restored,
        "root361_copy":m["root361_copy"],"root361_new_full_public_type_audits":0,
        "quarantined_original_objects_copied":0,"quarantined_original_proof_recompilations":0,
        "historical_guard9_quarantine_qualification":m["prior_guard9_public_type_audits"][0]["qualified_receipt"],
        "historical_guard15_same_object_qualification":m["historical_guard15_same_object_qualification"],
        "prior_same_object_qualification_copied":1,
        "quarantined_imported_type_audit_compiler_invocations":0,
        "prior_passed_type_audit_reexecutions":0,
        "prior_core_public_type_audit":m["prior_core_public_type_audit"]["receipt"],
        "prior_core_public_type_audit_compiler_invocations":0,
        "prior_guard3_public_type_audits":[x["receipt"] for x in m["prior_guard3_public_type_audits"]],
        "prior_guard3_public_type_audit_compiler_invocations":0,
        "prior_guard4_public_type_audits":[x["receipt"] for x in m["prior_guard4_public_type_audits"]],
        "prior_guard4_public_type_audit_compiler_invocations":0,
        "prior_guard6_public_type_audits":[x["receipt"] for x in m["prior_guard6_public_type_audits"]],
        "prior_guard6_public_type_audit_compiler_invocations":0,
        "prior_guard7_public_type_audits":[x["receipt"] for x in m["prior_guard7_public_type_audits"]],
        "prior_guard7_public_type_audit_compiler_invocations":0,
        "prior_guard8_public_type_audits":[x["receipt"] for x in m["prior_guard8_public_type_audits"]],
        "prior_guard8_public_type_audit_compiler_invocations":0,
        "prior_guard9_public_type_audits":[x["receipt"] for x in m["prior_guard9_public_type_audits"]],
        "prior_guard9_public_type_audit_compiler_invocations":0,
        "prior_guard10_public_type_audits":[x["receipt"] for x in m["prior_guard10_public_type_audits"]],
        "prior_guard10_public_type_audit_compiler_invocations":0,
        "prior_guard11_public_type_audits":[x["receipt"] for x in m["prior_guard11_public_type_audits"]],
        "prior_guard11_public_type_audit_compiler_invocations":0,
        "prior_guard12_public_type_audits":[x["receipt"] for x in m["prior_guard12_public_type_audits"]],
        "prior_guard12_public_type_audit_compiler_invocations":0,
        "prior_guard13_public_type_audits":[x["receipt"] for x in m["prior_guard13_public_type_audits"]],
        "prior_guard13_public_type_audit_compiler_invocations":0,
        "prior_guard14_public_type_audits":[x["receipt"] for x in m["prior_guard14_public_type_audits"]],
        "prior_guard14_public_type_audit_compiler_invocations":0,
        "prior_guard15_public_type_audits":[x["receipt"] for x in m["prior_guard15_public_type_audits"]],
        "prior_guard15_public_type_audit_compiler_invocations":0,
        "prior_guard16_public_type_audits":[x["receipt"] for x in m["prior_guard16_public_type_audits"]],
        "prior_guard16_public_type_audit_compiler_invocations":0,
        "prior_guard17_public_type_audits":[x["receipt"] for x in m["prior_guard17_public_type_audits"]],
        "prior_guard17_public_type_audit_compiler_invocations":0,
        "historical_guard10_computational_probe":m["historical_guard10_computational_probe"],
        "historical_registry_or_ledger_writes":0,"automatic_retry_allowed":False,"separate_official_object_checker":False})
    return 0 if len(results)==m["counts"]["new_guard_sources"] and all(r["usable_fresh_object"] for r in results) else 1

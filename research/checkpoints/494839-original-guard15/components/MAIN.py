def main():
    OUT.mkdir(exist_ok=False);INPUTS.mkdir(exist_ok=False)
    a=activation_guard();m=validate_inputs(a)
    imports=OUT.parent/("original-guard15-restored-cache-"+os.environ["GITHUB_RUN_ID"])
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
    require(len(ready)==len(restored)==53 and
            sum(r["object"]["bytes"] for r in restored)==42191024,"Exact combined fifty-three-object cache")
    quarantine=restore_original_guard14_quarantine(m,imports)
    lean=install_runtime(m)
    audit=import_type_audit(m["quarantined_public_type_audit"],m["limits"],lean,imports,
                            "quarantined_restart_public_types")
    quarantined_path=imports/(quarantine["module"].replace(".","/")+".olean")
    check(quarantined_path.read_bytes(),quarantine["object"],"Same original object after corrected audit")
    qualification={**quarantine,"status":"PASS" if audit["status"]=="PASS" else "IMPORT_TYPE_AUDIT_REJECTED",
                   "ready":audit["status"]=="PASS","corrected_imported_type_audit":audit,
                   "original_proof_recompilations":0,"historical_qualification_overwritten":False}
    if audit["status"]=="PASS":
        ready[quarantine["module"]]={"object":quarantine["object"],"source":quarantine["source"],
                                    "origin":"ORIGINAL_GUARD14_SAME_OBJECT_AUDITED_GUARD15"}
    else:
        quarantined_path.unlink()
    save(OUT/"quarantined_guard14_restart"/"AUDIT_QUALIFICATION.json",qualification)
    emit_cloud_files(OUT/"quarantined_guard14_restart")
    results=[];uninvoked=[];type_results=[audit]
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
                                         "index":index,"origin":"ORIGINAL_GUARD15_SOURCE_BUILD"}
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
    save(OUT/"FRESH_CACHE_MANIFEST.json",{"schema":"P196_ORIGINAL_GUARD15_FRESH_CACHE_V1",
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
        "guard14_pass_object_restoration":m["guard14_restoration"],"restored_rows":restored,
        "guard14_quarantined_object_restoration":m["guard14_quarantine"],
        "quarantined_object_qualification":qualification,
        "historical_guard9_quarantine_qualification":m["prior_guard9_public_type_audits"][0]["qualified_receipt"],
        "quarantined_original_objects_copied":1,"quarantined_original_proof_recompilations":0,
        "prior_ready_object_count":53+(1 if qualification["ready"] else 0),"dependency_compiler_invocations":0,
        "restored_provider_compiler_invocations":0,"prior_passed_type_audit_reexecutions":0,
        "rows":[],"copied_dependency_count":53,
        "verified_new_guard_objects":[{"module":t["module"],"fresh":ready[t["module"]]}
            for t in m["build_order"] if t["module"] in ready],
        "historical_objects_copied":0,"historical_registry_or_ledger_writes":0})
    save(OUT/"BATCH_RECEIPT.json",{"schema":"P196_ORIGINAL_GUARD15_COMPLETE_BATCH_V1","task":TASK,
        "selection":m["selection"],"manifest":MANIFEST_PIN,"run_id":int(os.environ["GITHUB_RUN_ID"]),
        "head":os.environ["GITHUB_SHA"],"attempt":1,"results":results,"uninvoked":uninvoked,
        "restored_original_cache":restored,"restored_provider_compiler_invocations":0,
        "dependency_cache_compiler_invocations":dependency_calls,"new_guard_source_compiler_invocations":new_calls,
        "source_compiler_invocations":dependency_calls+new_calls,
        "imported_type_audit_compiler_invocations":len(type_results),"imported_type_audit_results":type_results,
        "historical_objects_copied":0,"prior_fresh_objects_copied":len(restored),
        "quarantined_original_objects_copied":1,"quarantined_original_proof_recompilations":0,
        "historical_guard9_quarantine_qualification":m["prior_guard9_public_type_audits"][0]["qualified_receipt"],
        "quarantined_object_qualification":qualification,
        "quarantined_imported_type_audit_compiler_invocations":1,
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
        "historical_guard10_computational_probe":m["historical_guard10_computational_probe"],
        "historical_registry_or_ledger_writes":0,"automatic_retry_allowed":False,"separate_official_object_checker":False})
    return 0 if qualification["ready"] and len(results)==m["counts"]["new_guard_sources"] and all(r["usable_fresh_object"] for r in results) else 1

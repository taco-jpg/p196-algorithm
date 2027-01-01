def main():
    OUT.mkdir(exist_ok=False);INPUTS.mkdir(exist_ok=False)
    a=activation_guard();m=validate_inputs(a)
    imports=OUT.parent/("original-guard38-restored-cache-"+os.environ["GITHUB_RUN_ID"])
    imports.mkdir(exist_ok=False)
    ready,restored=restore_saved38(m,imports)
    adopted25=restore_adopted_guard25(m,imports,ready,restored)
    adopted26=restore_adopted_guard26(m,imports,ready,restored)
    adopted27=restore_adopted_guard27(m,imports,ready,restored)
    adopted28=restore_adopted_guard28(m,imports,ready,restored)
    affine=restore_saved_affine(m,imports,ready,restored)
    adopted30=restore_adopted_guard30(m,imports,ready,restored)
    adopted31=restore_adopted_guard31(m,imports,ready,restored)
    adopted32=restore_adopted_guard32(m,imports,ready,restored)
    adopted34=restore_adopted_guard34(m,imports,ready,restored)
    adopted36=restore_adopted_guard36(m,imports,ready,restored)
    adopted37=restore_adopted_guard37(m,imports,ready,restored)
    saved_restored=restored
    native_restored=[r for r in restored if r["kind"]!="ROOT361_ORIGINAL_NAMED_AUDITS"]
    external_restored=[r for r in restored if r["kind"]=="ROOT361_ORIGINAL_NAMED_AUDITS"]
    require(len(ready)==len(restored)==77 and len(saved_restored)==77 and
        len(native_restored)==52 and len(external_restored)==25 and
        sum(r["object"]["bytes"] for r in restored)==47937200,
        "Exactly77 already-qualified originals; original audit scopes unchanged")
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
                                         "index":index,"origin":"ORIGINAL_GUARD38_SOURCE_BUILD"}
            if target["role"]=="dependency_cache_rebuild":
                old=target["historical_reference"]["object"]
                final["historical_object_reference"]=old
                final["fresh_object_matches_historical_identity"]=(receipt["candidate_object"]==old)
                final["fresh_receipt_scope"]="NEW_ISOLATED_DEPENDENCY_BUILD_NOT_HISTORICAL_OBJECT_REPLAY"
        save(OUT/("source_"+str(index))/"QUALIFIED_RECEIPT.json",final)
        emit_cloud_files(OUT/("source_"+str(index)));results.append(final)
    dependency_calls=sum(r["original"]["dependency_cache_compiler_invocations"] for r in results)
    new_calls=sum(r["original"]["new_guard_source_compiler_invocations"] for r in results)
    require(dependency_calls==0 and len(results)+len(uninvoked)==len(m["build_order"]) and new_calls==len(results) and
        len(type_results)==sum(r["original"]["status"]=="PASS" for r in results),
        "One current source/type gate per entered identity; no old source or type replay")
    save(OUT/"FRESH_CACHE_MANIFEST.json",{
        "schema":"P196_ORIGINAL_GUARD38_FRESH_CACHE_V1",
        "guard23_snapshot":m["guard23_snapshot"],"prior_descriptor":m["prior_descriptor"],
        "guard24_consumption_snapshot":m["guard24_consumption_snapshot"],
        "guard25_consumption_snapshot":m["guard25_consumption_snapshot"],
        "adopted_guard25_descriptor":m["adopted_guard25_descriptor"],
        "adopted_guard25_restore_result":adopted25,
        "guard26_consumption_snapshot":m["guard26_consumption_snapshot"],
        "adopted_guard26_descriptor":m["adopted_guard26_descriptor"],
        "adopted_guard26_restore_result":adopted26,
        "guard27_consumption_snapshot":m["guard27_consumption_snapshot"],
        "adopted_guard27_descriptor":m["adopted_guard27_descriptor"],
        "adopted_guard27_restore_result":adopted27,
        "guard28_consumption_snapshot":m["guard28_consumption_snapshot"],
        "guard29_consumption_snapshot":m["guard29_consumption_snapshot"],
        "guard30_consumption_snapshot":m["guard30_consumption_snapshot"],
        "adopted_guard30_descriptor":m["adopted_guard30_descriptor"],
        "adopted_guard30_restore_result":adopted30,
        "guard31_consumption_snapshot":m["guard31_consumption_snapshot"],
        "adopted_guard31_descriptor":m["adopted_guard31_descriptor"],
        "adopted_guard31_restore_result":adopted31,
        "guard32_consumption_snapshot":m["guard32_consumption_snapshot"],
        "guard33_consumption_snapshot":m["guard33_consumption_snapshot"],
        "guard34_consumption_snapshot":m["guard34_consumption_snapshot"],
        "adopted_guard34_descriptor":m["adopted_guard34_descriptor"],
        "adopted_guard34_restore_result":adopted34,
        "guard36_consumption_snapshot":m["guard36_consumption_snapshot"],
        "adopted_guard36_descriptor":m["adopted_guard36_descriptor"],
        "adopted_guard36_restore_result":adopted36,
        "guard37_consumption_snapshot":m["guard37_consumption_snapshot"],
        "adopted_guard37_descriptor":m["adopted_guard37_descriptor"],
        "adopted_guard37_restore_result":adopted37,
        "adopted_guard32_descriptor":m["adopted_guard32_descriptor"],
        "adopted_guard32_restore_result":adopted32,
        "adopted_guard28_descriptor":m["adopted_guard28_descriptor"],
        "adopted_guard28_restore_result":adopted28,
        "saved_affine_snapshot":m["saved_affine_snapshot"],
        "saved_affine_descriptor":m["saved_affine_descriptor"],
        "saved_affine_restore_result":affine,
        "separately_restored_affine_objects":5,"affine_new_mathematical_or_full_type_credit":0,
        "native_restored_rows":native_restored,"root361_restored_rows":external_restored,
        "restored_rows":restored,"saved_git_restored_rows":saved_restored,
        "first_carrier_import_rows":[],"prior_ready_object_count":77,
        "copied_dependency_count":77,"native_objects_copied":52,"root361_objects_copied":25,
        "saved_git_objects_copied":77,"root361_saved_objects_copied":25,"first_carrier_objects_copied":0,
        "new_external_archive_acquisitions":0,
        "root361_new_full_public_type_audits":0,"required_prior_object_bytes":47937200,
        "dependency_compiler_invocations":0,"restored_provider_compiler_invocations":0,
        "prior_passed_type_audit_reexecutions":0,"rows":[],
        "verified_new_guard_objects":[{"module":t["module"],"fresh":ready[t["module"]]}
            for t in m["build_order"] if t["module"] in ready],
        "global_prior_qualification_scope_unchanged":True,
        "outside_required_cone_qualification":m["global_qualification_policy"],
        "historical_registry_or_ledger_writes":0,"old_original_endpoint_requests":0,
        "old_archive_downloads":0,"quarantined_original_objects_copied":0,
        "quarantined_original_proof_recompilations":0})
    save(OUT/"BATCH_RECEIPT.json",{
        "schema":"P196_ORIGINAL_GUARD38_COMPLETE_BATCH_V1","task":TASK,
        "selection":m["selection"],"manifest":MANIFEST_PIN,
        "run_id":int(os.environ["GITHUB_RUN_ID"]),"head":os.environ["GITHUB_SHA"],"attempt":1,
        "results":results,"uninvoked":uninvoked,"restored_original_cache":restored,
        "saved_git_restored_original_cache":saved_restored,
        "first_carrier_import_original_cache":[],
        "saved_git_objects_copied":77,"root361_saved_objects_copied":25,"first_carrier_objects_copied":0,
        "new_external_archive_acquisitions":0,
        "guard23_snapshot":m["guard23_snapshot"],"prior_descriptor":m["prior_descriptor"],
        "guard24_consumption_snapshot":m["guard24_consumption_snapshot"],
        "guard25_consumption_snapshot":m["guard25_consumption_snapshot"],
        "adopted_guard25_descriptor":m["adopted_guard25_descriptor"],
        "adopted_guard25_restore_result":adopted25,
        "guard26_consumption_snapshot":m["guard26_consumption_snapshot"],
        "adopted_guard26_descriptor":m["adopted_guard26_descriptor"],
        "adopted_guard26_restore_result":adopted26,
        "guard27_consumption_snapshot":m["guard27_consumption_snapshot"],
        "adopted_guard27_descriptor":m["adopted_guard27_descriptor"],
        "adopted_guard27_restore_result":adopted27,
        "guard28_consumption_snapshot":m["guard28_consumption_snapshot"],
        "guard29_consumption_snapshot":m["guard29_consumption_snapshot"],
        "guard30_consumption_snapshot":m["guard30_consumption_snapshot"],
        "adopted_guard30_descriptor":m["adopted_guard30_descriptor"],
        "adopted_guard30_restore_result":adopted30,
        "guard31_consumption_snapshot":m["guard31_consumption_snapshot"],
        "adopted_guard31_descriptor":m["adopted_guard31_descriptor"],
        "adopted_guard31_restore_result":adopted31,
        "guard32_consumption_snapshot":m["guard32_consumption_snapshot"],
        "guard33_consumption_snapshot":m["guard33_consumption_snapshot"],
        "guard34_consumption_snapshot":m["guard34_consumption_snapshot"],
        "adopted_guard34_descriptor":m["adopted_guard34_descriptor"],
        "adopted_guard34_restore_result":adopted34,
        "guard36_consumption_snapshot":m["guard36_consumption_snapshot"],
        "adopted_guard36_descriptor":m["adopted_guard36_descriptor"],
        "adopted_guard36_restore_result":adopted36,
        "guard37_consumption_snapshot":m["guard37_consumption_snapshot"],
        "adopted_guard37_descriptor":m["adopted_guard37_descriptor"],
        "adopted_guard37_restore_result":adopted37,
        "adopted_guard32_descriptor":m["adopted_guard32_descriptor"],
        "adopted_guard32_restore_result":adopted32,
        "adopted_guard28_descriptor":m["adopted_guard28_descriptor"],
        "adopted_guard28_restore_result":adopted28,
        "saved_affine_snapshot":m["saved_affine_snapshot"],
        "saved_affine_descriptor":m["saved_affine_descriptor"],
        "saved_affine_restore_result":affine,
        "separately_restored_affine_objects":5,"affine_new_mathematical_or_full_type_credit":0,
        "restored_provider_compiler_invocations":0,"dependency_cache_compiler_invocations":dependency_calls,
        "new_guard_source_compiler_invocations":new_calls,"source_compiler_invocations":dependency_calls+new_calls,
        "imported_type_audit_compiler_invocations":len(type_results),"imported_type_audit_results":type_results,
        "prior_fresh_objects_copied":len(native_restored),"root361_objects_copied":len(external_restored),
        "root361_restored_original_cache":external_restored,"root361_new_full_public_type_audits":0,
        "prior_passed_type_audit_reexecutions":0,"quarantined_original_objects_copied":0,
        "quarantined_original_proof_recompilations":0,"quarantined_imported_type_audit_compiler_invocations":0,
        "global_prior_qualification_scope_unchanged":True,
        "outside_required_cone_qualification":m["global_qualification_policy"],
        "old_original_endpoint_requests":0,"old_archive_downloads":0,
        "historical_registry_or_ledger_writes":0,"automatic_retry_allowed":False,
        "separate_official_object_checker":False})
    return 0 if len(results)==len(m["build_order"]) and all(r["usable_fresh_object"] for r in results) else 1

if __name__=="__main__":
    try: exit_code=main()
    except Exception as exc:
        exit_code=1
        if OUT.exists():
            consumed=sorted(str(p.relative_to(OUT)) for p in OUT.glob("source_*/SOURCE_CONSUMED.json"))
            starts=[json.loads(p.read_bytes()) for p in sorted(OUT.glob("source_*/PROCESS_STARTED.json"))]
            save(OUT/"CONTROLLER_FAILURE.json",{"schema":"P196_ORIGINAL_GUARD_CONTROLLER_FAILURE_V1",
                "error_type":type(exc).__name__,"message":str(exc),"traceback":traceback.format_exc(),
                "consumed_markers":consumed,"confirmed_process_starts":starts,
                "automatic_retry_allowed":False,"historical_registry_or_ledger_writes":0})
            if CURRENT_MANIFEST is not None:
                for i,target in enumerate(CURRENT_MANIFEST["build_order"]):
                    folder=OUT/("source_"+str(i))
                    if not (folder/"SOURCE_CONSUMED.json").exists() and not (folder/"UNINVOKED.json").exists():
                        folder.mkdir(exist_ok=True)
                        save(folder/"UNINVOKED.json",{"status":"EXPLICIT_UNINVOKED",
                            "source":target["source"],"module":target["module"],"role":target["role"],
                            "reason":"Controller stopped before this scope-entry consumption marker"})
        print("P196_ORIGINAL_GUARD_CONTROLLER_ERROR "+str(exc),flush=True)
    finally:
        if OUT.exists():
            evidence=OUT/"control_evidence";evidence.mkdir(exist_ok=True)
            for path in sorted(OUT.glob("*")):
                if path.is_file(): shutil.copyfile(path,evidence/path.name)
            for folder in sorted(OUT.iterdir()):
                if folder.is_dir(): emit_cloud_files(folder)
            finalize_prior_cloud_inventory()
    sys.exit(exit_code)

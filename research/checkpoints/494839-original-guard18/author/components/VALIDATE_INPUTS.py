def validate_inputs(a):
    global CURRENT_MANIFEST
    raw=get_blob(MANIFEST_PIN);m=json.loads(raw);CURRENT_MANIFEST=m
    require(m["schema"]=="P196_ORIGINAL_GUARD18_NATIVE_MANIFEST_V1" and
            m["task"]==a["task"]==TASK and
            m["result_scope"]==a["result_scope"]=="ACTUAL_LEAN_SOURCE_COMPILATION_ORDERED_AXIOMS_AND_IMPORTED_TYPES",
            "Exact five-source followup with62 native and21 Root361 qualified copies")
    require(m["limits"]==a["limits"]=={"timeout_seconds":1200,"address_space_bytes":6442450944,"jobs":1},
            "Unchanged per-process native limits")
    for key in ("selection","counts","historical_dependency_authority","current_consumption_context",
                "restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard8_quarantine","guard9_restoration","historical_guard9_quarantined_public_type_audit","current_dependency_bindings","source_reviews","historical_guard10_computational_probe","current_parent_selection_overlay","guard10_restoration","guard11_restoration","guard12_restoration","guard13_restoration","guard14_restoration","guard14_quarantine","quarantined_public_type_audit","guard15_restoration","historical_guard15_same_object_qualification","prior_guard15_public_type_audits","guard16_restoration","prior_guard16_public_type_audits","guard17_restoration","prior_guard17_public_type_audits","root361_copy"):
        require(m[key]==a[key],"Authority field "+key)
    require(a["dependency_cache_rebuild_authorized"] is False and
            a["source_invocations_per_identity_in_this_run"]==1 and
            a["prior_fresh_objects_copied"]==62 and a["root361_qualified_objects_copied"]==21 and
            a["root361_copy_only_authorized"] is True and a["restored_provider_compiler_invocations"]==0 and
            a["historical_objects_copied"]==a["historical_registry_or_ledger_writes"]==0 and
            a["automatic_retry_allowed"] is False and a["separate_official_object_checker"] is False and
            a["source_reviews"]["all_selected_source_peers_closed"] is True and
            a["source_reviews"]["all_current_driver_peers_closed"] is True,
            "Eighty-three copy-only providers with retained original scopes and five current source identities")
    selection_raw=get_blob(m["selection"]);s=json.loads(selection_raw)
    require(s["schema"]=="P196_ORIGINAL_GUARD18_EXACT_SELECTION_V1" and
            all(s[key]==m[key] for key in ("build_order","counts","limits","restoration",
                "guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard8_quarantine","guard9_restoration","historical_guard9_quarantined_public_type_audit","current_dependency_bindings","source_bundle","public_types","source_reviews","current_parent_selection_overlay","guard10_restoration","guard11_restoration","guard12_restoration","guard13_restoration","guard14_restoration","guard14_quarantine","quarantined_public_type_audit","guard15_restoration","historical_guard15_same_object_qualification","prior_guard15_public_type_audits","guard16_restoration","prior_guard16_public_type_audits","guard17_restoration","prior_guard17_public_type_audits","root361_copy")),
            "Exact five-source selection with all previously qualified original objects")
    history=json.loads(get_blob(m["historical_dependency_authority"]))
    require(history["status"]=="ALL_47_TRANSITIVE_NONSTD_PROVIDER_PAIRS_MATCH_PREVIOUS_ACCEPTANCE" and
            history["count"]==len(history["records"])==47 and history["provider_native_calls"]==0,
            "Literal historical reference only")
    ledger=json.loads(get_blob(m["current_consumption_context"]))
    consumed=ledger["consumed_source_ids"]
    require(len(consumed)==len(set(consumed))==ledger["count"]==803,"Pinned earlier consumed context")
    restoration=json.loads(get_blob(m["restoration"]))
    prior1=json.loads(get_blob(restoration["original_manifest"]))
    batch1=json.loads(get_blob(restoration["batch"]))
    r2=json.loads(get_blob(m["guard2_restoration"]))
    prior=json.loads(get_blob(r2["original_manifest"]))
    batch=json.loads(get_blob(r2["batch"]))
    require(prior1["runtime"]==prior["runtime"]==m["runtime"] and
            prior1["limits"]==prior["limits"]==m["limits"],"Same original toolchain and limits")
    require(prior["restoration"]==m["restoration"] and
            batch1["run_id"]==52932851288 and batch1["head"]=="56565d7b06b2dcefe605af6047f0139a7272a8fd" and
            batch1["attempt"]==1 and batch1["manifest"]==restoration["original_manifest"] and
            batch1["selection"]==restoration["original_selection"] and
            [r["index"] for r in batch1["results"]]==list(range(8)) and
            [r["status"] for r in batch1["results"]]==["PASS"]*7+["REJECTED"],
            "Exact first original evidence retained")
    require(batch["run_id"]==52936714817 and batch["head"]=="c0bf360d6f944af9b646794a78ab0c9a099430eb" and
            batch["attempt"]==1 and batch["manifest"]==r2["original_manifest"] and
            batch["selection"]==r2["original_selection"] and
            [r["index"] for r in batch["results"]]==[0,1,2,3] and
            [r["status"] for r in batch["results"]]==["PASS","PASS","REJECTED","REJECTED"] and
            [r["index"] for r in batch["uninvoked"]]==[4,5,6,7] and
            all(r["status"]=="EXPLICIT_UNINVOKED" and r["compiler_invocations"]==0 for r in batch["uninvoked"]) and
            batch["source_compiler_invocations"]==4 and batch["dependency_cache_compiler_invocations"]==2 and
            batch["new_guard_source_compiler_invocations"]==2 and batch["prior_fresh_objects_copied"]==7 and
            batch["restored_provider_compiler_invocations"]==0 and
            batch["imported_type_audit_compiler_invocations"]==1 and
            batch["imported_type_audit_results"]==[r2["prior_core_type_audit"]["receipt"]] and
            r2["prior_core_type_audit"]["receipt"]["status"]=="PASS" and
            r2["prior_core_type_audit"]["receipt"]["public_type_count"]==19,
            "Measured Guard2 two pass, two consumed failures, four uninvoked and prior Core19")
    r3=json.loads(get_blob(m["guard3_restoration"]))
    prior3=json.loads(get_blob(r3["original_manifest"]))
    batch3=json.loads(get_blob(r3["batch"]))
    require(prior3["runtime"]==m["runtime"] and prior3["limits"]==m["limits"] and
            prior3["restoration"]==m["restoration"] and prior3["guard2_restoration"]==m["guard2_restoration"],
            "Same Guard3 runtime, limits and preceding restoration identities")
    require(batch3["run_id"]==52939475273 and
            batch3["head"]=="1b8dd7f25b463b8a494349ea2b124aa01b0043f0" and batch3["attempt"]==1 and
            batch3["manifest"]==r3["original_manifest"] and batch3["selection"]==r3["original_selection"] and
            [r["index"] for r in batch3["results"]]==[0,1,2,4,5] and
            [r["status"] for r in batch3["results"]]==["PASS","PASS","REJECTED","PASS","REJECTED"] and
            [r["index"] for r in batch3["uninvoked"]]==[3] and
            all(r["status"]=="EXPLICIT_UNINVOKED" and r["compiler_invocations"]==0 for r in batch3["uninvoked"]) and
            batch3["source_compiler_invocations"]==batch3["new_guard_source_compiler_invocations"]==5 and
            batch3["dependency_cache_compiler_invocations"]==batch3["restored_provider_compiler_invocations"]==0 and
            batch3["prior_fresh_objects_copied"]==9 and
            batch3["imported_type_audit_compiler_invocations"]==3 and
            batch3["imported_type_audit_results"]==[r["receipt"] for r in r3["prior_public_type_audits"]],
            "Measured Guard3 three pass, two consumed failures, one uninvoked and passed39 types")
    r4=json.loads(get_blob(m["guard4_restoration"]))
    prior4=json.loads(get_blob(r4["original_manifest"]))
    batch4=json.loads(get_blob(r4["batch"]))
    require(prior4["runtime"]==m["runtime"] and prior4["limits"]==m["limits"] and
            all(prior4[key]==m[key] for key in ("restoration","guard2_restoration","guard3_restoration")),
            "Same Guard4 runtime, limits and preceding restoration identities")
    require(batch4["run_id"]==52943525384 and
            batch4["head"]=="90d5ae85278419e111c7b13d47525efda33b7fd3" and batch4["attempt"]==1 and
            batch4["manifest"]==r4["original_manifest"] and batch4["selection"]==r4["original_selection"] and
            [r["index"] for r in batch4["results"]]==[0,1,2,3,4,6] and
            [r["status"] for r in batch4["results"]]==["PASS","PASS","PASS","REJECTED","PASS","PASS"] and
            [r["index"] for r in batch4["uninvoked"]]==[5,7] and
            all(r["status"]=="EXPLICIT_UNINVOKED" and r["compiler_invocations"]==0 for r in batch4["uninvoked"]) and
            batch4["source_compiler_invocations"]==batch4["new_guard_source_compiler_invocations"]==6 and
            batch4["dependency_cache_compiler_invocations"]==batch4["restored_provider_compiler_invocations"]==0 and
            batch4["prior_fresh_objects_copied"]==12 and
            batch4["imported_type_audit_compiler_invocations"]==5 and
            batch4["imported_type_audit_results"]==[r["receipt"] for r in r4["prior_public_type_audits"]],
            "Measured Guard4 five pass, one consumed failure, two uninvoked and passed65 types")
    quarantine=json.loads(get_blob(m["guard5_quarantine"]))
    prior5=json.loads(get_blob(quarantine["original_manifest"]))
    batch5=json.loads(get_blob(quarantine["batch"]))
    require(prior5["runtime"]==m["runtime"] and prior5["limits"]==m["limits"] and
            all(prior5[key]==m[key] for key in ("restoration","guard2_restoration","guard3_restoration","guard4_restoration")) and
            batch5["run_id"]==52946897886 and batch5["head"]=="1bb553c81dea605e3dc2f742686402beac5ced6a" and
            batch5["attempt"]==1 and batch5["manifest"]==quarantine["original_manifest"] and
            batch5["selection"]==quarantine["original_selection"] and
            [r["index"] for r in batch5["results"]]==[0,3] and
            [r["status"] for r in batch5["results"]]==["IMPORT_TYPE_AUDIT_REJECTED","REJECTED"] and
            [r["index"] for r in batch5["uninvoked"]]==[1,2] and
            all(r["status"]=="EXPLICIT_UNINVOKED" and r["compiler_invocations"]==0 for r in batch5["uninvoked"]),
            "Exact measured Guard5 outcomes without any admission reinterpretation")
    r6=json.loads(get_blob(m["guard6_restoration"]))
    prior6=json.loads(get_blob(r6["original_manifest"]))
    batch6=json.loads(get_blob(r6["batch"]))
    require(r6["historical_guard5_quarantine"]==m["guard5_quarantine"] and
            prior6["runtime"]==m["runtime"] and prior6["limits"]==m["limits"] and
            all(prior6[k]==m[k] for k in ("restoration","guard2_restoration","guard3_restoration",
                "guard4_restoration","guard5_quarantine")) and
            batch6["run_id"]==52950585732 and
            batch6["head"]=="23cd20bbd3dcdf12aac0819b7d9ea3b81c5451b5" and batch6["attempt"]==1 and
            batch6["manifest"]==r6["original_manifest"] and batch6["selection"]==r6["original_selection"] and
            [r["index"] for r in batch6["results"]]==[0,2,3] and
            [r["status"] for r in batch6["results"]]==["REJECTED","PASS","REJECTED"] and
            [r["index"] for r in batch6["uninvoked"]]==[1] and
            batch6["uninvoked"][0]["status"]=="EXPLICIT_UNINVOKED" and
            batch6["uninvoked"][0]["compiler_invocations"]==0 and
            batch6["quarantined_object_qualification"]["status"]=="PASS" and
            batch6["quarantined_object_qualification"]["ready"] is True,
            "Exact actual Guard6 same-object qualification and source dispositions")
    r7=json.loads(get_blob(m["guard7_restoration"]))
    prior7=json.loads(get_blob(r7["original_manifest"]))
    batch7=json.loads(get_blob(r7["batch"]))
    require(prior7["runtime"]==m["runtime"] and prior7["limits"]==m["limits"] and
            all(prior7[k]==m[k] for k in ("restoration","guard2_restoration","guard3_restoration",
                "guard4_restoration","guard5_quarantine","guard6_restoration")) and
            batch7["run_id"]==52955102042 and
            batch7["head"]=="5c7e7c6dbe579cddabf97028b6b7646e489b2db2" and batch7["attempt"]==1 and
            batch7["manifest"]==r7["original_manifest"] and batch7["selection"]==r7["original_selection"] and
            [r["index"] for r in batch7["results"]]==[0,2,3,4,6,7] and
            [r["status"] for r in batch7["results"]]==["REJECTED","PASS","PASS","REJECTED","PASS","PASS"] and
            [r["index"] for r in batch7["uninvoked"]]==[1,5] and
            all(r["status"]=="EXPLICIT_UNINVOKED" and r["compiler_invocations"]==0 for r in batch7["uninvoked"]) and
            batch7["source_compiler_invocations"]==batch7["new_guard_source_compiler_invocations"]==6 and
            batch7["dependency_cache_compiler_invocations"]==batch7["restored_provider_compiler_invocations"]==0 and
            batch7["prior_fresh_objects_copied"]==19 and
            batch7["imported_type_audit_compiler_invocations"]==4,
            "Exact actual Guard7 four source/type passes, two failures and two no-entry subjects")
    r8=json.loads(get_blob(m["guard8_restoration"]))
    prior8=json.loads(get_blob(r8["original_manifest"]))
    batch8=json.loads(get_blob(r8["batch"]))
    q8=json.loads(get_blob(m["guard8_quarantine"]))
    require(prior8["runtime"]==m["runtime"] and prior8["limits"]==m["limits"] and
            all(prior8[k]==m[k] for k in ("restoration","guard2_restoration","guard3_restoration",
                "guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration")) and
            q8["original_manifest"]==r8["original_manifest"] and q8["batch"]==r8["batch"] and
            q8["original_selection"]==r8["original_selection"] and
            batch8["run_id"]==52959955222 and
            batch8["head"]=="469383b0f992b610a0f76d7190b5e61dc4e46d6b" and batch8["attempt"]==1 and
            batch8["manifest"]==r8["original_manifest"] and batch8["selection"]==r8["original_selection"] and
            [r["index"] for r in batch8["results"]]==list(range(6)) and
            [r["status"] for r in batch8["results"]]==["PASS"]*4+["IMPORT_TYPE_AUDIT_REJECTED","REJECTED"] and
            [r["index"] for r in batch8["uninvoked"]]==[6] and
            batch8["uninvoked"][0]["status"]=="EXPLICIT_UNINVOKED" and
            batch8["uninvoked"][0]["compiler_invocations"]==0 and
            batch8["source_compiler_invocations"]==batch8["new_guard_source_compiler_invocations"]==6 and
            batch8["dependency_cache_compiler_invocations"]==batch8["restored_provider_compiler_invocations"]==0 and
            batch8["prior_fresh_objects_copied"]==23 and
            batch8["imported_type_audit_compiler_invocations"]==5,
            "Exact original Guard8 four qualified passes, one quarantine, one failure and one no-entry")
    r9=json.loads(get_blob(m["guard9_restoration"]))
    prior9=json.loads(get_blob(r9["original_manifest"]));batch9=json.loads(get_blob(r9["batch"]))
    require(prior9["runtime"]==m["runtime"] and prior9["limits"]==m["limits"] and
            all(prior9[k]==m[k]==v for k,v in r9["prior_restorations"].items()) and
            prior9["quarantined_public_type_audit"]==m["historical_guard9_quarantined_public_type_audit"] and
            batch9["run_id"]==52964289516 and batch9["head"]=="bff5c1d84ff418e104af099a7d8c7ed05429f2c8" and
            batch9["attempt"]==1 and batch9["manifest"]==r9["original_manifest"] and
            batch9["selection"]==r9["original_selection"] and
            [r["index"] for r in batch9["results"]]==[0,1,2,3] and
            [r["status"] for r in batch9["results"]]==["PASS","PASS","PASS","REJECTED"] and
            [r["index"] for r in batch9["uninvoked"]]==[4] and
            batch9["uninvoked"][0]["status"]=="EXPLICIT_UNINVOKED" and
            batch9["uninvoked"][0]["compiler_invocations"]==0 and
            batch9["source_compiler_invocations"]==batch9["new_guard_source_compiler_invocations"]==4 and
            batch9["imported_type_audit_compiler_invocations"]==4 and
            batch9["quarantined_imported_type_audit_compiler_invocations"]==1 and
            batch9["quarantined_original_proof_recompilations"]==0 and
            batch9["restored_provider_compiler_invocations"]==0 and
            batch9["quarantined_object_qualification"]["status"]=="PASS" and
            batch9["quarantined_object_qualification"]["ready"] is True,
            "Exact actual Guard9 admissions and consumed/uninvoked outcomes")
    r10=json.loads(get_blob(m["guard10_restoration"]))
    prior10=json.loads(get_blob(r10["original_manifest"]));batch10=json.loads(get_blob(r10["batch"]))
    require(prior10["runtime"]==m["runtime"] and prior10["limits"]==m["limits"] and
            all(prior10[k]==m[k]==v for k,v in r10["prior_restorations"].items()) and
            batch10["run_id"]==52968982137 and batch10["head"]=="7f16d41ada8a8251642552b82b7c5ffc237752c1" and
            batch10["attempt"]==1 and batch10["manifest"]==r10["original_manifest"] and
            batch10["selection"]==r10["original_selection"] and
            [r["index"] for r in batch10["results"]]==[0,1,2,3] and
            [r["status"] for r in batch10["results"]]==["PASS","PASS","REJECTED","PASS"] and
            batch10["uninvoked"]==[] and
            batch10["source_compiler_invocations"]==batch10["new_guard_source_compiler_invocations"]==4 and
            batch10["dependency_cache_compiler_invocations"]==batch10["restored_provider_compiler_invocations"]==0 and
            batch10["prior_fresh_objects_copied"]==31 and
            batch10["imported_type_audit_compiler_invocations"]==3 and
            m["historical_guard10_computational_probe"]==prior10["computational_probe"]==
                r10["historical_computational_probe"],
            "Exact Guard10 three qualified passes, one failure and historical computation")
    r11=json.loads(get_blob(m["guard11_restoration"]))
    prior11=json.loads(get_blob(r11["original_manifest"]));batch11=json.loads(get_blob(r11["batch"]))
    require(prior11["runtime"]==m["runtime"] and prior11["limits"]==m["limits"] and
            all(prior11[k]==m[k]==v for k,v in r11["prior_restorations"].items()) and
            batch11["run_id"]==52973407259 and batch11["head"]=="22b2a71228b5c784eba61789a78d9b4929de6de7" and
            batch11["attempt"]==1 and batch11["manifest"]==r11["original_manifest"] and
            batch11["selection"]==r11["original_selection"] and
            [r["index"] for r in batch11["results"]]==[0,1,2] and
            [r["status"] for r in batch11["results"]]==["PASS","PASS","PASS"] and
            batch11["uninvoked"]==[] and
            batch11["source_compiler_invocations"]==batch11["new_guard_source_compiler_invocations"]==3 and
            batch11["dependency_cache_compiler_invocations"]==batch11["restored_provider_compiler_invocations"]==0 and
            batch11["prior_fresh_objects_copied"]==34 and
            batch11["imported_type_audit_compiler_invocations"]==3 and
            batch11["prior_passed_type_audit_reexecutions"]==0,
            "Exact Guard11 three source and complete imported-type passes")
    r12=json.loads(get_blob(m["guard12_restoration"]))
    prior12=json.loads(get_blob(r12["original_manifest"]));batch12=json.loads(get_blob(r12["batch"]))
    require(prior12["runtime"]==m["runtime"] and prior12["limits"]==m["limits"] and
            all(prior12[k]==m[k]==v for k,v in r12["prior_restorations"].items()) and
            batch12["run_id"]==52977167127 and batch12["head"]=="3d82f5974a0e60b930378ba087905debaaff0829" and
            batch12["attempt"]==1 and batch12["manifest"]==r12["original_manifest"] and
            batch12["selection"]==r12["original_selection"] and
            [r["index"] for r in batch12["results"]]==[0,1,2,3,4,5] and
            [r["status"] for r in batch12["results"]]==["PASS"]*6 and
            batch12["uninvoked"]==[] and
            batch12["source_compiler_invocations"]==batch12["new_guard_source_compiler_invocations"]==6 and
            batch12["dependency_cache_compiler_invocations"]==batch12["restored_provider_compiler_invocations"]==0 and
            batch12["prior_fresh_objects_copied"]==37 and
            batch12["imported_type_audit_compiler_invocations"]==6 and
            batch12["prior_passed_type_audit_reexecutions"]==0,
            "Exact Guard12 six source and complete imported-type passes")
    r13=json.loads(get_blob(m["guard13_restoration"]))
    prior13=json.loads(get_blob(r13["original_manifest"]));batch13=json.loads(get_blob(r13["batch"]))
    require(prior13["runtime"]==m["runtime"] and prior13["limits"]==m["limits"] and
            all(prior13[k]==m[k]==v for k,v in r13["prior_restorations"].items()) and
            batch13["run_id"]==52983174426 and batch13["head"]=="f2da6fbf5aeee2bc501b1a6f9be1b5a6bbef0ede" and
            batch13["attempt"]==1 and batch13["manifest"]==r13["original_manifest"] and
            batch13["selection"]==r13["original_selection"] and
            [r["index"] for r in batch13["results"]]==[0,3,4] and
            [r["status"] for r in batch13["results"]]==["REJECTED","PASS","PASS"] and
            [r["index"] for r in batch13["uninvoked"]]==[1,2] and
            all(r["status"]=="EXPLICIT_UNINVOKED" and r["compiler_invocations"]==0 for r in batch13["uninvoked"]) and
            batch13["source_compiler_invocations"]==batch13["new_guard_source_compiler_invocations"]==3 and
            batch13["dependency_cache_compiler_invocations"]==batch13["restored_provider_compiler_invocations"]==0 and
            batch13["prior_fresh_objects_copied"]==43 and
            batch13["imported_type_audit_compiler_invocations"]==2 and
            batch13["prior_passed_type_audit_reexecutions"]==0,
            "Exact Guard13 two qualified passes, one rejection and two no-entry sources")
    r14=json.loads(get_blob(m["guard14_restoration"]))
    prior14=json.loads(get_blob(r14["original_manifest"]));batch14=json.loads(get_blob(r14["batch"]))
    q14=json.loads(get_blob(m["guard14_quarantine"]))
    require(prior14["runtime"]==m["runtime"] and prior14["limits"]==m["limits"] and
            all(prior14[k]==m[k]==v for k,v in r14["prior_restorations"].items()) and
            batch14["run_id"]==52989664476 and batch14["head"]=="036ded3ca8fa54f2d9a86531f2096f8174026b45" and
            batch14["attempt"]==1 and batch14["manifest"]==r14["original_manifest"] and
            batch14["selection"]==r14["original_selection"] and
            [r["index"] for r in batch14["results"]]==list(range(9)) and
            [r["status"] for r in batch14["results"]]==["PASS"]*5+["IMPORT_TYPE_AUDIT_REJECTED"]+["PASS"]*3 and
            all(r["original"]["status"]=="PASS" for r in batch14["results"]) and
            batch14["uninvoked"]==[] and
            batch14["source_compiler_invocations"]==batch14["new_guard_source_compiler_invocations"]==9 and
            batch14["dependency_cache_compiler_invocations"]==batch14["restored_provider_compiler_invocations"]==0 and
            batch14["prior_fresh_objects_copied"]==45 and
            batch14["imported_type_audit_compiler_invocations"]==9 and
            batch14["prior_passed_type_audit_reexecutions"]==0,
            "Exact Guard14 eight complete passes and one source-pass type-held original")
    require(q14["original_manifest"]==r14["original_manifest"] and q14["batch"]==r14["batch"] and
            q14["cache"]==r14["cache"] and q14["inventory"]==r14["inventory"] and
            q14["root_acceptance"]==r14["root_acceptance"] and
            q14["root_custody_review"]==r14["root_custody_review"] and
            q14["original_held_record"]==r14["original_held"][0] and
            q14["original_subject"]==prior14["build_order"][5] and
            q14["source"]==prior14["build_order"][5]["source"] and
            q14["currently_usable"] is False and q14["proof_source_reentry_allowed"] is False and
            q14["original_qualification_overwritten"] is False and
            q14["new_driver"]==m["quarantined_public_type_audit"] and
            a["prior_imported_type_audit_reexecutions"]==0 and
            a["quarantined_original_objects_copied"]==0 and
            a["quarantined_proof_source_recompilations"]==0 and
            a["quarantined_imported_type_audit_invocations_max"]==0,
            "Historical held-object inputs retained; no current type audit is authorized")
    r15=json.loads(get_blob(m["guard15_restoration"]))
    prior15=json.loads(get_blob(r15["original_manifest"]));batch15=json.loads(get_blob(r15["batch"]))
    require(prior15["runtime"]==m["runtime"] and prior15["limits"]==m["limits"] and
            all(prior15[k]==m[k]==v for k,v in r15["prior_restorations"].items()) and
            r15["original_quarantine_descriptor"]==m["guard14_quarantine"] and
            r15["historical_driver_descriptor"]==m["quarantined_public_type_audit"] and
            batch15["run_id"]==52995894788 and batch15["head"]=="1d433e8898c34d63b16b6da34c4d6f7bd5d68a92" and
            batch15["attempt"]==1 and batch15["manifest"]==r15["original_manifest"] and
            batch15["selection"]==r15["original_selection"] and
            [r["index"] for r in batch15["results"]]==[0,2] and
            all(r["status"]=="REJECTED" for r in batch15["results"]) and
            [r["index"] for r in batch15["uninvoked"]]==[1,3] and
            all(r["status"]=="EXPLICIT_UNINVOKED" and r["compiler_invocations"]==0 for r in batch15["uninvoked"]) and
            batch15["source_compiler_invocations"]==batch15["new_guard_source_compiler_invocations"]==2 and
            batch15["dependency_cache_compiler_invocations"]==batch15["restored_provider_compiler_invocations"]==0 and
            batch15["prior_fresh_objects_copied"]==53 and batch15["prior_passed_type_audit_reexecutions"]==0 and
            batch15["imported_type_audit_compiler_invocations"]==batch15["quarantined_imported_type_audit_compiler_invocations"]==1,
            "Exact Guard15 two rejected sources, two no-entry sources and one successful audit-only entry")
    qualified15=json.loads(get_blob(m["historical_guard15_same_object_qualification"]))
    require(m["historical_guard15_same_object_qualification"]==r15["qualification"]["pin"] and
            qualified15==batch15["quarantined_object_qualification"]==r15["accepted"]["current_qualification"]["whole"] and
            qualified15["status"]=="PASS" and qualified15["ready"] is True and
            qualified15["object"]==q14["object"] and qualified15["source"]==q14["source"] and
            qualified15["original_proof_recompilations"]==0 and
            qualified15["corrected_imported_type_audit"]["status"]=="PASS" and
            m["source_reviews"]["guard15_custody"]==r15["root_custody_review"] and
            m["source_reviews"]["guard15_accepted_return"]==r15["root_acceptance"],
            "Actual Guard15 passed audit qualifies the same Guard14 proof object")
    r16=json.loads(get_blob(m["guard16_restoration"]))
    prior16=json.loads(get_blob(r16["original_manifest"]));batch16=json.loads(get_blob(r16["batch"]))
    require(prior16["runtime"]==m["runtime"] and prior16["limits"]==m["limits"] and
            all(prior16[k]==m[k]==value for k,value in r16["prior_restorations"].items()) and
            m["historical_guard16_manifest"]==r16["original_manifest"] and
            m["historical_guard16_parent_selection_overlay"]==prior16["current_parent_selection_overlay"] and
            a["historical_guard16_authority"]==r16["original_authority"] and
            batch16["run_id"]==53001143093 and batch16["head"]=="778911abb987b9c3b064533dc154cd1f4640f802" and
            batch16["attempt"]==1 and batch16["manifest"]==r16["original_manifest"] and
            batch16["selection"]==r16["original_selection"] and
            [row["index"] for row in batch16["results"]]==list(range(7)) and
            [row["status"] for row in batch16["results"]]==["PASS","REJECTED","PASS","PASS","PASS","PASS","REJECTED"] and
            batch16["uninvoked"]==[] and
            batch16["source_compiler_invocations"]==batch16["new_guard_source_compiler_invocations"]==7 and
            batch16["dependency_cache_compiler_invocations"]==batch16["restored_provider_compiler_invocations"]==0 and
            batch16["prior_fresh_objects_copied"]==54 and batch16["prior_passed_type_audit_reexecutions"]==0 and
            batch16["imported_type_audit_compiler_invocations"]==5 and
            all(row["status"]=="PASS" for row in batch16["imported_type_audit_results"]) and
            m["source_reviews"]["guard16_custody"]==r16["root_custody_review"] and
            m["source_reviews"]["guard16_accepted_five"]==r16["root_acceptance"],
            "Exact Guard16 five qualified passes and two consumed source failures")
    r17=json.loads(get_blob(m["guard17_restoration"]))
    prior17=json.loads(get_blob(r17["original_manifest"]));batch17=json.loads(get_blob(r17["batch"]))
    require(prior17["runtime"]==m["runtime"] and prior17["limits"]==m["limits"] and
            all(prior17[k]==m[k]==value for k,value in r17["prior_restorations"].items()) and
            m["historical_guard17_manifest"]==r17["original_manifest"] and
            m["historical_guard17_parent_selection_overlay"]==prior17["current_parent_selection_overlay"] and
            a["historical_guard17_authority"]==r17["original_authority"] and
            batch17["run_id"]==53006821258 and batch17["head"]=="0da61a994bdb8a99d6bad212e0fc06e63223b992" and
            batch17["attempt"]==1 and batch17["manifest"]==r17["original_manifest"] and
            batch17["selection"]==r17["original_selection"] and
            [row["index"] for row in batch17["results"]]==list(range(4)) and
            [row["status"] for row in batch17["results"]]==["PASS","PASS","REJECTED","PASS"] and
            batch17["uninvoked"]==[] and
            batch17["source_compiler_invocations"]==batch17["new_guard_source_compiler_invocations"]==4 and
            batch17["dependency_cache_compiler_invocations"]==batch17["restored_provider_compiler_invocations"]==0 and
            batch17["prior_fresh_objects_copied"]==59 and batch17["prior_passed_type_audit_reexecutions"]==0 and
            batch17["imported_type_audit_compiler_invocations"]==3 and
            all(row["status"]=="PASS" for row in batch17["imported_type_audit_results"]) and
            m["source_reviews"]["guard17_custody"]==r17["root_custody_review"] and
            m["source_reviews"]["guard17_accepted_three"]==r17["root_acceptance"],
            "Exact Guard17 three qualified passes and one consumed source failure")
    external=m["root361_copy"]
    copy_descriptor=json.loads(get_blob(external["descriptor"]))
    copy_plan=json.loads(get_blob(external["plan"]))
    copy_peer=json.loads(get_blob(external["independent_peer"]))
    require(copy_peer["status"]==external["peer_status"] and
            copy_peer["subject"]["helper"]==external["helper"] and
            copy_peer["subject"]["descriptor"]==external["descriptor"] and
            copy_peer["subject"]["interface"]==external["interface"] and
            copy_peer["subject"]["full_api"]==external["author_api"] and
            copy_descriptor["plan"]==external["plan"] and
            copy_descriptor["counts"]==external["counts"] and
            copy_descriptor["transport"]==external["transport"] and
            external["namespace_isolated"] is True and
            external["entry_function"]=="restore_root361_cofinal_copy" and
            all(external[k]==0 for k in ("source_compiler_invocations","provider_compiler_invocations",
                "checker_invocations","imported_type_audit_invocations","new_full_public_type_credit")) and
            external["counts"]["copy_modules"]==21 and
            external["counts"]["copied_object_bytes"]==8934672 and
            external["counts"]["full_public_type_audits_granted"]==0,
            "Closed isolated exact Root361 copy component with unchanged original scopes")
    get_blob(external["helper"]);get_blob(external["interface"])
    get_blob(external["scope_qualification"]);get_blob(external["original_scope_join"])
    external_by_module={row["module"]:row for row in copy_plan["providers"]}
    copy_rows=[external_by_module[name] for name in copy_descriptor["copy_modules"]]
    require(len(external_by_module)==22 and len(copy_rows)==21 and
            sum(row["object"]["bytes"] for row in copy_rows)==8934672,
            "Exact21 original additional providers; one Foundation reuse")
    entered={r["source"]["git_blob"] for r in batch1["results"]+batch["results"]+
             batch3["results"]+batch4["results"]+batch5["results"]+batch6["results"]+batch7["results"]+batch8["results"]+batch9["results"]+batch10["results"]+batch11["results"]+batch12["results"]+batch13["results"]+batch14["results"]+batch15["results"]+batch16["results"]+batch17["results"]}
    targets=m["build_order"];ids=[t["source"]["git_blob"] for t in targets]
    require(len(targets)==len(set(t["module"] for t in targets))==len(set(ids))==5 and
            ids==a["source_ids"]==a["new_guard_source_ids"] and a["dependency_cache_source_ids"]==[],
            "Exact five fresh current source identities")
    require(not set(ids).intersection(entered) and not set(ids).intersection(consumed) and
            not set(ids).intersection(x["source"]["git_blob"] for x in r6["rows"]+r7["rows"]+r8["rows"]+r9["rows"]+r10["rows"]+r11["rows"]+r12["rows"]+r13["rows"]+r14["rows"]+[r15["accepted"]]+r16["rows"]+r17["rows"]+copy_rows),
            "No accepted or consumed source reentry")
    require(m["counts"]=={"restored_fresh_objects":62,"restored_object_bytes":46252208,"restored_original_ordered_axioms":565,"prior_core_public_types":19,"prior_guard3_public_types":39,"prior_guard4_public_types":65,"prior_guard6_public_types":33,"prior_guard7_public_types":39,"prior_guard8_public_types":43,"prior_guard9_public_types":37,"prior_guard10_public_types":18,"prior_imported_public_types":557,"quarantined_original_objects":0,"quarantined_object_bytes":0,"quarantined_imported_type_audits_max":0,"quarantined_public_types":0,"quarantined_ordered_audits":0,"quarantined_proof_source_recompilations":0,"dependency_cache_sources":0,"new_guard_sources":5,"source_processes_max":5,"dependency_ordered_axioms":0,"new_guard_ordered_axioms":47,"total_source_ordered_axioms":47,"source_bytes":53684,"imported_type_audits_max":5,"core_public_types":0,"new_public_types":65,"bounded_computational_sources":0,"bounded_computational_eval_commands":0,"prior_guard11_public_types":30,"prior_guard12_public_types":36,"prior_guard13_public_types":35,"prior_guard14_public_types":63,"prior_guard15_public_types":10,"prior_guard16_public_types":53,"prior_guard17_public_types":37,"root361_qualified_objects":21,"root361_object_bytes":8934672,"root361_new_full_public_type_credit":0,"total_restored_qualified_objects":83,"total_restored_object_bytes":55186880},
            "Exact current source, copied-object and imported-type counts")
    require(sum(t["source"]["bytes"] for t in targets)==53684 and
            sum(len(t["audits"]) for t in targets)==47,"Exact source and ordered audit totals")
    bundle=json.loads(get_blob(m["source_bundle"]))
    require(bundle["schema"]=="P196_ORIGINAL_GUARD18_COMPLETE_SOURCE_BUNDLE_V1" and
            len(bundle["rows"])==5 and bundle["source_byte_total"]==53684,"Whole five-source carrier")
    provider_rows=restoration["rows"]+r2["rows"]+r3["rows"]+r4["rows"]+r6["rows"]+r7["rows"]+r8["rows"]+r9["rows"]+r10["rows"]+r11["rows"]+r12["rows"]+r13["rows"]+r14["rows"]+[r15["accepted"]]+r16["rows"]+r17["rows"]+copy_rows
    seen={r["module"] for r in provider_rows}
    require(len(seen)==len(provider_rows)==83 and
            [r["module"] for r in restoration["rows"]]==[r["module"] for r in prior1["build_order"][:7]] and
            [r["module"] for r in r2["rows"]]==[r["module"] for r in prior["build_order"][:2]] and
            [r["module"] for r in r3["rows"]]==[prior3["build_order"][i]["module"] for i in (0,1,4)] and
            [r["module"] for r in r4["rows"]]==[prior4["build_order"][i]["module"] for i in (0,1,2,4,6)] and
            [r["module"] for r in r6["rows"]]==["P196.OriginalForwardImage.FiniteNFA",
                                             "P196.OriginalArithmeticGuard.CollaredNine"] and
            [r["module"] for r in r7["rows"]]==[prior7["build_order"][i]["module"] for i in (2,3,6,7)] and
            [r["module"] for r in r8["rows"]]==[prior8["build_order"][i]["module"] for i in (0,1,2,3)] and
            [r["module"] for r in r9["rows"]]==[prior9["build_order"][i]["module"] for i in (0,1,2)]+[q8["module"]] and
            [r["module"] for r in r10["rows"]]==[prior10["build_order"][i]["module"] for i in (0,1,3)] and
            [r["module"] for r in r11["rows"]]==[prior11["build_order"][i]["module"] for i in (0,1,2)] and
            [r["module"] for r in r12["rows"]]==[prior12["build_order"][i]["module"] for i in (0,1,2,3,4,5)] and
            [r["module"] for r in r13["rows"]]==[prior13["build_order"][i]["module"] for i in (3,4)] and
            [r["module"] for r in r14["rows"]]==[prior14["build_order"][i]["module"] for i in (0,1,2,3,4,6,7,8)] and
            [r["module"] for r in r16["rows"]]==[prior16["build_order"][i]["module"] for i in (0,2,3,4,5)] and
            [r["module"] for r in r17["rows"]]==[prior17["build_order"][i]["module"] for i in (0,1,3)],
            "Exact62 native and21 additional original qualified providers")
    graph=json.loads(get_blob(m["current_dependency_bindings"]))
    require(graph["counts"]=={"providers":83,"native_providers":62,"root361_providers":21,"quarantined":0,"selected":5,"modules":88,"selected_import_edges":8,"missing":0,"cycles":0} and
            [(r["module"],r["source"],r["object"]) for r in graph["providers"]]==
            [(r["module"],r["source"],r["object"]) for r in provider_rows] and
            graph["selected"]==[{"index":t["index"],"module":t["module"],"source":t["source"],"imports":t["imports"],
                "role":t["role"],"partition":t["partition"],"evidence_kind":t["evidence_kind"]} for t in targets] and
            graph["quarantined"]==[],
            "Current83 qualified providers and five-source dependency bindings")
    overlay=json.loads(get_blob(m["current_parent_selection_overlay"]))
    acceptance17=json.loads(get_blob(r17["root_acceptance"]))
    require(overlay["status"]=="CURRENT_SELECTION_BINDINGS_NOT_NATIVE_ACCEPTANCE" and
            overlay["original_guard17_manifest"]==r17["original_manifest"] and
            overlay["original_guard17_batch"]==r17["batch"] and overlay["original_guard17_cache"]==r17["cache"] and
            overlay["root_custody_review"]==r17["root_custody_review"] and
            overlay["root_accepted_three"]==r17["root_acceptance"] and
            overlay["physical_evidence_commit"]==r17["physical_evidence_commit"] and
            overlay["selected_subjects"]==[{"module":t["module"],"source":t["source"],
                "author_api":t["author_api"]} for t in targets] and
            overlay["current_qualified_parents"]==graph["providers"][59:62] and
            overlay["root361_copy"]==graph["root361_copy"]==external and
            overlay["original_failed"]==acceptance17["failed"] and
            overlay["original_uninvoked"]==batch17["uninvoked"] and
            overlay["historical_same_object_qualification"]==m["historical_guard15_same_object_qualification"] and
            overlay["current_selected_dependencies"]==[e for e in graph["selected_import_edges"]
                if e["kind"]=="EARLIER_SELECTED_NEW_SOURCE"] and
            overlay["source_changes"]==overlay["source_execution"]==overlay["provider_replay"]==0,
            "Exact current source selection and original outcomes without rewriting historical APIs")
    for i,t in enumerate(targets):
        source=get_blob(t["source"]);text=source.decode("utf-8")
        require(t["index"]==t["new_subject_index"]==i and t["role"]=="new_guard_source" and
                t["relative_source"]==t["module"].replace(".","/")+".lean","Exact current subject binding")
        require(imports_of(source)==t["imports"] and
                all(name in seen or name in OFFICIAL_SDK_MODULES for name in t["imports"]),
                "Exact topologically closed subject imports")
        require([x for x in text.splitlines() if x.startswith("set_option ")]==t["options"] and
                [x for x in text.splitlines() if x.startswith("#print axioms ")]==t["literal_ordered_audits"],
                "Exact selected options and ordered source commands")
        row=bundle["rows"][i]
        require(row["module"]==t["module"] and row["source"]==t["source"] and row["role"]==t["role"] and
                row["full_source"].encode("utf-8")==source,"Whole selected source bytes")
        require(not re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b",text,re.M),
                "No new-source proof bypass")
        api=json.loads(get_blob(t["author_api"]));peer=json.loads(get_blob(t["independent_peer"]))
        binding=t["source_authority_binding"]
        api_source=api
        for key in binding["api_source_path"]: api_source=api_source[key]
        peer_source=peer
        for key in binding["peer_source_path"]: peer_source=peer_source[key]
        require(api_source==peer_source==t["source"] and peer["status"]==binding["peer_status"] and
                m["source_reviews"]["subjects"][i]=={"module":t["module"],"source":t["source"],
                    "author_api":t["author_api"],"independent_peer":t["independent_peer"],
                    "source_authority_binding":binding},"Exact closed current source and peer binding")
        if "driver_authority" in t:
            db=t["driver_authority"];dp=json.loads(get_blob(db["independent_peer"]));driver_pin=dp
            for key in db["peer_driver_path"]: driver_pin=driver_pin[key]
            require(driver_pin==t["public_type_audit"]["source"] and dp["status"]==db["peer_status"],
                    "Exact independently reviewed corrected or added imported driver")
            if "overlay" in db:
                overlay=json.loads(get_blob(db["overlay"]))
                require(overlay["subject"]==t["source"] and overlay["base_complete_api"]==t["author_api"] and
                        overlay["driver"]["source"]==driver_pin,"Exact unchanged Transfer driver overlay")
        require(t["status"]=="FRESH_NEW_SOURCE_UNCOMPILED" and
                t["partition"]=="new_original_target_source","Exact reviewed new source-only subject")
        require(t["evidence_kind"]=="LEAN_THEOREM_AND_DEFINITION_SOURCE",
                "Only the five fixed current proof sources are selected")
        seen.add(t["module"])
    types=json.loads(get_blob(m["public_types"]))
    require(types["schema"]=="P196_ORIGINAL_GUARD18_PUBLIC_TYPE_CONTRACTS_V1" and
            len(types["core"]["rows"])==19 and
            [len(x["rows"]) for x in types["prior_guard3_passed_modules"]]==[15,18,6] and
            [len(x["rows"]) for x in types["prior_guard4_passed_modules"]]==[18,9,10,16,12] and
            [len(x["rows"]) for x in types["prior_guard6_passed_modules"]]==[27,6] and
            [len(x["rows"]) for x in types["prior_guard7_passed_modules"]]==[28,3,6,2] and
            [len(x["rows"]) for x in types["prior_guard8_passed_modules"]]==[24,2,6,11] and
            [len(x["rows"]) for x in types["prior_guard9_passed_modules"]]==[14,5,10,8] and
            [len(x["rows"]) for x in types["prior_guard10_passed_modules"]]==[11,3,4] and
            [len(x["rows"]) for x in types["prior_guard11_passed_modules"]]==[11,12,7] and
            [len(x["rows"]) for x in types["prior_guard12_passed_modules"]]==[14,9,4,3,2,4] and
            [len(x["rows"]) for x in types["prior_guard13_passed_modules"]]==[16,19] and
            [len(x["rows"]) for x in types["prior_guard14_passed_modules"]]==[4,8,5,6,6,19,3,12] and
            [len(x["rows"]) for x in types["prior_guard15_passed_modules"]]==[10] and
            [len(x["rows"]) for x in types["prior_guard16_passed_modules"]]==[6,17,6,16,8] and
            [len(x["rows"]) for x in types["prior_guard17_passed_modules"]]==[11,7,19] and
            [len(x["rows"]) for x in types["new_modules"]]==[24,11,7,20,3] and
            types["counts"]["external_root361_full_public_type_credit"]==0 and
            types["prior_guard15_passed_modules"][0]["module"]==q14["module"] and
            types["prior_guard15_passed_modules"][0]["source"]==q14["source"] and
            types["historical_guard15_quarantine_type_contract"]["driver"]==m["quarantined_public_type_audit"]==q14["new_driver"],
            "557 prior passed types and65 fresh public types; Root361 scopes preserved with zero new full-type credit")
    drivers=m["new_source_public_type_audits"]
    require(len(drivers)==5 and drivers==types["drivers"] and
            m["prior_core_public_type_audit"]==r2["prior_core_type_audit"] and
            m["prior_guard3_public_type_audits"]==r3["prior_public_type_audits"] and
            m["prior_guard4_public_type_audits"]==r4["prior_public_type_audits"] and
            [x["receipt"] for x in m["prior_guard6_public_type_audits"]]==batch6["imported_type_audit_results"] and
            [x["receipt"] for x in m["prior_guard7_public_type_audits"]]==batch7["imported_type_audit_results"] and
            [x["receipt"] for x in m["prior_guard8_public_type_audits"]]==batch8["imported_type_audit_results"][:4] and
            [x["receipt"] for x in m["prior_guard9_public_type_audits"]]==batch9["imported_type_audit_results"] and
            [x["receipt"] for x in m["prior_guard10_public_type_audits"]]==batch10["imported_type_audit_results"] and
            [x["receipt"] for x in m["prior_guard11_public_type_audits"]]==batch11["imported_type_audit_results"] and
            [x["receipt"] for x in m["prior_guard12_public_type_audits"]]==batch12["imported_type_audit_results"] and
            [x["receipt"] for x in m["prior_guard13_public_type_audits"]]==batch13["imported_type_audit_results"] and
            [x["receipt"] for x in m["prior_guard14_public_type_audits"]]==
                [batch14["imported_type_audit_results"][i] for i in (0,1,2,3,4,6,7,8)] and
            [x["receipt"] for x in m["prior_guard15_public_type_audits"]]==batch15["imported_type_audit_results"] and
            [x["receipt"] for x in m["prior_guard16_public_type_audits"]]==batch16["imported_type_audit_results"] and
            [x["receipt"] for x in m["prior_guard17_public_type_audits"]]==batch17["imported_type_audit_results"] and
            m["public_type_audits_by_module"]==dict(zip([t["module"] for t in targets],drivers)),
            "Five current drivers and all prior passed type evidence")
    for i,d in enumerate(drivers):
        require(types["new_modules"][i]["module"]==targets[i]["module"] and
                types["new_modules"][i]["source"]==targets[i]["source"] and
                d==targets[i]["public_type_audit"] and d["audits"]==targets[i]["audits"] and
                d["public_type_count"]==len(types["new_modules"][i]["rows"]),
                "Exact current public-type source binding")
        text=get_blob(d["source"]).decode("utf-8")
        require([x for x in text.splitlines() if x.startswith("#print axioms ")]==
                d["literal_ordered_audits"] and
                all(cmd=="#print axioms "+name or
                    cmd=="#print axioms "+name.removeprefix(targets[i]["module"]+".")
                    for cmd,name in zip(d["literal_ordered_audits"],d["audits"])) and
                len(d["literal_ordered_audits"])==len(d["audits"]) and
                len(re.findall(r"^example\b",text,re.M))==d["public_type_count"],
                "Exact complete public-type examples and ordered imported audits")
        require(not re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b",text,re.M),
                "No imported-type proof bypass")
    qd=m["quarantined_public_type_audit"];qb=m["source_reviews"]["historical_guard15_quarantined_audit"]
    qapi=json.loads(get_blob(qb["author_api"]));qpeer=json.loads(get_blob(qb["independent_peer"]))
    require(qb["module"]==q14["module"] and qb["original_source"]==q14["source"] and
            qb["original_object"]==q14["object"] and qb["original_held_custody"]==q14["root_held_custody"] and
            qb["author_api"]==q14["repair_api"] and qb["current_driver"]==qd["source"] and
            qpeer["status"]==qb["peer_status"]=="CLOSED_UNCHANGED_DRIVER_ONLY" and
            qpeer["author_api"]==qb["author_api"] and
            qpeer["source"]=={k:q14["source"][k] for k in ("git_blob","bytes","sha256")} and
            qpeer["current_driver"]=={k:qd["source"][k] for k in ("git_blob","bytes","sha256")} and
            qpeer["original_object"]==q14["object"] and
            qpeer["current_guard14_adoption"]==r14["root_acceptance"] and
            qpeer["current_guard14_cache"]==r14["cache"] and
            qapi["subjects"][0]["source"]==q14["source"] and
            qapi["public_type_drivers"][0]["source"]==qd["source"],
            "Exact independently reviewed held-object audit-only successor")
    protocol=qapi["audit_only_protocol"]
    require(protocol["restore_exact_original_object"]==q14["object"] and
            protocol["proof_source"]=={k:q14["source"][k] for k in ("git_blob","bytes","sha256")} and
            protocol["fresh_driver"]==qd["source"] and
            protocol["required_public_types"]==qd["public_type_count"]==10 and
            protocol["required_ordered_audits"]==qd["audits"]==prior14["build_order"][5]["audits"] and
            len(qd["audits"])==8 and protocol["admit_only_after_fresh_type_audit_pass"] is True and
            protocol["currently_usable"] is False and protocol["original_proof_recompilations"]==0 and
            protocol["accepted_provider_recompilations"]==0 and protocol["limits"]==m["limits"] and
            protocol["separate_official_object_checker"] is False and
            qd["source"]!=q14["old_driver"] and
            types["historical_guard14_held_type_contract"]["held_custody"]==q14["root_held_custody"],
            "Held proof is never selected and its original failed type result remains historical")
    qtext=get_blob(qd["source"]).decode("utf-8")
    require(qtext==qapi["public_type_drivers"][0]["source_text"] and
            len(re.findall(r"^example\b",qtext,re.M))==10 and
            [x for x in qtext.splitlines() if x.startswith("#print axioms ")]==qd["literal_ordered_audits"]==
                ["#print axioms "+name for name in qd["audits"]] and
            not re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b",qtext,re.M),
            "Complete corrected ten-type driver and eight exact ordered audits")
    qtypes=qapi["public_type_drivers"][0]["type_renderings"]
    require(len(qtypes)==10 and
            all(row["name"]==decl["qualified_name"] and
                row["full_type"]==decl["source_full_type"] and
                row["driver_full_type"]==decl["driver_full_type"] and
                row["complete_type_header"]==decl["source_header"] and row["example"] in qtext
                for row,decl in zip(types["prior_guard15_passed_modules"][0]["rows"],qtypes)),
            "Every complete held-source public type is retained in the corrected audit")
    require(m["historical_guard10_computational_probe"]==r10["historical_computational_probe"] and
            m["counts"]["bounded_computational_sources"]==0 and
            m["counts"]["bounded_computational_eval_commands"]==0,
            "Prior probe retained only as original copied computational evidence")
    (OUT/"MANIFEST.json").write_bytes(raw);(OUT/"SELECTION.json").write_bytes(selection_raw)
    save(OUT/"INPUTS_VERIFIED.json",{"status":"EIGHTY_THREE_QUALIFIED_PROVIDERS_FIVE_FRESH_SOURCES",
        "selection":m["selection"],"restoration":m["restoration"],"guard2_restoration":m["guard2_restoration"],
        "guard3_restoration":m["guard3_restoration"],"guard4_restoration":m["guard4_restoration"],
        "guard6_restoration":m["guard6_restoration"],"guard7_restoration":m["guard7_restoration"],
        "guard8_restoration":m["guard8_restoration"],"guard9_restoration":m["guard9_restoration"],
        "guard10_restoration":m["guard10_restoration"],"guard11_restoration":m["guard11_restoration"],
        "guard12_restoration":m["guard12_restoration"],"guard13_restoration":m["guard13_restoration"],
        "guard14_restoration":m["guard14_restoration"],"guard14_quarantine":m["guard14_quarantine"],
        "historical_guard15_quarantined_public_type_audit":m["quarantined_public_type_audit"],
        "guard15_restoration":m["guard15_restoration"],"guard16_restoration":m["guard16_restoration"],"guard17_restoration":m["guard17_restoration"],
        "root361_copy":m["root361_copy"],
        "historical_guard15_same_object_qualification":m["historical_guard15_same_object_qualification"],
        "current_parent_selection_overlay":m["current_parent_selection_overlay"],
        "source_bundle":m["source_bundle"],"public_types":m["public_types"],
        "prior_batches":[restoration["batch"],r2["batch"],r3["batch"],r4["batch"],quarantine["batch"],r6["batch"],r7["batch"],r8["batch"],r9["batch"],r10["batch"],r11["batch"],r12["batch"],r13["batch"],r14["batch"],r15["batch"],r16["batch"],r17["batch"]],
        "prior_fresh_objects_to_copy":62,"root361_objects_to_copy":21,"combined_objects_to_copy":83,"restored_provider_compiler_invocations":0,
        "prior_passed_type_audit_reexecutions":0,"historical_registry_or_ledger_writes":0,
        "quarantined_original_objects_to_copy":0,"quarantined_proof_recompilations":0,
        "quarantined_imported_type_audit_invocations_max":0,
        "historical_guard10_computational_probe":m["historical_guard10_computational_probe"],"private_library_transfer_used":False})
    return m

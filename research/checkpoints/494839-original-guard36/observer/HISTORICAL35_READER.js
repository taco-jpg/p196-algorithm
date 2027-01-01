 const historyBefore=findings.length,h35=P.historical_guard35_pre_entry_failure;
 eq("Current manifest exact historical35 pre-entry snapshot",m.guard35_pre_entry_snapshot,P.guard35_pre_entry_snapshot);
 eq("Current authority exact historical35 pre-entry snapshot",authority.guard35_pre_entry_snapshot,P.guard35_pre_entry_snapshot);
 const closed35=await json(h35.paths.closure,P.guard35_pre_entry_snapshot.closure);
 const failed35=await json(h35.paths.controller_failure,P.guard35_pre_entry_snapshot.controller_failure);
 if(!closed35||!failed35)return done("MISSING_HISTORICAL35_PRE_ENTRY_RECORD_NO_ADOPTION",false);
 ok("Historical35 exact Root pre-entry authority",
   closed35.schema==="P196_ROOT_ORIGINAL35_PRE_ENTRY_CLOSURE_V1"&&
   closed35.status==="CLOSED_ORIGINAL35_PRE_ENTRY_FAILURE_ZERO_SOURCE_OR_TYPE_ENTRY"&&
   closed35.repository===P.repository&&closed35.task==="root494839-original-guard35"&&
   closed35.run_id===53101158695&&closed35.job_id===164434244347&&
   closed35.attempt===1&&closed35.workflow_run_number===1&&
   closed35.source_result_partition_complete===false&&
   closed35.comparisons===27&&Array.isArray(closed35.checks)&&closed35.checks.length===27&&
   closed35.checks.every(r=>r.ok===true)&&equal(closed35.findings,[]));
 eq("Historical35 exact zero-entry and zero-credit facts",closed35.execution_facts,{
   failed_in_validate_inputs_before_restoration:true,official_sdk_install_started:false,
   source_processes:0,provider_processes:0,imported_type_processes:0,consumed_source_ids:[],
   new_object_admissions:0,new_full_type_admissions:0,actual_result_observer_invocations:0});
 eq("Historical35 unchanged current960 context",closed35.unchanged_consumption_context,P.current_consumption_context);
 eq("Historical35 unchanged qualified pool",closed35.unchanged_qualified_pool,h35.qualified_pool);
 eq("Historical35 exact failure linkage",closed35.controller_failure,P.guard35_pre_entry_snapshot.controller_failure);
 ok("Historical35 no retry and no process entry",
   failed35.schema==="P196_ORIGINAL_GUARD_CONTROLLER_FAILURE_V1"&&
   failed35.error_type==="RuntimeError"&&equal(failed35.confirmed_process_starts,[])&&
   equal(failed35.consumed_markers,[])&&failed35.automatic_retry_allowed===false&&
   failed35.historical_registry_or_ledger_writes===0&&
   failed35.message==="Fourteen original blocked identities stay unentered; only the four exact reviewed proof-only successors replace their current owners");
 eq("Historical35 exact19 unentered source and driver identities",closed35.unentered_selected_sources,
   P.targets.map(t=>({index:t.index,module:t.module,source:t.source,driver:t.driver.source,
     status:"NOT_STARTED_DUE_TO_PRE_ENTRY_CONTROLLER_FAILURE"})));
 if(findings.length!==historyBefore)return done("HISTORICAL35_PRE_ENTRY_RECORD_MISMATCH_NO_ADOPTION",false);
 notes.push("Historical original35 is an exact Root-closed pre-entry failure with zero source, provider or type processes, zero consumed identities, and no admissions. It is not a complete source partition or a restoration result. Current36 still requires its own full original source/type/object and BATCH/cache evidence.");


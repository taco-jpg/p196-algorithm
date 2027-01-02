function buildFinite196Native45Adoption(input){
  const v=validateFinite196Native45Adoption(input),B=NATIVE45_ADOPTION_BINDINGS;
  const {D,plan,prior,ledger,priorAdoption,ratification43,obs,native,refs,admissions,consumed,uninvoked,rejected,unresolved,notEntered,states,selectedEvidence,heldSourceObjects,sourceRejectedOnly,newBytes,totalProviders,ids,retainedHistories}=v;
  const copy=x=>JSON.parse(JSON.stringify(x));
  const require=(ok,label)=>{if(!ok)throw Error("Native45 adoption output: "+label);};
  const exact=(a,b,label)=>require(equal(a,b),label);
  const wrap=data=>{const raw=JSON.stringify(data,null,2)+"\n";return{pin:textPin(raw),raw,data};};
  const providers=[...prior.providers,...admissions];
  exact(providers.slice(0,221),prior.providers,"complete first221 provider rows remain literal");
  require(new Set(providers.map(r=>r.module)).size===providers.length,"no qualified module replacement");
  exact(providers.reduce((n,r)=>n+r.object.bytes,0),B.prior_object_bytes+newBytes,"complete prospective object-byte sum");
  exact({providers:providers.length,exclusions:ids.length,new_admissions:admissions.length,new_bytes:newBytes},B.derived_dimensions,"actual candidate union dimensions");
  const adoption={
    schema:"P196_FINITE196_NATIVE45_ROOT_ADOPTION_V1",
    status:obs.complete_batch?"VERIFIED_COMPLETE_NATIVE45_PARTITION":obs.status==="VERIFIED_PRE_ENTRY_FAILURE_ZERO_SOURCE_ENTRY"?"VERIFIED_NATIVE45_PRE_ENTRY_FAILURE_ZERO_SOURCE_ENTRY":"VERIFIED_INCOMPLETE_NATIVE45_OUTPUT_WITH_EXACT_CONSUMPTION",
    ...copy(retainedHistories),
    origin:copy(B.origin),inventory:refs.inventory,custody:refs.custody,
    observer:B.observer,observer_plan:B.plan,observer_input:D.observer_input.pin,
    observer_result:D.observation.pin,observer_peer:D.observer_peer.pin,
    actual_observer_entry:D.observer_entry.pin,actual_observer_receipt:D.observer_receipt.pin,
    actual_observer_invocations:B.observer_execution.actual_observer_invocations,
    complete_results:B.observer_execution.complete_results,valid_results:B.observer_execution.valid_results,
    original_job_log_requests:B.observer_execution.original_job_log_requests,
    observer_execution:copy(B.observer_execution),
    prior_actual221:D.prior_providers.pin,prior_current1171:D.prior_consumption.pin,
    prior_native43_adoption:D.prior_adoption.pin,prior_native43_ratification:D.prior_ratification.pin,
    prior_native43_ratification_record:copy(ratification43),
    prior_native43_observer_execution:copy(priorAdoption.observer_execution),
    prior_native43_observer_result:priorAdoption.observer_result,
    prior_native43_actual_observer_entry:priorAdoption.actual_observer_entry,
    prior_native43_actual_observer_receipt:priorAdoption.actual_observer_receipt,
    prior_native43_data_adopter_history:{source:B.historical_native43_source,bindings:B.historical_native43_bindings,input_map:D.historical_native43_input_map.pin,entry:D.prior_adopter_entry.pin,result:D.prior_adopter_result.pin,receipt:D.prior_adopter_receipt.pin,peer:D.prior_adopter_peer.pin,postcheck:D.prior_adopter_postcheck.pin,actual_invocations:1,complete_results:1},
    prior_native43_publication_history:copy(priorAdoption.current_native43_publication_history),
    prior_native43_complete_validation_preflight:copy(priorAdoption.complete_validation_preflight),
    prior_native43_syntax_only_preflight:copy(priorAdoption.syntax_only_preflight),
    prior_native43_original_execution_authority:copy(priorAdoption.original_execution_authority),
    prior_native43_plan_closed_route_snapshot:copy(plan.prior_actual_authority.native43_closed_routes),
    historical_native43_source:B.historical_native43_source,historical_native43_bindings:B.historical_native43_bindings,
    historical_native43_input_map:B.historical_native43_input_map,
    original_execution_authority:{providers:D.prior_providers.pin,current:D.prior_consumption.pin,adoption:D.prior_adoption.pin,ratification:D.prior_ratification.pin,provider_count:221,total_object_bytes:B.prior_object_bytes,manifest:D.current_manifest.pin},
    complete_validation_preflight:copy(B.actual_complete_validation_preflight),syntax_only_preflight:copy(B.actual_syntax_preflight),
    current_native45_publication_history:copy(B.current_native45_publication_history),
    prior_native41_zero_entry_history:copy(B.native41_zero_entry_history),
    __RETAIN_NATIVE43_TRANSPORT__:copy(priorAdoption.__RETAIN_NATIVE43_TRANSPORT__),
    current_native45_transport_history:copy(B.current_transport_history),
    frozen_manifest_identity:copy(B.frozen_manifest_identity),current_native45_manifest_identity:D.current_manifest.pin,no_native41_adoption_invented:true,
    prior_native44_zero_entry_history:copy(B.native44_zero_entry_history),no_native44_adoption_invented:true,
    current_native45_activation_consumer:copy(B.actual_activation_consumer),
    current_native45_retained_native44_validation_identity:D.validation_identity.pin,
    current_native45_retained_native44_validation_record:copy(v.values.validation_identity),
    companion_physical_checkpoint:copy(B.actual_companion_checkpoint),companion_physical_readback:D.companion_stage_readback.pin,
    physical_checkpoint:copy(B.actual_physical_checkpoint),physical_readback:D.physical_stage_readback.pin,
    whole_member_readback:D.member_readback.pin,binary_full_readback:D.member_readback.pin,
    original_raw_tree:native.inventory.raw_tree,original_raw_tree_record:D.raw_tree_metadata.pin,
    comparisons:obs.comparisons,findings:[],complete_batch:obs.complete_batch,complete_partition:copy(v.complete_partition),
    source_and_type_admissions:admissions,rejected_sources:rejected,consumed,uninvoked,
    unresolved_sources:unresolved,no_source_entry:notEntered,source_dispositions:copy(states),
    selected_source_evidence:selectedEvidence,held_source_objects:heldSourceObjects,source_rejected_only:sourceRejectedOnly,
    held_source_recompilation_authorized:false,original_provider_count:221,admission_base_provider_count:221,
    provider_count_after_admission:totalProviders,prior_provider_scopes_unchanged:true,first221_complete_rows_literal:true,
    new_original_object_bytes:newBytes,provider_recompilations:0,original_failed_held_driver_credit:0,held_source_consumption_delta:0,
    global_status:copy(priorAdoption.global_status),closed_original_routes:copy(priorAdoption.closed_original_routes),
    additional_prior_closed_routes:copy(priorAdoption.additional_prior_closed_routes),
    qualification:"All221 complete previously qualified provider rows and every historical source/type scope remain literal. Only actual Native45 source plus imported complete-type PASS candidates are appended. Source rejection, held source objects, explicit uninvoked, unresolved and zero-entry states remain distinct; no prior source or type is recompiled.",
    native45_route_owner:"Root alone owns current route closure. This data-only helper performs no original endpoint, observer, native, compiler, provider restore, publication or ref action."
  };
  for(const key of B.preserved_history_keys)exact(adoption[key],priorAdoption[key],"complete historical field retained "+key);
  exact(adoption.prior_native43_original_execution_authority,priorAdoption.original_execution_authority,"original214 Native43 runtime provenance retained separately");
  exact(adoption.prior_native39_concurrent_held_qualification_union,priorAdoption.prior_native39_concurrent_held_qualification_union,"historical205 held union provenance retained separately");
  const adoptionDoc=wrap(adoption);
  const current={
    schema:"P196_CURRENT_ORIGINAL"+ids.length+"_CONSUMPTION_V1",status:"ROOT_ADOPTED_CURRENT_EXACT"+ids.length,
    prior_context:D.prior_consumption.pin,prior_count:1171,retained_held_type_qualification:priorAdoption.prior_held_type_adoption,held_source_consumption_delta:0,
    native45_adoption:adoptionDoc.pin,native45_observation:D.observation.pin,native45_inventory:refs.inventory,
    entered_native45:consumed,entered_native45_count:consumed.length,native45_uninvoked:uninvoked,
    native45_unresolved:unresolved,native45_no_source_entry:notEntered,excluded_source_ids:ids,count:ids.length,
    ordering:"SORTED_UNION_PRIOR1171_AND_EXACT_NATIVE45_SOURCE_CONSUMED_MARKERS",
    source_or_provider_or_audit_execution_by_author:0,historical_registry_or_ledger_writes:0,original_endpoint_requests:0
  };
  exact(current.excluded_source_ids,[...new Set([...ledger.excluded_source_ids,...consumed.map(r=>r.source.git_blob)])].sort(),"only exact original source consumptions added");
  const currentDoc=wrap(current);
  const pool={
    schema:"P196_ACTUAL"+totalProviders+"_QUALIFIED_PROVIDER_TABLE_V1",
    status:obs.complete_batch?"ACTUAL_COMPLETE_FINITE196_NATIVE45_PARTITION_ADOPTED":"ACTUAL_VERIFIED_PARTIAL_FINITE196_NATIVE45_EVIDENCE_ADOPTED",
    retained_actual221:D.prior_providers.pin,retained_native43_adoption:D.prior_adoption.pin,
    retained_held_type_adoption:priorAdoption.prior_held_type_adoption,adoption:adoptionDoc.pin,["current"+ids.length]:currentDoc.pin,providers,
    counts:{prior_qualified:221,original_runtime_qualified:221,new_source_and_type_admissions:admissions.length,providers:totalProviders,total_object_bytes:B.prior_object_bytes+newBytes,new_object_bytes:newBytes,new_public_types:admissions.reduce((n,r)=>n+r.public_types,0),new_ordered_audits:admissions.reduce((n,r)=>n+r.ordered_source_audits.length,0),held_source_consumption_delta:0,held_source_recompilations:0},
    binary_full_readback:{prior221:copy(prior.binary_full_readback),native45:D.member_readback.pin},
    qualification:"First221 complete provider rows are literal. Only exact current Native45 source plus imported complete-type candidates are appended. Rejected, unresolved and uninvoked sources are not providers; no historical proof/type credit is enlarged."
  };
  exact(pool.providers.reduce((n,r)=>n+r.object.bytes,0),pool.counts.total_object_bytes,"derived complete provider object bytes");
  const poolDoc=wrap(pool);
  return{
    schema:"P196_FINITE196_NATIVE45_ADOPTION_BUILDER_RESULT_V1",status:"DATA_ONLY_RECORDS_FOR_ROOT_ADOPTION",
    documents:{adoption:adoptionDoc,current:currentDoc,providers:poolDoc},
    counts:{original_runtime_providers:221,prior_providers:221,admitted:admissions.length,providers:totalProviders,entered:consumed.length,rejected:rejected.length,source_rejected:sourceRejectedOnly.length,held_source_objects:heldSourceObjects.length,held_source_object_bytes:heldSourceObjects.reduce((n,r)=>n+r.object.bytes,0),uninvoked:uninvoked.length,unresolved:unresolved.length,no_source_entry:notEntered.length,exclusions:ids.length,new_public_types:pool.counts.new_public_types,new_ordered_audits:pool.counts.new_ordered_audits,total_object_bytes:pool.counts.total_object_bytes,held_source_consumption_delta:0},
    complete_batch:obs.complete_batch,validation:{current_comparisons:v.audit.length,current_findings:[],retained_native43_complete_validation:true},
    execution:{observer:0,native:0,provider:0,source:0,driver:0,original_endpoints:0,refs:0,writes:0},
    root_action_required:"Root alone reviews, invokes once, publishes and adopts these derived immutable documents."
  };
}

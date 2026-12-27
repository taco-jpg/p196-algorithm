function correctFiniteTraceDispatchConsumerBoundary(S,H,T){
 const {need,putj,put}=T;S.stage="B_EXACT_DISPATCH_CONSUMER_BOUNDARY_CORRECTION";
 const before=T.clone(S.dispatch),beforePin=H.pin(T.encode(before));
 const marker="    bindings = {",endMarker="    for key, value in bindings.items():";
 const a=S.coordinator.indexOf(marker),b=S.coordinator.indexOf(endMarker,a);
 need(a>=0&&b>a&&S.coordinator.indexOf(marker,a+1)===-1,"new_dispatch_binding_block_is_unique_and_bounded");
 const body=S.coordinator.slice(a,b),digests={plan_sha256:S.plan_pin.sha256,coordinator_sha256:S.coordinator_pin.sha256,source_manifest_sha256:null};
 for(const m of body.matchAll(/'([^']+_sha256)': plan\['([^']+)'\]/g)){need(m[1]===m[2],"dispatch_plan_key_agreement/"+m[1]);digests[m[1]]=S.plan[m[2]];}
 const keys=[...body.matchAll(/'([^']+_sha256)': /g)].map(m=>m[1]);
 need(keys.length===25&&new Set(keys).size===25&&JSON.stringify(keys)===JSON.stringify(Object.keys(digests)),"new_current_dispatch_has_exactly_25_actual_consumers");
 need(Object.keys(before.digest_bindings).filter(k=>!(k in digests)).join(",")==="source_sha256"&&S.coordinator.includes("review['source_sha256'] == plan['source_sha256']"),"source_sha256_remains_direct_review_field_not_dispatch_digest");
 put("history/new_v8_construction/activation_dispatch_contract_before_consumer_boundary_fix.json",T.encode(before));
 S.current_digest_bindings=digests;S.dispatch.digest_bindings=digests;S.dispatch.digest_key_count=25;
 S.dispatch.independent_review_consumers=[...new Set([...S.coordinator.matchAll(/review\['([^']+)'\]/g)].map(m=>m[1]).concat(Object.keys(digests)))];
 const afterPin=putj("activation_dispatch_contract.json",S.dispatch);
 need(S.mapping["plan.json"].sha256===S.plan_pin.sha256&&S.mapping["run_first_compile.py"].sha256===S.coordinator_pin.sha256,"only_current_dispatch_metadata_changed_program_and_plan_pins_retained");
 const receipt={schema:"p196-finite-trace-current-dispatch-consumer-boundary-correction-v1",status:"RESOLVED_NEW_CONSTRUCTION_SELECTOR_ERROR",cause:"A whole-program regular expression included three source_sha256 report fields outside the dispatch bindings dictionary. The dictionary itself has 25 current digests; the historical donor dictionary has 24.",scope:"New constructor metadata only; no accepted program, source mathematics, plan or coordinator change.",before:beforePin,current:T.descriptorFields(afterPin),actual_binding_block:body,current_keys:Object.keys(digests),incorrect_count_26_draft_retained:true,corrected_stage_c_uses_actual_25:true,old_reviews_replayed:0,source_program_evaluations:0,decoder_invocations:0,compiler_calls:0,original_requests:0};
 putj("history/new_v8_construction/dispatch_consumer_boundary_resolution.json",receipt);S.dispatch_boundary_resolution=receipt;
 return {current_dispatch_fields:25,metadata:afterPin,new_check_total:S.checks.length,programs_changed:0,plan_changed:false};
}
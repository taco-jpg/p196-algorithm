function makeNative47AdoptionBindings(I,H){
 const D=I.current,S=I.retained,read=(w)=>{if(!H.equal(H.textPin(w.raw),w.pin))throw Error("Complete preparation wrapper");return JSON.parse(w.raw);},V=Object.fromEntries(Object.entries(D).filter(([k])=>k!=="current_publisher_source").map(([k,w])=>[k,read(w)])),old=read(S.prior_bindings),plan=V.plan,obs=V.observation,oi=V.observer_interface,original=read(V.observer_input.documents.custody),inv=read(V.observer_input.documents.inventory),handoff=V.current_handoff;
 const authority={providers:D.prior_providers.pin,current:D.prior_consumption.pin,adoption:D.prior_adoption.pin,ratification:D.prior_ratification.pin};
 const shape=x=>({commit:x.commit,tree:x.tree,parent:x.parent,paths:x.paths});
 const cp=shape(V.physical_stage_readback),companion=shape(V.observer_companion_readback),base=plan.checkpoint_root+"/",bound=base+"observer-bound/";
 const refs=Object.fromEntries(Object.entries(V.observer_input.documents).map(([k,w])=>[k,w.pin]));
 const states=obs.source_dispositions,candidates=obs.admitted_candidates;
 const admitted=candidates.length,consumed=states.filter(s=>s.consumed).length,newBytes=candidates.reduce((n,c)=>n+c.object.bytes,0);
 if(!H.equal([admitted,consumed,candidates.reduce((n,c)=>n+c.public_type_count,0),newBytes],[4,6,13,1988896]))throw Error("Actual47 partition dimensions");
 const roles={custody:{pin:refs.custody,path:bound+"ROOT_CUSTODY.json"},member_readback:{pin:D.member_readback.pin,path:bound+"WHOLE_MEMBER_READBACK.json"},observer_peer:{pin:D.observer_peer.pin,path:bound+"frontier-review/PEER.json"},observer_entry:{pin:D.observer_entry.pin,path:bound+"ACTUAL_ENTRY.json"},observation:{pin:D.observation.pin,path:bound+"ACTUAL_RESULT.json"},observer_receipt:{pin:D.observer_receipt.pin,path:bound+"ACTUAL_RECEIPT.json"},observer_source:{pin:oi.source,path:bound+"OBSERVER.js"},plan:{pin:D.plan.pin,path:bound+"PLAN.json"},observer_interface:{pin:D.observer_interface.pin,path:bound+"INTERFACE.json"},observer_input:{pin:D.observer_input.pin,path:bound+"INPUT.json"},observer_root_review:{pin:D.observer_root_review.pin,path:bound+"ROOT_PREENTRY_REVIEW.json"}};
 const recordRoles=["current_control_peer","current_publication_entry","current_publication_result","current_release","current_validation_receipt","current_validation_log_entry","observer_entry","observer_peer","observer_receipt","observer_root_review","original_log_entry","prior_adopter_entry","prior_adopter_peer","prior_adopter_postcheck","prior_adopter_receipt","prior_ratification","current_handoff"];
 const history=Object.keys(V.prior_adoption).filter(k=>k.startsWith("prior_")||k.startsWith("historical_")||/^native\d+_route_owner$/.test(k)||/^current_native\d+_/.test(k)||k==="native42_transport_history"||k==="no_native41_adoption_invented"||k==="no_native44_adoption_invented");
 for(const k of old.preserved_history_keys)if(!history.includes(k))throw Error("Lost retained historical field "+k);
 const metadataPlacements={
 result:{pin:refs.result,path:base+"original/RESULT.json"},
 inventory:{pin:refs.inventory,path:base+"original/INVENTORY.json"},
 run:{pin:refs.run,path:base+"ORIGINAL_RUN.json"},
 jobs:{pin:refs.jobs,path:base+"ORIGINAL_JOBS.json"},
 raw_tree:{pin:D.raw_tree_metadata.pin,path:base+"RAW_TREE.json"},
 log_entry:{pin:D.original_log_entry.pin,path:base+"LOG_ENTRY.json"},
 original_log:{pin:original.original_log,path:V.physical_stage_readback.checks.find(r=>r.sha===original.original_log.git_blob)?.path}
 };
 if(Object.values(metadataPlacements).some(r=>typeof r.path!=="string"))throw Error("Missing original physical metadata path");
 return{
 schema:"P196_NATIVE47_ADOPTION_BINDINGS_V1",status:"EXACT_ACTUAL_OBSERVATION_BOUND_DATA_ONLY_ROOT_ENTRY_PENDING",
 plan:D.plan.pin,observer:oi.source,observer_interface:D.observer_interface.pin,observer_peer:D.observer_peer.pin,
 original_authority:authority,historical_native46_source:S.prior_source.pin,historical_native46_bindings:S.prior_bindings.pin,historical_native46_input_map:D.historical_native46_input_map.pin,retained_verifier:"validateFinite196Native46Adoption",
 original_provider_count:229,admission_base_provider_count:229,prior_exclusion_count:1183,prior_object_bytes:132088400,expected_counts:plan.counts,
 origin:original.origin,actual_evidence:{...refs,original_log:original.original_log,member_readback:D.member_readback.pin,physical_readback:D.physical_stage_readback.pin,raw_tree:inv.raw_tree},
 actual_physical_checkpoint:cp,actual_companion_checkpoint:companion,observer_preentry_checkpoint:null,observer_preentry_readback:null,
 observer_preentry_qualification:"Exact remote peer/source/plan/input identities and Root13-check review preceded the single observer entry. CP835 joins the completed observation afterward; no separate pre-entry physical checkpoint is asserted.",
 prepared_publication_checkpoint:shape(V.current_stage_readback),actual_member_prefix:base+"original/",actual_metadata_prefix:base,
 observer_execution:{actual_observer_invocations:1,complete_results:1,valid_results:1,original_job_log_requests:1},
 current_native47_publication_history:plan.current_publication_history,actual_complete_validation_preflight:plan.complete_validation_preflight,actual_syntax_preflight:plan.syntax_only_preflight,current_transport_history:plan.transport_preflight,native41_zero_entry_history:plan.native41_zero_entry_history,native44_zero_entry_history:plan.historical_native44_zero_entry_history,current_activation_consumer_reuse:plan.activation_consumer_preflight,frozen_manifest_identity:plan.frozen_manifest_identity,
 observer_static_review:{peer:D.observer_peer.pin,comparisons:1200,findings:[],source:oi.source,plan:D.plan.pin,input:D.observer_input.pin,root_review:D.observer_root_review.pin,root_comparisons:13,preentry_checkpoint:null,preentry_readback:null,physical_companion:companion,physical_companion_readback:D.observer_companion_readback.pin},
 control_publisher:D.current_publisher_source.pin,
 actual_summary:{admitted:4,consumed:6,rejected:2,source_rejected:2,held_source_objects:0,uninvoked:4,unresolved:0,no_source_entry:0,public_types:13,ordered_audits:13,new_object_bytes:1988896},
 derived_dimensions:{providers:233,exclusions:1189,new_admissions:4,new_bytes:1988896},
 document_pins:Object.fromEntries(Object.entries(D).map(([k,w])=>[k,w.pin])),
 current_custody_record:original,
 current_original_metadata_representation:{whole_six_documents_in_physical_observer_input:D.observer_input.pin,physical_original_members:82,separate_physical_raw_tree:D.raw_tree_metadata.pin,original_log_entry:D.original_log_entry.pin,original_log:original.original_log},
 original_metadata_placements:metadataPlacements,
 execution_by_author:{observer:0,adopter:0,native:0,source:0,type:0,provider:0,original_endpoints:0,refs:0},
 preserved_history_keys:history,
 records:Object.fromEntries(recordRoles.map(k=>[k,V[k]])),
 companion_role_paths:Object.fromEntries(Object.entries(roles).map(([k,r])=>[k,r.path])),
 companion_role_placements:Object.fromEntries(Object.entries(roles).map(([k,r])=>[k,{readback:D.observer_companion_readback.pin,commit:companion.commit,path:r.path}]))
 };
}

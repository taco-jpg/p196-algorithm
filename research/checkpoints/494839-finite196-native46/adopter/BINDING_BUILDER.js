function bindFinite196Native46Adopter(I,H){
 const D=I.documents,eq=H.equal,copy=x=>JSON.parse(JSON.stringify(x)),need=(v,n)=>{if(!v)throw Error("Native46 adopter binding: "+n);};
 for(const k of Object.keys(D).sort()){need(D[k]&&typeof D[k].raw==="string"&&eq(H.textPin(D[k].raw),D[k].pin),"whole current "+k);}
 const get=k=>JSON.parse(D[k].raw),p=get("plan"),obs=get("observation"),prior=get("prior_providers"),ledger=get("prior_consumption"),old=get("prior_adoption"),original=get("observer_input"),custody=JSON.parse(original.documents.custody.raw),physical=get("physical_stage_readback"),companion=get("companion_stage_readback"),preentry=get("observer_preentry_stage_readback"),oi=get("observer_interface"),pe=get("current_publication_entry");
 need(obs.status==="VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES"&&obs.complete_batch===true&&eq(obs.findings,[])&&obs.all_current_members_read===true,"actual complete observed partition");
 need(eq(obs.plan,D.plan.pin)&&eq(oi.plan,D.plan.pin)&&eq(oi.input,D.observer_input.pin),"same exact bound observer");
 need(prior.providers.length===225&&ledger.count===1177,"actual225 base");
 const candidates=obs.admitted_candidates,states=obs.source_dispositions;
 need(Array.isArray(candidates)&&Array.isArray(states)&&states.length===9,"all actual source states");
 const consumed=states.filter(s=>s.consumed),rejected=states.filter(s=>["SOURCE_REJECTED","SOURCE_TIMEOUT","SOURCE_PASS_TYPE_REJECTED","SOURCE_PASS_TYPE_TIMEOUT"].includes(s.status)),held=rejected.filter(s=>s.status==="SOURCE_PASS_TYPE_REJECTED"||s.status==="SOURCE_PASS_TYPE_TIMEOUT"),uninvoked=states.filter(s=>s.status==="EXPLICIT_UNINVOKED"),notEntered=states.filter(s=>s.status==="NO_SOURCE_ENTRY_PRE_ENTRY_FAILURE"),unresolved=states.filter(s=>s.consumed&&!["SOURCE_REJECTED","SOURCE_TIMEOUT","SOURCE_PASS_TYPE_REJECTED","SOURCE_PASS_TYPE_TIMEOUT","SOURCE_AND_TYPE_PASS_CANDIDATE"].includes(s.status));
 const newBytes=candidates.reduce((n,c)=>n+c.object.bytes,0),ids=[...new Set([...ledger.excluded_source_ids,...consumed.map(s=>s.source.git_blob)])].sort();
 const summary={admitted:candidates.length,consumed:consumed.length,rejected:rejected.length,source_rejected:rejected.length-held.length,held_source_objects:held.length,uninvoked:uninvoked.length,unresolved:unresolved.length,no_source_entry:notEntered.length,public_types:candidates.reduce((n,c)=>n+c.public_type_count,0),ordered_audits:candidates.reduce((n,c)=>n+c.ordered_audits.length,0),new_object_bytes:newBytes};
 need(eq([summary.admitted,summary.public_types,summary.ordered_audits],[obs.admitted_source_count,obs.admitted_full_types,obs.admitted_ordered_audits]),"actual observed aggregate identity");
 const pick=r=>({commit:r.commit,tree:r.tree,parent:r.parent,paths:r.paths}),prefix=p.checkpoint_root+"/observer-bound/";
 const peer=get("observer_peer"),entry=get("observer_entry"),receipt=get("observer_receipt"),rootReview=get("observer_root_review");
 need(eq(peer.findings,[])&&peer.status==="CLOSED_BOUND_CURRENT_ORIGINAL_EVIDENCE","actual distinct observer peer");
 const companionRoles={custody:original.documents.custody.pin,member_readback:D.member_readback.pin,observer_peer:D.observer_peer.pin,observer_entry:D.observer_entry.pin,observation:D.observation.pin,observer_receipt:D.observer_receipt.pin,observer_source:oi.source,plan:D.plan.pin,observer_interface:D.observer_interface.pin,observer_input:D.observer_input.pin,observer_root_review:D.observer_root_review.pin},rolePaths={},rolePlacements={};
 for(const[role,pin]of Object.entries(companionRoles)){const stageRole=["custody","member_readback"].includes(role)?"observer_preentry_stage_readback":"companion_stage_readback",record=stageRole==="observer_preentry_stage_readback"?preentry:companion,rows=record.checks.filter(r=>r.path.startsWith(prefix)&&r.sha===pin.git_blob&&r.matched===true).sort((a,b)=>a.path.localeCompare(b.path));need(rows.length>0,"physical observer companion "+role);rolePaths[role]=rows[0].path;rolePlacements[role]={readback:D[stageRole].pin,commit:record.commit,path:rows[0].path};}
 const records={};for(const k of ["prior_ratification","prior_adopter_entry","prior_adopter_receipt","prior_adopter_peer","prior_adopter_postcheck","observer_peer","observer_entry","observer_receipt","observer_root_review","current_publication_entry","current_publication_result","current_release","current_control_peer","current_validation_receipt","current_activation_consumer_reuse","original_log_entry"].sort())records[k]=get(k);
 const originalAuthority={providers:D.prior_providers.pin,current:D.prior_consumption.pin,adoption:D.prior_adoption.pin,ratification:D.prior_ratification.pin};
 return{
 schema:"P196_NATIVE46_ADOPTION_BINDINGS_V1",status:"EXACT_ACTUAL_OBSERVATION_BOUND_DATA_ONLY_ROOT_ENTRY_PENDING",
 plan:D.plan.pin,observer:oi.source,observer_interface:D.observer_interface.pin,observer_peer:D.observer_peer.pin,
 original_authority:originalAuthority,
 historical_native45_source:I.retained_source,historical_native45_bindings:I.retained_bindings,historical_native45_input_map:D.historical_native45_input_map.pin,retained_verifier:"validateFinite196Native45Adoption",
 original_provider_count:225,admission_base_provider_count:225,prior_exclusion_count:1177,prior_object_bytes:128749088,expected_counts:copy(p.counts),origin:copy(custody.origin),
 actual_evidence:{...copy(p.current_origin_binding.documents),original_log:custody.original_log,member_readback:D.member_readback.pin,physical_readback:D.physical_stage_readback.pin,raw_tree:JSON.parse(original.documents.inventory.raw).raw_tree},
 actual_physical_checkpoint:pick(physical),actual_companion_checkpoint:pick(companion),observer_preentry_checkpoint:copy(rootReview.physical_checkpoint),observer_preentry_readback:D.observer_preentry_stage_readback.pin,prepared_publication_checkpoint:copy(pe.stage),actual_member_prefix:p.checkpoint_root+"/original/",actual_metadata_prefix:p.checkpoint_root+"/",
 observer_execution:{actual_observer_invocations:1,complete_results:1,valid_results:1,original_job_log_requests:1},
 current_native46_publication_history:copy(p.current_publication_history),actual_complete_validation_preflight:copy(p.complete_validation_preflight),actual_syntax_preflight:copy(p.syntax_only_preflight),current_transport_history:copy(p.transport_preflight),native41_zero_entry_history:copy(p.native41_zero_entry_history),native44_zero_entry_history:copy(p.historical_native44_zero_entry_history),
 current_activation_consumer_reuse:copy(p.activation_consumer_preflight),frozen_manifest_identity:copy(p.frozen_manifest_identity),
 observer_static_review:{peer:D.observer_peer.pin,comparisons:peer.comparisons,findings:[],source:oi.source,plan:D.plan.pin,input:D.observer_input.pin,root_review:D.observer_root_review.pin,preentry_checkpoint:copy(rootReview.physical_checkpoint),preentry_readback:D.observer_preentry_stage_readback.pin},
 control_publisher:D.current_publisher_source.pin,actual_summary:summary,
 derived_dimensions:{providers:225+candidates.length,exclusions:ids.length,new_admissions:candidates.length,new_bytes:newBytes},
 document_pins:Object.fromEntries(Object.keys(D).sort().map(k=>[k,D[k].pin])),current_custody_record:copy(custody),
 current_original_metadata_representation:{whole_six_documents_in_physical_observer_input:D.observer_input.pin,physical_original_members:81,separate_physical_raw_tree:D.raw_tree_metadata.pin,original_log_entry:D.original_log_entry.pin,original_log:custody.original_log},
 execution_by_author:{observer:0,adopter:0,native:0,source:0,type:0,provider:0,original_endpoints:0,refs:0},
 preserved_history_keys:Object.keys(old).filter(k=>/^(prior_|historical_)/.test(k)||/^native[0-9]+_(route_owner|transport_history)$/.test(k)||/^no_native[0-9]+_adoption_invented$/.test(k)||/^current_native[0-9]+_/.test(k)),
 records,companion_role_paths:rolePaths,companion_role_placements:rolePlacements
 };
}

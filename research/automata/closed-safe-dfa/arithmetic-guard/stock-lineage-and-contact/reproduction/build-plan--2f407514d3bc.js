function buildGuard36ExpectedPlan(parent,parentPins,current,closed35,hash){
 const clone=x=>JSON.parse(JSON.stringify(x)),eq=hash.equal,must=(b,s)=>{if(!b)throw Error("Guard36 expected-plan binding: "+s);};
 const m=current.manifest,p=clone(parent);
 must(m.task==="root494839-original-guard36","task");
 must(eq(m.counts,parent.counts),"same58/19/75/61/232310/99038 counts");
 must(eq(m.build_order,current.parentManifest.build_order)&&eq(m.public_type_audits_by_module,current.parentManifest.public_type_audits_by_module),"literal19 source and driver rows");
 must(eq(m.selection,current.selectionPin),"selection pin");
 for(const field of ["limits","runtime","prior_descriptor","saved_carrier_catalog","restoration_helper","guard23_snapshot","guard24_consumption_snapshot","guard25_consumption_snapshot","guard26_consumption_snapshot","guard27_consumption_snapshot","guard28_consumption_snapshot","guard29_consumption_snapshot","guard30_consumption_snapshot","guard31_consumption_snapshot","guard32_consumption_snapshot","guard33_consumption_snapshot","guard34_consumption_snapshot","saved_affine_snapshot","current_consumption_context"]){
  const oldKey=field==="saved_carrier_catalog"?"prior_carrier_catalog":field;
  must(eq(m[field],parent[oldKey]),"literal inherited "+field);
 }
 for(const n of [25,26,27,28,30,31,32,34]){
  const old=parent["adopted_guard"+n];
  must(eq(m["adopted_guard"+n+"_descriptor"],old.descriptor)&&eq(m["adopted_guard"+n+"_helper"],old.helper),"literal adopted"+n);
 }
 must(eq(m.saved_affine_descriptor,parent.saved_affine.descriptor)&&eq(m.saved_affine_helper,parent.saved_affine.helper),"literal affine5");
 must(eq(m.guard35_pre_entry_snapshot,{closure:closed35.pin,controller_failure:closed35.data.controller_failure}),"exact historical35 snapshot");
 must(closed35.data.source_result_partition_complete===false&&closed35.data.execution_facts.source_processes===0&&closed35.data.execution_facts.imported_type_processes===0&&closed35.data.execution_facts.consumed_source_ids.length===0,"zero-entry history only");
 must(eq(closed35.data.unchanged_consumption_context,parent.current_consumption_context),"unchanged960 context");
 must(current.frozen&&["controller","authority","workflow"].every(k=>current.frozen[k]?.git_blob?.length===40),"Root frozen triple");
 must(eq(current.authority.guard35_pre_entry_snapshot,m.guard35_pre_entry_snapshot)&&current.authority.execution_authorized===true,"frozen authority");
 p.schema="P196_GUARD36_IMMUTABLE_EXPECTED_PLAN_V1";
 p.status="EXACT_FROZEN_CONTROL_EXPECTATIONS_NOT_LIVE_EVIDENCE";
 p.task=m.task;p.checkpoint_root=m.checkpoint_root;p.workflow_path=m.workflow_path;p.activation_path=m.activation_path;
 p.frozen=clone(current.frozen);p.manifest=current.manifestPin;p.selection=current.selectionPin;p.interface=current.interfacePin;
 p.parent_observer=parentPins.source;p.parent_plan=parentPins.plan;
 p.omission_inventory_schema="P196_GUARD36_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1";
 p.guard35_pre_entry_snapshot=clone(m.guard35_pre_entry_snapshot);
 p.historical_guard35_pre_entry_failure={
  classification:"PRE_ENTRY_FAILURE",closure:closed35.pin,controller_failure:closed35.data.controller_failure,
  paths:clone(current.interface.historical35_pre_entry_binding.retained_paths),
  qualified_pool:closed35.data.unchanged_qualified_pool,source_result_partition_complete:false,
  source_processes:0,provider_processes:0,imported_type_processes:0,consumed_source_ids:[],
  new_object_admissions:0,new_full_type_admissions:0,actual_result_observer_invocations:0,
  new_restoration_scope:false,
  qualification:"Historical Root-closed pre-entry failure only; zero source/type or provider entry and no complete source partition. All19 exact identities remain unconsumed. No BATCH/cache or admission snapshot is invented."};
 p.current_control_review={status:current.controlPeer?"DISTINCT_CURRENT_CONTROL_PEER_CLOSED":"PENDING_DISTINCT_CURRENT_CONTROL_PEER_AT_PREPARATION",interface:current.interfacePin,freeze:current.freezePin,...(current.controlPeer?{review:current.controlPeer}:{})};
 p.execution={plan_text_preparation:true,original_endpoint_requests:0,source_provider_type_invocations:0,refs:0,actual_guard36_observer_calls:0};
 p.qualification="Frozen expected Guard36 controls only, never actual outcome evidence. All58 prior provider scopes and19 source/type targets remain exact. Historical35 is a separate zero-entry PRE_ENTRY_FAILURE, not a complete source partition. Root must supply complete authenticated original36 byte evidence before any adoption candidate is returned.";
 return p;
}

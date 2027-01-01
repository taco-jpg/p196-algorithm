function buildGuard35ExpectedPlan(parent,parentPins,current,added34,hash){
 const clone=x=>JSON.parse(JSON.stringify(x)),eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b));
 function sort(x){if(Array.isArray(x))return x.map(sort);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])]));return x;}
 const must=(b,s)=>{if(!b)throw Error("Guard35 expected-plan binding: "+s);};
 const m=current.manifest,sel=current.selection,p=clone(parent);
 must(m.task==="root494839-original-guard35","current task");
 must(m.counts.restored_qualified_objects===58&&m.counts.native_qualified_objects===33&&m.counts.external_original_objects===25&&m.counts.restored_object_bytes===38653904,"exact58 scope");
 must(m.counts.new_guard_sources===19&&m.counts.new_public_types===75&&m.counts.total_source_ordered_axioms===61,"exact19 type/audit scope");
 must(m.build_order.length===19&&Object.keys(m.public_type_audits_by_module).length===19,"complete partition");
 must(eq(m.selection,current.selectionPin),"selection pin");
 must(eq(m.adopted_guard34_descriptor,added34.descriptor)&&eq(m.adopted_guard34_helper,added34.helper)&&eq(m.adopted_guard34_retention,added34.retained),"exact added34 component");
 must(m.current_consumption_context.git_blob==="91add56a6ff41a868978f5e0d83bb1a99acc3970","actual960 context");
 for(const field of ["limits","runtime","prior_descriptor","saved_carrier_catalog","restoration_helper","guard23_snapshot","guard24_consumption_snapshot","guard25_consumption_snapshot","guard26_consumption_snapshot","guard27_consumption_snapshot","guard28_consumption_snapshot","guard29_consumption_snapshot","guard30_consumption_snapshot","guard31_consumption_snapshot","guard32_consumption_snapshot","guard33_consumption_snapshot","saved_affine_snapshot"]){
  const oldKey=field==="saved_carrier_catalog"?"prior_carrier_catalog":field;
  must(eq(m[field],parent[oldKey]),"literal inherited "+field);
 }
 for(const n of [25,26,27,28,30,31,32]){
  const a=parent["adopted_guard"+n];
  must(eq(m["adopted_guard"+n+"_descriptor"],a.descriptor)&&eq(m["adopted_guard"+n+"_helper"],a.helper),"inherited added"+n+" component");
 }
 const original34Snapshot={...Object.fromEntries(Object.entries(added34.authorities).map(([name,row])=>[name,row.pin])),observation:added34.observation,observer_peer:added34.observer_peer};
 must(eq(m.guard34_consumption_snapshot,original34Snapshot),"whole original34 snapshot");
 must(current.frozen&&["controller","authority","workflow"].every(k=>current.frozen[k]?.git_blob?.length===40),"Root frozen triple");
 p.schema=parent.schema.replace("GUARD34","GUARD35");
 p.status="EXACT_FROZEN_CONTROL_EXPECTATIONS_NOT_LIVE_EVIDENCE";
 p.task=m.task;p.checkpoint_root=m.checkpoint_root;p.workflow_path=m.workflow_path;p.activation_path=m.activation_path;
 p.frozen=clone(current.frozen);p.manifest=current.manifestPin;p.selection=current.selectionPin;p.interface=current.interfacePin;
 p.parent_observer=parentPins.source;p.parent_plan=parentPins.plan;
 p.counts=clone(m.counts);
 p.targets=m.build_order.map((t,i)=>{
  must(t.index===i,"literal target order "+i);
  const dig=hash.textPin(JSON.stringify(sort(t))),driver=m.public_type_audits_by_module[t.module];
  must(driver&&eq(driver,t.public_type_audit)&&driver.public_type_count===t.public_type_count,"driver binding "+i);
  const namesMatch=(literal,names)=>literal.length===names.length&&literal.every((cmd,j)=>cmd===names[j]||cmd===names[j].replace(t.audit_namespace+".",""));
  must(eq(driver.audits,t.audits)&&namesMatch(t.literal_ordered_audits,t.audits)&&namesMatch(driver.literal_ordered_audits,driver.audits),"exact ordered qualified or namespace-relative audit names "+i);
  return {index:i,module:t.module,source:t.source,source_path:"source_"+i+"/SOURCE.lean.txt",relative_source:t.relative_source,role:t.role,imports:t.imports,evidence_kind:t.evidence_kind,ordered_audits:t.audits,literal_ordered_audits:t.literal_ordered_audits,whole_target_digest:{sha256:dig.sha256,bytes:dig.bytes},driver,source_object_path:"source_"+i+"/"+t.module.split(".").pop()+".olean",type_folder:"source_"+i+"_public_types",source_api:t.author_api,closed_source_peer:t.independent_peer};
 });
 const uppercase=m.build_order.filter(t=>t.type_authority.public_predicate==="VISIBILITY_PUBLIC_UPPERCASE");
 must(eq(uppercase.map(t=>t.index),[0,16]),"only two explicit uppercase loss selectors");
 must(Array.isArray(current.uppercaseAdapters)&&current.uppercaseAdapters.length===2,"complete uppercase authority contracts");
 p.declaration_schema_adapters=current.uppercaseAdapters.map(a=>{
  const t=m.build_order[a.target_index];
  must(t.module===a.module&&eq(t.source,a.source)&&eq(t.author_api,a.API),"uppercase exact current source/API");
  must(eq(t.type_authority.declarations_path,a.declarations_path)&&t.type_authority.public_predicate===a.public_predicate,"uppercase exact selector path");
  must(t.public_type_count===a.public_type_count&&eq(t.public_type_audit.source,a.driver),"uppercase full imported types");
  must(eq(a.allowed_visibility,["PUBLIC","PRIVATE"])&&a.selected_visibility==="PUBLIC"&&a.no_default_visibility===true,"strict uppercase values");
  return clone(a);
 });
 p.declaration_schema_adapter_contract=current.uppercaseContract;
 must(p.targets.reduce((s,t)=>s+t.source.bytes,0)===m.counts.source_bytes,"whole source byte sum");
 must(p.targets.reduce((s,t)=>s+t.driver.source.bytes,0)===m.counts.driver_bytes,"whole driver byte sum");
 must(p.targets.reduce((s,t)=>s+t.driver.public_type_count,0)===75&&p.targets.reduce((s,t)=>s+t.ordered_audits.length,0)===61,"full types and audits");
 p.adopted_guard34=clone(added34);p.guard34_consumption_snapshot=clone(m.guard34_consumption_snapshot);
 p.current_consumption_context=clone(m.current_consumption_context);
 p.omission_inventory_schema="P196_GUARD35_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1";
 p.omission_contract.additional_saved_object_count=20;p.omission_contract.additional_saved_object_bytes=8976464;
 p.prior_scope={...p.prior_scope,copied_contract:58,saved_git_carriers_contract:58,native_contract:33,additional_fully_emitted_saved_objects:20,
  outside_required_cone_qualification:"Previously qualified objects retain their exact original scopes. This exact58 selection neither revokes outside-cone qualification nor creates broader scope."};
 p.global_qualification_policy=m.global_qualification_policy;
 p.restoration_output.qualification="All inherited54 restoration readers remain literal. Four admitted original34 objects and their preserved evidence are separately read in full; no compiler, type, archive or endpoint entry.";
 p.current_inputs_verified={path:"INPUTS_VERIFIED.json",status:current.inputStatus,excluded_source_count:960,
  emitted_evidence_scope:"Exact current manifest/authority/input/BATCH/cache bindings. Four copied original34 objects and full original source/type evidence retain only their original12 types and11 audits.",
  new_provider_or_type_credit:0};
 p.current_control_review={status:current.controlPeer?"DISTINCT_CURRENT_CONTROL_PEER_CLOSED":"PENDING_DISTINCT_CURRENT_CONTROL_PEER_AT_PREPARATION",interface:current.interfacePin,freeze:current.freezePin,...(current.controlPeer?{review:current.controlPeer}:{})};
 p.original34_copy_qualification={component_peer:current.saved58Peer,original_observer_peer:added34.observer_peer,original_observation:added34.observation,retained_public_types:12,retained_ordered_audits:11,new_type_or_audit_credit:0};
 p.qualification="Frozen expected Guard35 controls only, never actual outcome evidence. All58 prior provider scopes remain exact. Root must supply one complete authenticated original35 byte partition before any adoption candidate is returned.";
 p.execution={plan_text_preparation:true,original_endpoint_requests:0,source_provider_type_invocations:0,refs:0,actual_guard35_observer_calls:0};
 return p;
}
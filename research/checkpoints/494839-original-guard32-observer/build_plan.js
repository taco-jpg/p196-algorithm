
function buildObserver32Plan(X,H){
 const P=JSON.parse(JSON.stringify(X.parentPlan)),m=X.manifest,d=X.addedDescriptor;
 const canonical=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canonical).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";
 const dig=v=>{const p=H.textPin(canonical(v));return{sha256:p.sha256,bytes:p.bytes};};
 const check=(v,s)=>{if(!v)throw Error(s);};
 check(m.build_order.length===17&&m.counts.new_public_types===89&&m.counts.total_source_ordered_axioms===67,"Current exact seventeen-source type/audit scope");
 check(m.counts.restored_qualified_objects===50&&m.counts.restored_object_bytes===35332896&&m.counts.saved_git_payload_bytes===26033273,"Current exact saved50 scope");
 check(d.providers.length===1&&H.equal(d.authorities,m.guard31_consumption_snapshot)&&H.equal(X.addedDescriptorPin,m.adopted_guard31_descriptor),"Exact added31 descriptor and original authority");
 for(const t of m.build_order){
  check(t.audits.every(x=>typeof x==="string")&&t.literal_ordered_audits.every(x=>typeof x==="string"),"Every current source audit is a declaration-name string");
  const q=m.public_type_audits_by_module[t.module];
  check(q&&H.equal(q,t.public_type_audit)&&q.audits.every(x=>typeof x==="string")&&q.literal_ordered_audits.every(x=>typeof x==="string"),"Every current driver and audit name matches the reviewed descriptor");
 }
 P.schema="P196_GUARD32_IMMUTABLE_EXPECTED_PLAN_V1";
 P.status="EXACT_FROZEN_CONTROL_EXPECTATIONS_NOT_LIVE_EVIDENCE";
 P.task=m.task;P.checkpoint_root=m.checkpoint_root;P.workflow_path=m.workflow_path;P.activation_path=m.activation_path;
 P.frozen=X.frozen;P.manifest=X.manifestPin;P.selection=X.selectionPin;P.interface=X.interfacePin;
 P.parent_observer=X.parentSourcePin;P.parent_plan=X.parentPlanPin;
 P.counts=m.counts;P.limits=m.limits;P.runtime=m.runtime;
 P.targets=m.build_order.map(t=>{
  const f="source_"+t.index;
  return{index:t.index,module:t.module,source:t.source,source_path:f+"/SOURCE.lean.txt",
   relative_source:t.relative_source,role:t.role,imports:t.imports,evidence_kind:t.evidence_kind,
   ordered_audits:t.audits,literal_ordered_audits:t.literal_ordered_audits,whole_target_digest:dig(t),
   driver:m.public_type_audits_by_module[t.module],
   source_object_path:f+"/"+t.module.split(".").pop()+".olean",type_folder:f+"_public_types",
   source_api:t.author_api,closed_source_peer:t.independent_peer};
 });
 P.omission_inventory_schema="P196_GUARD32_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1";
 P.omission_contract={...P.omission_contract,additional_saved_object_count:12,additional_saved_object_bytes:5655456};
 P.prior_scope={...P.prior_scope,copied_contract:50,saved_git_carriers_contract:50,native_contract:25,
  outside_required_cone_qualification:m.global_qualification_policy,additional_fully_emitted_saved_objects:12};
 P.global_qualification_policy=m.global_qualification_policy;
 P.restoration_output={...P.restoration_output,
  qualification:"The literal saved38 result and original25/26/27/28, five affine and original30 readers are preserved. One already admitted original31 Growth object is copied separately in full, restoring50 providers without compiler, type, archive or endpoint entry."};
 P.current_consumption_context=m.current_consumption_context;
 P.guard31_consumption_snapshot=m.guard31_consumption_snapshot;
 P.current_control_review=X.currentControlReview;
 P.current_inputs_verified={path:"INPUTS_VERIFIED.json",status:"EXACT_FIXED50_SEVENTEEN_SOURCE_INPUTS_VERIFIED",excluded_source_count:947,
  emitted_evidence_scope:"Controller-emitted current input verification and exact snapshot/context bindings. The single original31 admitted Growth copy additionally emits its own original authority documents and evidence.",
  new_provider_or_type_credit:0};
 const providers=d.providers,base="adopted_guard31_evidence";
 const records=providers.map((p,j)=>({
  index:49+j,module:p.module,source:p.source,object:p.object,imports:p.imports,kind:p.kind,
  status:"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",
  original_qualification_locator:{document:p.qualification.document,path:p.qualification.path},
  original_qualification_digest:p.qualification.whole_row_digest,original_qualification_scope_unchanged:true,
  original_public_types:p.public_type_count,original_ordered_audits:p.ordered_audits,
  original_driver:p.driver,original_qualified_receipt:p.evidence.qualified_receipt,
  retained_and_fully_emitted:m.adopted_guard31_retention[j],new_full_public_type_credit:0,
  source_compiler_invocations:0,provider_compiler_invocations:0,imported_type_audit_invocations:0,
  new_external_archive_acquisitions:0,original_endpoint_requests:0,old_archive_downloads:0,historical_registry_or_ledger_writes:0
 }));
 const result={schema:"P196_GUARD32_ADOPTED_GUARD31_COPY_RESULT_V1",status:"COMPLETE_EXACT_COPY_ONLY",
  descriptor:m.adopted_guard31_descriptor,original_adoption:d.authorities.adoption,copies:records,
  retained_and_fully_emitted:m.adopted_guard31_retention,counts:d.counts,
  original_qualification_scope_unchanged:true,new_source_provider_or_type_invocations:0,new_external_archive_acquisitions:0};
 check(H.equal(result,X.expectedAddedResult),"Exact current native-author copy-result schema");
 P.adopted_guard31={
  descriptor:m.adopted_guard31_descriptor,helper:m.adopted_guard31_helper,providers,
  expected_records:records,expected_result:result,restore_receipt_paths:providers.map(p=>"restored_"+p.index+"/RESTORE_RECEIPT.json"),
  result_path:"RESTORED_ADOPTED_GUARD31.json",retained:m.adopted_guard31_retention,
  descriptor_path:base+"/DESCRIPTOR.json",
  source_paths:providers.map((p,j)=>base+"/source_"+j+"/SOURCE.lean.txt"),
  driver_paths:providers.map((p,j)=>base+"/source_"+j+"/AUDIT.lean.txt"),
  authorities:Object.fromEntries(["adoption","custody","inventory","batch","cache","runtime"].map(n=>[n,{path:base+"/"+n.toUpperCase()+".json",pin:d.authorities[n]}])),
  evidence:providers.map((p,j)=>Object.fromEntries(Object.entries(p.evidence).map(([n,pin])=>[n,{path:base+"/source_"+j+"/"+n+".original",pin}]))),
  original_targets:d.original_targets,original_partition:d.original_partition,original_manifest:d.original_manifest,
  observation:d.authorities.observation,observer_peer:d.authorities.observer_peer,original_public_types:13,
  original_ordered_audits:11,new_type_or_audit_credit:0
 };
 P.qualification="Preparatory expected controls only, never live evidence. All50 original provider scopes are retained. Current source/type outcomes are determined solely from the one actual original32 byte partition supplied later by Root.";
 P.execution={plan_text_preparation:1,original_endpoint_requests:0,source_provider_type_invocations:0,refs:0};
 return P;
}

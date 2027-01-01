
function buildObserver33Plan(X,H){
 const P=JSON.parse(JSON.stringify(X.parentPlan)),m=X.manifest,d=X.addedDescriptor;
 const canonical=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canonical).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";
 const dig=v=>{const p=H.textPin(canonical(v));return{sha256:p.sha256,bytes:p.bytes};};
 const check=(v,s)=>{if(!v)throw Error(s);};
 check(m.build_order.length===14&&m.counts.new_public_types===63&&m.counts.total_source_ordered_axioms===49,"Current exact fourteen-source type/audit scope");
 check(m.counts.restored_qualified_objects===54&&m.counts.restored_object_bytes===37465576&&m.counts.saved_git_payload_bytes===28165953,"Current exact saved54 scope");
 check(d.providers.length===4&&H.equal(d.authorities,m.guard32_consumption_snapshot)&&H.equal(X.addedDescriptorPin,m.adopted_guard32_descriptor),"Exact added32 descriptor and original authority");
 for(const t of m.build_order){
  check(t.audits.every(x=>typeof x==="string")&&t.literal_ordered_audits.every(x=>typeof x==="string"),"Every current source audit is a declaration-name string");
  const q=m.public_type_audits_by_module[t.module];
  check(q&&H.equal(q,t.public_type_audit)&&q.audits.every(x=>typeof x==="string")&&q.literal_ordered_audits.every(x=>typeof x==="string"),"Every current driver and audit name matches the reviewed descriptor");
 }
 P.schema="P196_GUARD33_IMMUTABLE_EXPECTED_PLAN_V1";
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
 P.omission_inventory_schema="P196_GUARD33_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1";
 P.omission_contract={...P.omission_contract,additional_saved_object_count:16,additional_saved_object_bytes:7788136};
 P.prior_scope={...P.prior_scope,copied_contract:54,saved_git_carriers_contract:54,native_contract:29,
  outside_required_cone_qualification:m.global_qualification_policy,additional_fully_emitted_saved_objects:16};
 P.global_qualification_policy=m.global_qualification_policy;
 P.restoration_output={...P.restoration_output,
  qualification:"All saved50 restoration readers remain literal. Four admitted original32 objects are separately read in full, restoring54 providers without compiler, type, archive or endpoint entry."};
 P.current_consumption_context=m.current_consumption_context;
 P.guard32_consumption_snapshot=m.guard32_consumption_snapshot;
 P.current_control_review=X.currentControlReview;
 P.current_inputs_verified={path:"INPUTS_VERIFIED.json",status:"EXACT_FIXED54_FOURTEEN_SOURCE_INPUTS_VERIFIED",excluded_source_count:953,
  emitted_evidence_scope:"Controller-emitted current input verification and exact snapshot/context bindings. The four original32 admitted copies additionally emit their exact original authority documents and evidence.",
  new_provider_or_type_credit:0};
 const providers=d.providers,base="adopted_guard32_evidence";
 const records=providers.map((p,j)=>({
  index:50+j,module:p.module,source:p.source,object:p.object,imports:p.imports,kind:p.kind,
  status:"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",
  original_qualification_locator:{document:p.qualification.document,path:p.qualification.path},
  original_qualification_digest:p.qualification.whole_row_digest,original_qualification_scope_unchanged:true,
  original_public_types:p.public_type_count,original_ordered_audits:p.ordered_audits,
  original_driver:p.driver,original_qualified_receipt:p.evidence.qualified_receipt,
  retained_and_fully_emitted:m.adopted_guard32_retention[j],new_full_public_type_credit:0,
  source_compiler_invocations:0,provider_compiler_invocations:0,imported_type_audit_invocations:0,
  new_external_archive_acquisitions:0,original_endpoint_requests:0,old_archive_downloads:0,historical_registry_or_ledger_writes:0
 }));
 const result={schema:"P196_GUARD33_ADOPTED_GUARD32_COPY_RESULT_V1",status:"COMPLETE_EXACT_COPY_ONLY",
  descriptor:m.adopted_guard32_descriptor,original_adoption:d.authorities.adoption,copies:records,
  retained_and_fully_emitted:m.adopted_guard32_retention,counts:d.counts,
  original_qualification_scope_unchanged:true,new_source_provider_or_type_invocations:0,new_external_archive_acquisitions:0};
 check(H.equal(result,X.expectedAddedResult),"Exact current native-author copy-result schema");
 P.adopted_guard32={
  descriptor:m.adopted_guard32_descriptor,helper:m.adopted_guard32_helper,providers,
  expected_records:records,expected_result:result,restore_receipt_paths:providers.map(p=>"restored_"+p.index+"/RESTORE_RECEIPT.json"),
  result_path:"RESTORED_ADOPTED_GUARD32.json",retained:m.adopted_guard32_retention,
  descriptor_path:base+"/DESCRIPTOR.json",
  source_paths:providers.map((p,j)=>base+"/source_"+p.original_index+"/SOURCE.lean.txt"),
  driver_paths:providers.map((p,j)=>base+"/source_"+p.original_index+"/AUDIT.lean.txt"),
  authorities:Object.fromEntries(["adoption","custody","inventory","batch","cache","runtime"].map(n=>[n,{path:base+"/"+n.toUpperCase()+".json",pin:d.authorities[n]}])),
  evidence:providers.map((p,j)=>Object.fromEntries(Object.entries(p.evidence).map(([n,pin])=>[n,{path:base+"/source_"+p.original_index+"/"+n+".original",pin}]))),
  original_targets:d.original_targets,original_partition:d.original_partition,original_manifest:d.original_manifest,
  observation:d.authorities.observation,observer_peer:d.authorities.observer_peer,original_public_types:29,
  original_ordered_audits:21,new_type_or_audit_credit:0
 };
 P.qualification="Preparatory expected controls only, never live evidence. All54 original provider scopes are retained. Current source/type outcomes are determined solely from the one actual original33 byte partition supplied later by Root.";
 P.execution={plan_text_preparation:1,original_endpoint_requests:0,source_provider_type_invocations:0,refs:0};
 return P;
}


function buildGuard24ObserverPlan(input,H){
 const {textPin,canonical,equal}=H,clone=v=>JSON.parse(JSON.stringify(v));
 const m=JSON.parse(input.manifest),d=JSON.parse(input.descriptor),catalog=JSON.parse(input.catalogue),original=JSON.parse(input.original23_cache),parent=JSON.parse(input.parent_plan);
 const pin3=p=>Object.fromEntries(["git_blob","bytes","sha256"].map(k=>[k,p[k]]));
 const valid=p=>p&&/^[0-9a-f]{40}$/.test(p.git_blob)&&Number.isSafeInteger(p.bytes)&&/^[0-9a-f]{64}$/.test(p.sha256);
 for(const k of ["controller","authority","workflow"])if(!valid(input.frozen[k]))throw Error("Complete actual Root frozen pin required: "+k);
 if(m.counts.saved_git_objects!==38||d.saved_git_providers.length!==38||catalog.rows.length!==38||original.restored_rows.length!==38)throw Error("Exact38 saved scope");
 const dig=v=>{const x=textPin(canonical(v));return{sha256:x.sha256,bytes:x.bytes};};
 const P=clone(parent);
 P.schema="P196_GUARD24_IMMUTABLE_RESULT_OBSERVER_PLAN_V1";
 P.status="EXPECTED_CONTRACT_ONLY_NOT_ACTUAL_EVIDENCE";
 P.task=m.task;P.checkpoint_root=m.checkpoint_root;P.workflow_path=m.workflow_path;P.activation_path=m.activation_path;
 P.frozen=clone(input.frozen);P.manifest=textPin(input.manifest);P.selection=textPin(input.selection);
 P.interface=textPin(input.interface);
 P.parent_observer=input.parent_observer_pin;P.parent_plan=textPin(input.parent_plan);
 delete P.guard22_snapshot;P.guard23_snapshot=clone(m.guard23_snapshot);
 P.prior_descriptor=textPin(input.descriptor);P.restoration_helper=m.restoration_helper;
 P.limits=clone(m.limits);P.runtime=clone(m.runtime);P.counts=clone(m.counts);
 P.providers=d.saved_git_providers.map((row,index)=>{
  const route=catalog.rows[index],q=original.restored_rows[index],binding=row.qualification;
  if(index!==row.index||!equal(textPin(canonical(q)+"\n"),binding.whole_row_digest)||
     !["module","source","object","imports","kind"].every(k=>equal(row[k],q[k])&&equal(route[k],row[k])))throw Error("Exact original provider row "+index);
  const record={module:row.module,source:row.source,object:row.object,imports:row.imports,
   kind:row.kind,status:"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",
   original_qualification_locator:{document:binding.document,path:binding.path},
   original_qualification_digest:binding.whole_row_digest,
   original_qualification_scope_unchanged:true,retained_carrier:route,
   new_full_public_type_credit:0,source_compiler_invocations:0,
   provider_compiler_invocations:0,imported_type_audit_invocations:0,
   new_external_archive_acquisitions:0,original_endpoint_requests:0,old_archive_downloads:0,
   historical_registry_or_ledger_writes:0};
  return{index,module:row.module,source:row.source,object:row.object,imports:row.imports,kind:row.kind,
   transport:{kind:route.route==="BOUNDED_ZLIB_GIT"?"EXACT_ZLIB_ORIGINAL_OBJECT":"EXACT_RAW_GIT_OBJECT",
    payload:route.payload,object:row.object,retained_path:route.retained_path,carrier_descriptor:route.carrier_descriptor},
   restore_receipt_path:"restored_"+index+"/RESTORE_RECEIPT.json",expected_restore_record_digest:dig(record),
   original_qualification_locator:record.original_qualification_locator,
   original_qualification_digest:record.original_qualification_digest,catalogue_row:route};
 });
 P.targets=m.build_order.map(t=>({
  index:t.index,module:t.module,source:t.source,source_path:"source_"+t.index+"/SOURCE.lean.txt",
  relative_source:t.relative_source,role:t.role,imports:t.imports,evidence_kind:t.evidence_kind,
  ordered_audits:t.audits,literal_ordered_audits:t.literal_ordered_audits,
  whole_target_digest:dig(t),driver:t.public_type_audit,
  source_object_path:"source_"+t.index+"/"+t.module.split(".").at(-1)+".olean",
  type_folder:"source_"+t.index+"_public_types",source_api:t.author_api,closed_source_peer:t.independent_peer
 }));
 P.prior_carrier_catalog=textPin(input.catalogue);
 P.prior_catalogue_metadata=Object.fromEntries(Object.entries(catalog).filter(([k])=>k!=="rows"));
 P.omission_inventory_path="CLOUD_CARRIER_INVENTORY.json";
 P.omission_inventory_schema="P196_GUARD24_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1";
 P.omission_contract={allowed_payloads:38,payload_bytes:20377817,object_bytes:29677440,
  catalogue_always_byte_read:true,inventory_always_byte_read:true,all_new_source_type_object_bytes_required:true,
  new_external_archive_acquisitions:0,prior_scope_credit_added:0};
 P.prior_authority_inputs=clone(d.authorities);
 delete P.new_external_carriers;
 P.normalize_saved_qualification={module:d.normalize.module,source:d.normalize.source,object:d.normalize.object,
  original_receipt:d.normalize.original_receipt,original_verification_scope:d.normalize.original_verification_scope,
  original_ordered_audits:d.normalize.original_ordered_audits,original_runtime:d.normalize.original_runtime,
  original23_acquisition_result:d.authorities.guard23_copy1_result,
  original23_acquisitions:1,current24_acquisitions:0,new_full_public_type_credit:0,
  current_original_qualification_locator:P.providers[37].original_qualification_locator,
  current_original_qualification_digest:P.providers[37].original_qualification_digest};
 P.prior_scope={copied_contract:38,saved_git_carriers_contract:38,new_external_carriers_contract:0,
  native_contract:13,external_original_named_audits_contract:25,new_external_full_type_credit:0,
  outside_required_cone_qualification:m.global_qualification_policy};
 P.global_qualification_policy=m.global_qualification_policy;
 P.unknown_live_fields=["original run_id and job_id","actual stage_commit and sole activation_commit",
  "Root-authenticated original custody and complete inventory identities",
  "all original emitted member bytes and exact38 prior omission markers","actual final retention inventory",
  "each source/type disposition, process outcome, stream, duration, and fresh object identity",
  "complete BATCH/cache or preserved incomplete-control evidence"];
 P.qualification="Expected frozen controls and exact historical qualifications are constraints, never new outcome evidence. Only actual source PASS plus exact imported type/audit PASS and independently hashed fresh bytes permit adoption. All38 prior copies preserve original scopes; Normalize retains six original named audits and zero added full-public-type credit. Current external archive acquisitions are zero.";
 if(P.providers.filter(x=>x.kind==="ROOT361_ORIGINAL_NAMED_AUDITS").length!==25||
    P.providers.reduce((n,x)=>n+x.object.bytes,0)!==29677440||
    P.providers.reduce((n,x)=>n+x.transport.payload.bytes,0)!==20377817||
    P.targets.length!==7||P.targets.reduce((n,x)=>n+x.driver.public_type_count,0)!==88)throw Error("Current plan totals");
 return P;
}

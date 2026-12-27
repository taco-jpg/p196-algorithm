function buildEntries(){
 const p=load("f49:intake:PLAN"),m=load("f49:intake:MASTER"),f=load("f49:intake:FULL"),rec=load("f49:intake:RESULT_RECORDS"),dir=load("f49:intake:RESULT_DIR");
 const artifact=(name,pin)=>({path:dir+"/"+name,...pin}),entries={};
 if(m.completed_targets.length!==3)throw Error("completed prefix mismatch");
 for(let i=0;i<3;i++){
  const sr=p.source_records[i],module=sr.module,t=m.targets[module],bt=load("f49:intake:BYTE_TARGET"+i),sc=bt.original_manifest_identity;
  if(module!==m.completed_targets[i]||t.status!=="passed"||t.object_sha256!==bt.object.sha256||sr.source.sha256!==sc.source_sha256||sc.object_bytes!==bt.object.bytes)throw Error("entry source/object mismatch");
  const stem="accepted-objects/objects/"+module,sp=rec[stem+".lean"],cp=rec[stem+".olean.gz.b64"],side=rec[stem+".json"],path=module.replaceAll(".","/");
  for(const pin of [sp,cp,side,rec["target-"+i+".json"],rec["AuditTarget"+i+".lean"]])if(!pin?.path||!pin.blob||!pin.sha256||!Number.isSafeInteger(pin.bytes))throw Error("missing public identity");
  entries[module]={
   source:"sources/"+path+".lean",source_sha256:sp.sha256,source_bytes:sp.bytes,
   object:"lib/"+path+".olean",object_sha256:bt.object.sha256,object_bytes:bt.object.bytes,
   imports:sr.imports,status:"ACTUAL_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASS_REUSABLE",new_compilation:false,
   provenance:{
    run_id:f.run.id,run_attempt:f.run.attempt,job_id:f.run.job_id,source_commit:f.source_commit,receipt_commit:f.receipt_commit,master_status:m.status,
    selector:["targets",module],original_target_index:i,source_blob:sp.blob,
    completed_predecessors:t.completed_predecessors,predecessor_objects:t.predecessor_objects,
    strict_object_and_replayed_object_identical:t.strict_object_and_replayed_object_identical,
    build_exit_code:t.build.exit_code,replay_exit_code:t.replay.exit_code,endpoint_audit_exit_code:t.endpoint_audit.exit_code,
    build_seconds:t.build.seconds,replay_seconds:t.replay.seconds,audit_seconds:t.endpoint_audit.seconds,axioms:t.axioms,
    object_bytes_locally_rehashed:false,object_bytes_verified_in_owner_runtime:true,
    byte_verification_method:"Unchanged bounded pure JavaScript cloud decoder invoked exactly once per new original carrier; encoded/gzip/object SHA256, gzip zero mtime, CRC and extent checked. No filesystem materialization, raw-object Git publication, compiler, checker or audit rerun.",
    local_byte_intake:f.byte_intake,local_byte_intake_selector:["entries",i],
    individual_byte_receipt:artifact("BYTE_TARGET"+i+".json",load("f49:intake:BYTE_TARGET"+i+"_pin")),
    byte_execution_environment:bt.execution_environment,filesystem_materialization:false,
    gzip_sha256:bt.gzip.sha256,gzip_bytes:bt.gzip.bytes,encoded_object_sha256:cp.sha256,encoded_object_bytes:cp.bytes,
    encoded_object_file:cp.path,encoded_object_blob:cp.blob,sidecar_file:side.path,sidecar_blob:side.blob,sidecar_sha256:side.sha256,
    compiler_sha256:m.compiler_sha256,checker_sha256:m.checker_sha256,checker_commit:m.checker_commit,
    audit_source:rec["AuditTarget"+i+".lean"],declared_audit_template:sr.audit,actual_audit_construction:"Original gate import plus exact fully qualified selectors.",
    action_records:{build:rec["strict-build-"+i+".json"],replay:rec["official-same-object-replay-"+i+".json"],audit:rec["audit-imported-endpoints-"+i+".json"]},
    build_log:rec["strict-build-"+i+".log"],replay_log:rec["official-same-object-replay-"+i+".log"],audit_log:rec["audit-imported-endpoints-"+i+".log"],
    full_intake:artifact("FULL_INTAKE.json",load("f49:intake:FULL_pin")),original_input_context:p.prior_context,
    master_file:rec["strict-object-verification.json"].path,master_blob:rec["strict-object-verification.json"].blob,master_sha256:rec["strict-object-verification.json"].sha256,
    target_file:rec["target-"+i+".json"].path,target_blob:rec["target-"+i+".json"].blob,target_sha256:rec["target-"+i+".json"].sha256,
    source_pins_file:rec["source_pins.json"].path,source_pins_blob:rec["source_pins.json"].blob,source_pins_sha256:rec["source_pins.json"].sha256,
    publication_manifest_file:rec["accepted-objects/manifest.json"].path,publication_manifest_blob:rec["accepted-objects/manifest.json"].blob,publication_manifest_sha256:rec["accepted-objects/manifest.json"].sha256,
    publication_exit_code:0,original_caller_envelope:rec["publication-caller-envelope.json"],
    decoded_object_git_blob:null,decoded_object_publication:"Not published as a raw Git object; verified original encoded carrier remains immutable and copy-only.",
    original_acquisitions:{log_for_cohort:1,carrier_for_module:1,decode_for_module:1,all_slots_closed:true}
   }
  };
 }
 return entries;
}

function buildCopyGroup(){
 const f=load("f49:intake:FULL"),m=load("f49:intake:MASTER"),p=load("f49:intake:PLAN"),rec=load("f49:intake:RESULT_RECORDS"),dir=load("f49:intake:RESULT_DIR");
 const a=(name,pin)=>({path:dir+"/"+name,...pin}),pairs={};
 for(let i=0;i<3;i++){const module=m.completed_targets[i],bt=load("f49:intake:BYTE_TARGET"+i),stem="accepted-objects/objects/"+module;
  pairs[module]={source:rec[stem+".lean"],encoded_object:rec[stem+".olean.gz.b64"],object_sha256:bt.object.sha256,object_bytes:bt.object.bytes,gzip_sha256:bt.gzip.sha256,gzip_bytes:bt.gzip.bytes};}
 const evidence=[
  a("FULL_INTAKE.json",load("f49:intake:FULL_pin")),f.byte_intake,
  a("ACCEPTED_ENTRIES.json",load("f49:intake:ACCEPTED_ENTRIES_pin")),
  a("STATE14_CLOSED.json",load("f49:intake:CLOSED_STATE_pin")),
  a("METADATA_VALIDATION02.json",load("f49:intake:METADATA_VALIDATION02_pin")),
  a("METADATA_VALIDATOR_SOURCE02.js",load("f49:intake_validator_source02_pin")),
  a("METADATA_VALIDATOR_ROOT_PEER.json",load("f49:intake:SOURCE02_ROOT_PEER_pin")),
  a("METADATA_VALIDATOR_DELTA.json",load("f49:intake_validator_source02_delta_pin")),
  a("ORIGINAL_METADATA_READBACK.json",load("f49:intake:ORIGINAL_METADATA_READBACK_pin")),
  a("TERMINAL_METADATA.json",load("f49:intake:TERMINAL_pin")),
  a("ORIGINAL_JOB_LOG.txt",load("f49:intake:ORIGINAL_LOG_pin")),
  a("PLAN02.json",load("f49:intake:PLAN02_pin")),p.prior_context,p.canonical_actual_context,
  ...f.individual_byte_receipts
 ];
 for(const x of evidence)if(!x.path||!x.blob||!x.sha256||!Number.isSafeInteger(x.bytes))throw Error("non-flat evidence pin");
 return {
  label:"original_reviewed_successor49_prefix_run52151458758",
  original_output:"/home/runner/work/_temp/d13-query22-reviewed-successor49-chain",
  original_master_status:m.status,original_source_commit:f.source_commit,original_receipt_commit:f.receipt_commit,
  original_dependency_count:405,master_sha256:f.master.sha256,
  original_target_order:m.target_order,original_completed_targets:m.completed_targets,
  unaccepted_targets:f.unaccepted_targets,failed_target:f.failed_target,blocked_targets:f.blocked_targets,
  modules:m.completed_targets,records:rec,pairs,evidence,
  selection_qualification:"Exactly three genuine original targets and eight imported endpoint audits. Failed target3 OOM and 45 blocked targets are excluded. All86 original report leaves and exact405-module/990-file input are retained. Canonical402 results registry is separate; no sibling-context union or proof rerun. Root admission of the proposed context additions is pending.",
  original_byte_intake:f.byte_intake,original_object_acquisitions_closed:true,
  original_caller_envelope:rec["publication-caller-envelope.json"],
  original_publication_helper:f.original_publication.helper,
  original_publication_exit_code:0,
  inputs_requirement:{
   status:"EXACT_EXISTING_CALLER_ENVELOPE_ADAPTER_REQUIRED_FOR_FUTURE_RESTORATION",
   original_output:"/home/runner/work/_temp/d13-query22-reviewed-successor49-chain",
   original_source_pins:rec["source_pins.json"],
   caller_envelope:rec["publication-caller-envelope.json"],
   publication_helper:f.original_publication.helper,
   default_metadata_limit_bytes:8388608,original_caller_bytes:8837688,
   default_object_limit_bytes:33554432,
   no_envelope_on_other_groups:true,
   qualification:"The original8837688-byte source_pins record is already authenticated by this exact external envelope. A future concrete wrapper must bind the reviewed Inputs envelope for this original output only, preserve the default8MiB limit for other metadata, and retain the separate old recovered6-only Inputs exception. This field documents a required future adapter; it neither executes restoration nor alters a frozen control."
  }
 };
}

function buildContext(kind,completeSelectedPin){
 const canonical=kind==="canonical",old=load(canonical?"f49:intake:CANONICAL_BASIS":"f49:intake:BASIS"),p=load("f49:intake:PLAN"),f=load("f49:intake:FULL"),entries=load("f49:intake:ACCEPTED_ENTRIES"),dir=load("f49:intake:RESULT_DIR"),out=JSON.parse(JSON.stringify(old));
 const currentKeys=["status","module_count","file_count","included_new","full_actual_intake","original_new_object_byte_intake","partial_master_status","current_original_master_status","failed_target_excluded","unstarted_targets_excluded","new_target_acceptance","native_preparation_targets","root_admission_pending","context_role"];
 out.frozen49_basis_current_metadata={};
 for(const k of currentKeys)if(Object.hasOwn(old,k))out.frozen49_basis_current_metadata[k]=old[k];
 const basis=canonical?p.canonical_actual_context:p.prior_context;
 out.frozen49_basis_context=basis;
 for(const [module,e] of Object.entries(entries)){
  if(Object.hasOwn(out.modules,module)||Object.hasOwn(out.files,e.source)||Object.hasOwn(out.files,e.object))throw Error("accepted-prefix overlap");
  out.modules[module]=e;out.files[e.source]={sha256:e.source_sha256,bytes:e.source_bytes};out.files[e.object]={sha256:e.object_sha256,bytes:e.object_bytes};
 }
 out.module_count=Object.keys(out.modules).length;out.file_count=Object.keys(out.files).length;
 if(out.module_count!==(canonical?405:408)||out.file_count!==(canonical?990:996))throw Error("context counts");
 out.status=canonical?"PROPOSED_ACTUAL405_RESULTS_REGISTRY_ROOT_ADMISSION_PENDING":"PROPOSED_SELECTED408_RESTORATION_CONTEXT_ROOT_ADMISSION_PENDING";
 out.root_admission_pending=true;
 out.context_role=canonical?"ACTUAL_RESULTS_REGISTRY_REQUIRES_SELECTED408":"COMPLETE_SELECTED_RESTORATION_CONTEXT";
 out.included_new=Object.keys(entries);out.full_actual_intake={path:dir+"/FULL_INTAKE.json",...load("f49:intake:FULL_pin")};
 out.original_new_object_byte_intake=f.byte_intake;out.partial_master_status=f.master_status;out.current_original_master_status=f.master_status;
 out.failed_target_excluded=f.failed_target;out.unstarted_targets_excluded=f.blocked_targets;out.new_target_acceptance=Object.keys(entries);out.native_preparation_targets=[];
 out.query22_reviewed_successor49_prefix_addition={
  source_commit:f.source_commit,receipt_commit:f.receipt_commit,run_id:f.run.id,job_id:f.run.job_id,run_attempt:1,
  full_intake:out.full_actual_intake,byte_intake:f.byte_intake,
  entries:{path:dir+"/ACCEPTED_ENTRIES.json",...load("f49:intake:ACCEPTED_ENTRIES_pin")},
  copy_group:{path:dir+"/COPY_GROUP.json",...load("f49:intake:COPY_GROUP_pin")},
  closed_state:{path:dir+"/STATE14_CLOSED.json",...load("f49:intake:CLOSED_STATE_pin")},
  original_input_context:p.prior_context,original_canonical_registry:p.canonical_actual_context,
  completed_targets:Object.keys(entries),endpoint_audits:8,failed_target:f.failed_target,blocked_targets:f.blocked_targets,
  original_master_status:f.master_status,publication_exit_code:0,
  original_counts:{log:1,carrier:3,decode:3},original_slots_closed:true,
  proof_operations_during_context_assembly:0,
  old_module_records_literal:true,old_file_records_literal:true,
  qualification:"Only the three byte-closed original49 prefix source/object pairs are appended. The target3 OOM and45 blocked sources remain excluded. Old module/file records, local warning-flag qualifications and previous publication/recovery history are literal. These new context statuses are proposals pending Root admission."
 };
 out.frozen49_current_dependency_qualification={
  self_contained:!canonical,
  complete_restoration_context:canonical?completeSelectedPin:"THIS_PROPOSED_SELECTED408_CONTEXT",
  original_native_input:p.prior_context,
  registry_basis:p.canonical_actual_context,
  selected_basis_module_count:405,canonical_basis_module_count:402,
  selected_extra_modules:Object.keys(load("f49:intake:BASIS").modules).filter(k=>!Object.hasOwn(load("f49:intake:CANONICAL_BASIS").modules,k)),
  whole_sibling_context_union:false,
  qualification:canonical?"This actual-results registry is deliberately not claimed to be a self-contained restoration closure. The separately selected Dual2 and Adjacent originals, including the retained NinePairDualBoundary dependency, remain in the complete selected408 context.":"The exact selected405 native input is retained, including the two selected Dual originals and one selected Adjacent original. No whole sibling context is merged, and no accepted proof is recompiled or replayed."
 };
 const changedModules=Object.keys(old.modules).filter(k=>JSON.stringify(out.modules[k])!==JSON.stringify(old.modules[k]));
 const changedFiles=Object.keys(old.files).filter(k=>JSON.stringify(out.files[k])!==JSON.stringify(old.files[k]));
 if(changedModules.length||changedFiles.length)throw Error("prior records changed");
 for(const e of Object.values(entries))for(const q of e.imports)if(q.startsWith("P196.")&&!Object.hasOwn(load("f49:intake:BASIS").modules,q)&&!Object.hasOwn(entries,q))throw Error("unresolved new import "+q);
 return out;
}

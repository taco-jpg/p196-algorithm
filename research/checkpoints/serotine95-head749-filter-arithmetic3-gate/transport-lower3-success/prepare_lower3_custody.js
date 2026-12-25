function prepareLower3Custody(input,pin) {
 const clone=x=>JSON.parse(JSON.stringify(x)),json=x=>JSON.stringify(x,null,2)+"\n";
 const v=input.originalRecord,scope=v.scope,records=v.original_records;
 const original={run_id:51834876942,run_attempt:1,job_id:160251939869,head_sha:"62c41e19339748893b37578392949857e74dcb28",conclusion:"success",artifact_id:17867642852,artifact_bytes:8443049,artifact_sha256:"45a52bd5fe100111f4eb62dfa4ec6f9f5efbe26dec7de05e2bbadf0a510d2d93",metadata_checkpoint:"02947e75fd61cf2223cada7120940c931f1a4ff0"};
 const carrier=input.nativePrefix+"/evidence/run-"+original.run_id+"-1/original-byte-carrier";
 const oldOriginal=JSON.parse(input.request).original;
 let controller=input.controller;const cp=[];
 function replace(oldText,newText,reason){const offset=controller.indexOf(oldText);if(offset<0||controller.indexOf(oldText,offset+1)>=0)throw Error("Nonunique controller substitution: "+reason);controller=controller.slice(0,offset)+newText+controller.slice(offset+oldText.length);cp.push({offset,old:oldText,new:newText,reason});}
 replace('PACKET = "'+input.baselinePrefix+'"','PACKET = "'+input.prefix+'"',"Third serial case path");
 replace('CARRIER = "'+JSON.parse(input.request).carrier_prefix+'"','CARRIER = "'+carrier+'"',"Original lower3 evidence carrier path");
 const oa=controller.indexOf("ORIGINAL = "),oz=controller.indexOf("\nMAX_ARCHIVE=",oa);
 replace(controller.slice(oa,oz),"ORIGINAL = "+JSON.stringify(original,null,4),"Exact original lower3 run/job/head/success/artifact/checkpoint");
 replace("Archive unchanged original run "+oldOriginal.run_id+" evidence bytes; no proof execution",
  "Archive unchanged original run "+original.run_id+" evidence bytes; no proof execution","Truthful carrier commit message");
 let workflow=input.workflow;const wp=[];
 function wreplace(oldText,newText,reason){const offset=workflow.indexOf(oldText);if(offset<0||workflow.indexOf(oldText,offset+1)>=0)throw Error("Nonunique workflow substitution: "+reason);workflow=workflow.slice(0,offset)+newText+workflow.slice(offset+oldText.length);wp.push({offset,old:oldText,new:newText,reason});}
 wreplace("name: Archive Serotine95 original profile arithmetic and finite16 bytes","name: Archive Serotine95 original lower34 weak adapter and finite4 bytes","Case label only");
 wreplace("      - "+input.baselinePrefix+"/REQUEST.json","      - "+input.prefix+"/REQUEST.json","Request path trigger");
 wreplace("run: python3 -u "+input.baselinePrefix+"/archive_original.py --self-test","run: python3 -u "+input.prefix+"/archive_original.py --self-test","Same self-test under new case path");
 wreplace("run: python3 -u "+input.baselinePrefix+"/archive_original.py --run","run: python3 -u "+input.prefix+"/archive_original.py --run","Same original copier under new case path");
 const request=clone(JSON.parse(input.request));request.status="UNFROZEN";request.root_control_review=null;
 request.original=original;request.carrier_prefix=carrier;request.expected_activation_parent_sha=null;
 request.controller_sha256=pin(controller).sha256;request.hook_sha256=pin(input.hook).sha256;request.workflow_sha256=pin(workflow).sha256;
 const names=["LOWER34_INTAKE_BOUND.json","WEAK34_INTAKE_BOUND.json","FINITE4_INTAKE_BOUND.json"];
 const selected=scope.targets.map((t,index)=>{
  const accepted=records.R95_HEAD117_MODULE_ACCEPTED.find(a=>a.module===t.module);
  const stages=records.R95_HEAD117_STAGE.filter(a=>a.module===t.module);
  if(!accepted||stages.length!==3)throw Error("Missing saved original observations");
  const memberModule=t.module.replaceAll(".","/"),stagePrefix=String(index+1).padStart(2,"0");
  return {
   target_index:index+1,module:t.module,endpoints:t.endpoints,
   source:{origin_commit:t.source_origin_commit,origin_path:t.source_origin_path,native_snapshot:v.source_packet,native_path:t.source_path,bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob},
   audit:{origin_commit:t.audit_origin_commit,origin_path:t.audit_origin_path,native_snapshot:v.source_packet,native_path:t.audit_path,bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob},
   source_api_review:t.original_source_review,imports:t.imports,
   full_public_types:Object.fromEntries(t.endpoints.map(e=>[e,input.types[e]])),
   full_type_pins:Object.fromEntries(t.endpoints.map(e=>[e,pin(input.types[e])])),
   full_expanded_audit_equal:true,
   object:{...accepted.object,git_blob:null,crc32:null},
   original_accepted_observation:accepted,original_stage_observations:stages,
   observation_kind:"COPIED_JSON_VALUES_FROM_IMMUTABLE_ORIGINAL_RECORD_NOT_ORIGINAL_RECEIPT_BYTES",
   members:{
    source:"actual-target-files/"+memberModule+".lean",object:"actual-target-files/"+memberModule+".olean",
    audit:"actual-imported-audits/ImportedAudit"+(index+1)+".lean.txt",
    original_source:"original-target-inputs/"+t.module+"/source.lean.txt",original_audit:"original-target-inputs/"+t.module+"/audit.lean.txt",
    accepted_module:"accepted-modules/"+t.module+".json",
    stages:["compile","replay","audit"].map((kind,k)=>({receipt:"stages/"+stagePrefix+"-"+kind+".json",started:"stages/"+stagePrefix+"-"+kind+".started.json",log:"logs/"+stagePrefix+"-"+kind+".log",sha256:accepted.stage_receipts[k].sha256,status:accepted.stage_receipts[k].status}))
   },suggested_bound_descriptor:names[index]
  };
 });
 const dependency={
  weak_adapter:{
   module:selected[1].module,imports:selected[1].imports,
   original_new_dependency_module:selected[0].module,original_new_dependency_object:selected[0].object,
   original_native_stage_order:["01-compile","01-replay","01-audit","02-compile","02-replay","02-audit"],
   original_direct_dependency_bindings:selected[1].original_stage_observations.map(s=>({kind:s.kind,bindings:s.direct_dependency_bindings})),
   rule:"The weak module imports the same original lower34 object only after its three accepted stages. It is not an old-context object or an unrelated source substitute.",
   reusable_restoration_order:[selected[0].module,selected[1].module]
  },
  finite4:{imports:["Std"],runtime_object:{bytes:17800,sha256:"7d3771da25b893da62564bf8198487ff28f01af5cbd410be88d493a4921b2bb1"},
   original_direct_dependency_bindings:selected[2].original_stage_observations.map(s=>({kind:s.kind,bindings:s.direct_dependency_bindings})),
   project_module_relabeling:false,
   restorer_requirement:"Retain genuine Std imports and the reviewed runtime-object dispatch. A project-only additional-module reader is not presumed compatible."}
 };
 const artifact=v.original_artifact_metadata.artifacts.find(a=>a.id===original.artifact_id);
 const bindings={
  schema:"p196-original-accepted-cohort-custody-bindings-v1",status:"ORIGINAL_ACCEPTANCE_OBSERVED_PAYLOAD_CUSTODY_PENDING",
  case:"extended lower34, weak34 adapter and finite4",original,
  original_acceptance:input.originalRecordBinding,
  original_source_snapshot:v.source_packet,original_native_branch:scope.activation_branch,
  original_selected_artifact:artifact,observed_uploader_file_count:input.uploaderCount,
  observed_count_source:"Saved original terminal log inside the bound ORIGINAL_ACCEPTANCE.json; no original job-log endpoint requested.",
  actual_zip_directory_count:null,actual_total_uncompressed_bytes:null,native_scope:scope,
  original_collector:input.originalCollector,selected_modules:selected,special_dependency_provenance:dependency,
  native_observation_authority:input.originalRecordBinding,
  original_receipt_bytes_already_acquired:false,
  full_type_authority:input.typeInventoryBinding,
  no_original_job_log_reacquisition:true,new_proof_execution:0,artifact_payload_acquisitions:0,
  intake_validator_invocations:0,actual_carrier:null,actual_independent_intake:null
 };
 const contract=clone(JSON.parse(input.intakeContract));
 contract.case=bindings.case;contract.original=original;contract.target_count=3;contract.endpoint_count=4;contract.stage_count=9;
 contract.known_accepted_targets=selected.map(x=>x.module);
 const common=["artifact-bindings.json","dependency-context.json","native-attempt-started.json","native-attempt-result.json","accepted-targets.json","actual-run-identity.json","actual-context-inventory.json","actual-provider-files/runtime_manifest.json","controls/scope.json"];
 contract.required_original_members=[...common,...selected.flatMap(x=>[x.members.source,x.members.object,x.members.audit,x.members.original_source,x.members.original_audit,x.members.accepted_module,...x.members.stages.flatMap(s=>[s.receipt,s.started,s.log])])];
 contract.archive={format:"zip",artifact_id:original.artifact_id,bytes:original.artifact_bytes,sha256:original.artifact_sha256,git_blob:null,
  local_file:"original-lower3-artifact.zip",carrier_prefix:carrier,chunk_size:2097152,expected_chunk_count:Math.ceil(original.artifact_bytes/2097152),
  expected_last_chunk_bytes:original.artifact_bytes%2097152||2097152,manifest_path:"archive_parts/CHUNKS.json",original_downloads_already_performed:0};
 contract.special_dependency_provenance=dependency;
 contract.proposed_outputs={intake_review_local_file:"original-lower3-intake-review.json",descriptor_files:names,
  output_values_are_future_contract_only:true,carrier_run_job_commit:null,original_archive_git_blob:null,intake_commit:null,intake_report_sha256:null};
 const delta={schema:"p196-original-lower3-custody-case-delta-v1",
  baseline_preparation:input.baselineCommit,baseline_successful_engine:input.engineProvenance,
  new_case:bindings.case,
  controller:{baseline:pin(input.controller),current:pin(controller),patch_semantics:"Offsets against evolving text; forward in listed order, inverse in reverse order.",patches:cp},
  workflow:{baseline:pin(input.workflow),current:pin(workflow),patches:wp},
  hook:{baseline:pin(input.hook),current:pin(input.hook),changed:false,patches:[]},
  request:{baseline:JSON.parse(input.request),current:request},
  all_original_caps_identical:true,new_executable_helpers:0,new_artifact_download_plumbing:false,
  existing_archival_branch_is_serial_only:true,root_activation_pending:true};
 return {original,carrier,controller,workflow,hook:input.hook,request,bindings,contract,delta,
  controllerPatches:cp,workflowPatches:wp,selected};
}

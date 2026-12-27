function buildOfficialArtifactRecovery(i, identify) {
  "use strict";
  const c=i.config, old=i.donor, plan=i.official_plan, mf=i.official_manifest, rows=Object.fromEntries(mf.files.map(r=>[r.path,r]));
  const files={}, derivations={}; const emit=(path,v)=>{const raw=typeof v==="string"?v:JSON.stringify(v,null,2)+"\n";files[path]={raw,pin:identify(raw)};return files[path].pin;};
  const pin=r=>({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});
  const need=(x,s)=>{if(!x)throw new Error(s);};
  function derive(path, replacements) {
    let raw=old[path], operations=[];
    for(const [from,to,count] of replacements){
      need(from!==to&&from.length>0,"Material literal "+path);
      const offsets=[];let at=0;
      while((at=raw.indexOf(from,at))>=0){offsets.push(at);at+=from.length;}
      need(offsets.length===count,"Exact replacement count "+path+" "+from);
      let next="",cursor=0,newOffsets=[];
      for(const pos of offsets){next+=raw.slice(cursor,pos);newOffsets.push(next.length);next+=to;cursor=pos+from.length;}next+=raw.slice(cursor);
      operations.push({from,to,count,forward_offsets:offsets,inverse_offsets:newOffsets});
      raw=next;
    }
    emit(path,raw);
    derivations[path]={schema:"p196-exact-literal-program-derivative-v1",source_path:path,donor_commit:c.donor_commit,donor_prefix:c.donor_prefix,donor:identify(old[path]),current:identify(raw),operation_count:operations.length,substitution_count:operations.reduce((n,r)=>n+r.count,0),operations,subject_executions:0};
    return raw;
  }
  const workspace="/home/runner/work/p196-algorithm/p196-algorithm", packageAbs=workspace+"/"+plan.package;
  const staticRoles={
    original_compile_receipt:"original_compile_evidence/raw_exports/compiler_stage_receipt.raw",
    original_compiled_report:"original_compile_evidence/raw_exports/compiled_only_report.raw",
    original_compile_invocation:"original_compile_evidence/raw_exports/compile_invocation.raw",
    original_source_snapshot:"original_compile_evidence/ProfileFactoredNumericCorrespondence.lean.txt",
    original_compiled_object:"original_compile_evidence/ProfileFactoredNumericCorrespondence.olean",
    original_compile_binding:"actual_compile_binding.json"
  };
  const selectionRows=i.official_role_paths.roles.map(r=>({role:r.role,member:r.path.slice(1),original_absolute_path:r.path,required:false,expected:staticRoles[r.role]?pin(rows[staticRoles[r.role]]):null}));
  const targetBase="/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean/"+plan.module.replaceAll(".","/");
  selectionRows.push({role:"installed_target_source",member:targetBase.slice(1)+".lean",original_absolute_path:targetBase+".lean",required:false,expected:pin(rows["original_compile_evidence/ProfileFactoredNumericCorrespondence.lean.txt"])});
  selectionRows.push({role:"installed_target_object",member:targetBase.slice(1)+".olean",original_absolute_path:targetBase+".olean",required:false,expected:pin(rows["original_compile_evidence/ProfileFactoredNumericCorrespondence.olean"])});
  const extra=[
    ["original_target_source","original_compile_evidence/ProfileFactoredNumericCorrespondence.lean.txt"],
    ["original_target_object","original_compile_evidence/ProfileFactoredNumericCorrespondence.olean"],
    ["original_import_inventory","compile_source/harness/import_inventory.json"],
    ["original_endpoint_plan","compile_source/harness/endpoint_plan.json"],
    ["original_execution_inputs","compile_source/harness/execution_inputs.json"],
    ["original_compile_contract","compile_source/first_compile_contract.json"],
    ["original_hosted_plan","plan.json"],
    ["original_official_workflow","workflow.yml.draft"],
    ["original_official_wrapper","official/run_same_object.py"],
    ["original_official_helper","official/replay_owned_module.py"],
    ["original_expected_protection_shape","expected_official_protection_shape.json"],
    ["original_restoration_requirements","official_restoration_requirements.json"]
  ];
  const evidenceRows={};
  for(const [role,path] of extra){
    const r=path==="plan.json"?i.official_plan_pin:rows[path];need(r,"Exact static row "+path);
    const absolute=role==="original_official_workflow"?workspace+"/"+plan.workflow_path:packageAbs+"/"+path;
    selectionRows.push({role,member:absolute.slice(1),original_absolute_path:absolute,required:true,expected:pin(r)});
    evidenceRows[path]=pin(r);
  }
  need(selectionRows.length===43&&new Set(selectionRows.map(r=>r.member)).size===43,"Exact new selection");
  const N=selectionRows.length, query="import "+plan.module+"\n"+plan.endpoints.map(ep=>"#print axioms "+ep).join("\n")+"\n";
  emit("reference/expected_imported_axiom_source.lean.txt",query);
  const selection={schema:"p196.factored6.same_object_official1.artifact.current_member_selection.v1",original_workspace:workspace,member_name_basis:"Pinned current official upload paths with least common ancestor '/'; exact names only. The original mutable v4 action resolution was not observed. Any archive-layout mismatch fails after durable raw holding; no suffix search or alternative member substitution.",historical_payload_reads_permitted:false,member_count:N,rows:selectionRows};
  const selectionPin=emit("selection.json",selection);
  const executionSchema="p196.factored6.same_object_official1_artifact_custody.execution.v1", marker="FACTORED6_SAME_OBJECT_OFFICIAL1_ARTIFACT_CUSTODY_MANIFEST";
  const status="PASS_FACTORED_REPAIR6_SAME_OBJECT_OFFICIAL1_ARTIFACT_CUSTODY_SOURCE";
  const branch="research/41ada-profile-factored-numeric-correspondence-repair6-same-object-official1-first-artifact-custody";
  const workflowPath=".github/workflows/research-41ada-profile-factored-numeric-correspondence-repair6-same-object-official1-first-artifact-custody.yml";
  const dispatchSchema="p196.factored6.same_object_official1.artifact.root_activation_dispatch.v1";
  const reservationSchema="p196.factored6.same_object_official1.artifact.root_once_reservation.v1";
  derive("collect_custody.py",[
    [c.donor_prefix,c.prefix,1],
    ['ARTIFACT_ID = 17957670566','ARTIFACT_ID = '+c.artifact_id,1],
    ['ORIGINAL_SHA = "22241135f6d0f28ab0e2fca64fe77855f890f0fcfc77e5bc7fc86258dafad667"','ORIGINAL_SHA = "'+c.artifact_sha256+'"',1],
    ['ORIGINAL_BYTES = 913163051','ORIGINAL_BYTES = '+c.artifact_bytes,1],
    ['ORIGINAL_SOURCE = "1d31ac2bf5317daf23e19067d0810ba5138765b1"','ORIGINAL_SOURCE = "'+c.actual_source+'"',1],
    ['ORIGINAL_RUN = 52063130207','ORIGINAL_RUN = '+c.run,1],
    ['ORIGINAL_JOB = 160980553881','ORIGINAL_JOB = '+c.job,1],
    ['p196.factored6.first_artifact_custody.execution.v1',executionSchema,1],
    ['FACTORED6_FIRST_ARTIFACT_CUSTODY_MANIFEST',marker,1],
    ['"factored6-first-artifact-"','"factored6-same-object-official1-first-artifact-"',1],
    ['p196.factored6.artifact.root_activation_dispatch.v1',dispatchSchema,1],
    ['== len(selection["rows"]) == 38','== len(selection["rows"]) == '+N,1],
    ['len({r["member"] for r in selection["rows"]}) == 38','len({r["member"] for r in selection["rows"]}) == '+N,1],
    ['"selected_member_count": 38','"selected_member_count": '+N,1],
    ['p196.factored6.artifact.root_once_reservation.v1',reservationSchema,1]
  ]);
  derive("parse_compact_manifest.js",[
    ['parseFactoredRepair6ArtifactCustodyManifest','parseFactoredRepair6SameObjectOfficial1ArtifactCustodyManifest',1],
    ['p196.factored6.distinct_first_artifact_custody.v1','p196.factored6.same_object_official1.first_artifact_custody.v1',1],
    ['contract.artifact.id === 17957670566','contract.artifact.id === '+c.artifact_id,1],
    ['913163051',String(c.artifact_bytes),3],
    ['22241135f6d0f28ab0e2fca64fe77855f890f0fcfc77e5bc7fc86258dafad667',c.artifact_sha256,1],
    ['selection.member_count === 38 && selection.rows.length === 38','selection.member_count === '+N+' && selection.rows.length === '+N,1],
    ['FACTORED6_FIRST_ARTIFACT_CUSTODY_MANIFEST',marker,2],
    ['p196.factored6.first_artifact_custody.execution.v1',executionSchema,1],
    ['counts.selected_member_open_calls <= 38','counts.selected_member_open_calls <= '+N,1],
    ['counts.blob_posts <= 38','counts.blob_posts <= '+N,1],
    ['counts.blob_readbacks <= 38','counts.blob_readbacks <= '+N,1],
    ['m.member_records.length <= 38','m.member_records.length <= '+N,1],
    ['m.member_records.length === 38 && present + absent === 38','m.member_records.length === '+N+' && present + absent === '+N,1]
  ]);
  derive("workflow.yml",[
    ['Factored repair6 first artifact byte custody only','Factored repair6 same-object official1 first artifact byte custody only',1],
    ['research/41ada-profile-factored-numeric-correspondence-repair6-first-artifact-custody-context-repair',branch,1],
    ['.github/workflows/research-41ada-profile-factored-numeric-correspondence-repair6-first-artifact-custody-context-repair.yml',workflowPath,1],
    ['p196-factored6-first-artifact-custody-17957670566','p196-factored6-same-object-official1-artifact-custody-'+c.artifact_id,1],
    ['reproduction/actual196_profile_factored_numeric_correspondence_41ada/repair6_first_artifact_custody_0001','reproduction/actual196_profile_factored_numeric_correspondence_41ada/repair6_same_object_official1_artifact_custody_0001',2],
    ['factored6-first-artifact-','factored6-same-object-official1-first-artifact-',10],
    ['factored6-raw-custody-17957670566','factored6-official1-raw-custody-'+c.artifact_id,1],
    ['factored6-selected-custody-evidence-','factored6-official1-selected-custody-evidence-',1]
  ]);
  const originalFailure=i.transport_failure;
  const scope={schema:"p196.factored6.same_object_official1.artifact.preparation_scope.v1",status:"INERT_NEW_ARTIFACT_SCOPE_SOURCE_REVIEW_REQUIRED",new_original_artifact:{id:c.artifact_id,name:c.artifact_name,bytes:c.artifact_bytes,sha256:c.artifact_sha256},actual_official_tuple:originalFailure.actual,original_log_scope:{permanently_closed:true,requests:1,raw_bodies:0,headers:0,decoder_invocations:0},closed_previous_artifact:{id:17957670566,acquisition_requests:1,closed:true,actual_recovery_source_commit:"4e71ecb2e66d774729815b4fd9cbc30eee865b99",run_id:52075967121,job_id:161021316370,compact_parser_invocations:1,custody_commit:"da5b8a024962a76171a0d4263147c32f0ceb9d44"},accepted_strict_compile:{commit:"14c8df25d9c60acc55f58cc6e151465569741ca2",source:{bytes:plan.source_bytes,sha256:plan.source_sha256,git_blob:plan.source_git_blob},object:{bytes:plan.object_bytes,sha256:plan.object_sha256,git_blob:plan.object_git_blob},accepted_dependencies:87,total_closure:88,previous_compile_calls:1,recompilation_authorized:false},official_semantic_status:"UNKNOWN_UNTIL_CURRENT_RAW_RECEIPTS_ARE_PRESERVED_AND_INDEPENDENTLY_REVIEWED",provider_success_is_not_proof_acceptance:true,scope_limits:{new_artifact_acquisitions_after_review_and_Root_reservation:1,original_job_log_retries:0,prior_archive_reacquisitions:0,compiler:0,kernel:0,subject:0,solver:0,old_validators:0,ref_writes_by_collector:0},archive_requests_now:0,collector_calls_now:0,parser_calls_now:0,activation_authorized:false,P196:"UNRESOLVED"};
  const scopePin=emit("preparation_scope.json",scope);
  const contract=JSON.parse(old["contract.json"]);
  contract.schema="p196.factored6.same_object_official1.first_artifact_custody.v1";
  contract.package=c.prefix;contract.workflow_path=workflowPath;contract.branch=branch;contract.required_review_status=status;
  contract.scope_commit="a73ede61da4451a033f9d10d32c3edf477ba2f88";contract.preparation_scope_pin=scopePin;
  contract.original={source_commit:c.actual_source,source_tree:c.actual_tree,operations_parent:"c12c5007b9ddd51a91de2197308d43983cae1fe9",run_id:c.run,job_id:c.job,run_attempt:1,branch:plan.branch,workflow_path:plan.workflow_path,event:"push",conclusion:"success"};
  contract.artifact=Object.fromEntries(Object.keys(contract.artifact).map(k=>{need(Object.hasOwn(i.artifact_metadata,k),"Artifact metadata key "+k);return [k,i.artifact_metadata[k]];}));
  contract.closed_log_scope.failure_commit="a73ede61da4451a033f9d10d32c3edf477ba2f88";
  contract.selection=selectionPin;contract.selection_roles=selectionRows.map(r=>r.role);
  contract.bounds.archive_bytes=c.artifact_bytes;contract.bounds.blob_create_limit=N;contract.bounds.blob_readback_limit=N;
  need(2*N+9<=contract.bounds.metadata_request_limit,"Existing metadata budget covers every unique member plus nine fixed requests");
  contract.network.artifact_body_endpoint="/repos/"+c.repo+"/actions/artifacts/"+c.artifact_id+"/zip";
  contract.held_copy.name_prefix="factored6-official1-raw-custody-"+c.artifact_id;
  contract.closed_previous_artifact_scope=scope.closed_previous_artifact;
  contract.original_official_stage={kind:"SAME_OBJECT_OFFICIAL_ONLY",new_target_compilations_planned:0,saved_source:scope.accepted_strict_compile.source,saved_object:scope.accepted_strict_compile.object,accepted_dependencies:87,total_closure:88,ordered_endpoint_names:plan.endpoints,diagnostic_role_count:29,selected_extra_current_members:N-29,official_protected_inputs:2506,official_status:"UNKNOWN_PENDING_CURRENT_RAW_SEMANTIC_REVIEW"};
  const contractPin=emit("contract.json",contract);
  const gates=JSON.parse(old["execution_gate_templates.json"]);
  gates.schema="p196.factored6.same_object_official1.artifact.execution_gate_template.v1";
  gates.activation_dispatch_template.schema=dispatchSchema;
  Object.assign(gates.root_reservation_template,{schema:reservationSchema,artifact_id:c.artifact_id,artifact_sha256:c.artifact_sha256,artifact_bytes:c.artifact_bytes,branch,workflow_path:workflowPath});
  gates.root_must_install_exact_workflow.to=workflowPath;
  emit("execution_gate_templates.json",gates);
  const parserContract=JSON.parse(old["compact_manifest_parser_contract.json"]);
  parserContract.schema="p196.factored6.same_object_official1.artifact.compact_manifest_parser_contract.v1";
  parserContract.function="parseFactoredRepair6SameObjectOfficial1ArtifactCustodyManifest";
  parserContract.source=files["parse_compact_manifest.js"].pin;parserContract.new_protocol=marker;
  parserContract.future_binding_template.contract=contractPin;parserContract.future_binding_template.selection=selectionPin;
  parserContract.previous_template_mismatch_preserved="reference/accepted_donor/compact_manifest_parser_contract.json";
  parserContract.current_external_binding_uses_exact_current_contract=true;
  emit("compact_manifest_parser_contract.json",parserContract);
  const code=files["collect_custody.py"].raw;
  const start=code.indexOf("        expected_review = {\n"),stop=code.indexOf("        need(all(key in review",start);
  need(start>=0&&stop>start,"Exact review-consumer source span");
  const selectors=JSON.parse(old["review_consumer_selectors.json"]);
  selectors.schema="p196.factored6.same_object_official1.artifact.actual_source_review_selectors.v1";
  selectors.collector=files["collect_custody.py"].pin;selectors.exact_source_span=code.slice(start,stop);
  emit("review_consumer_selectors.json",selectors);
  emit("source_only_boundary.json",{schema:"p196.factored6.same_object_official1.artifact.source_only_boundary.v1",status:"NEW_CURRENT_SOURCE_REVIEW_PENDING",current_archive:c.artifact_id,current_original_official_source:c.actual_source,current_original_official_run:c.run,current_original_official_job:c.job,old_original_log_scope_permanently_closed:true,old_original_log_requests:1,old_original_log_raw_bodies:0,old_stdout_decoder_calls:0,prior_artifact_scope_permanently_closed:17957670566,new_archive_requests:0,collector_invocations:0,parser_invocations:0,subject_calls:0,compiler_calls:0,kernel_calls:0,fixture_calls:0,old_validator_replays:0,activation_calls:0,ref_mutations:0,current_recovery_source_commit:null,current_recovery_run_id:null,current_recovery_job_id:null,current_recovery_stdout:null,current_selected_member_manifest:null,mathematical_acceptance:false,full_kernel_acceptance:false,P196:"UNRESOLVED"});
  emit("metadata/selection_source_correspondence.json",{schema:"p196.factored6.same_object_official1.artifact.selection_source_correspondence.v1",source_commit:c.actual_source,operations_commit:"c12c5007b9ddd51a91de2197308d43983cae1fe9",official_plan:i.official_plan_pin,original_fixed_roles:i.official_role_paths.roles,first_rows_exact_role_and_path_projection:true,extra_current_package_members:extra,extra_static_input_pins:evidenceRows,installed_target_paths:[targetBase+".lean",targetBase+".olean"],expected_fresh_axiom_source:files["reference/expected_imported_axiom_source.lean.txt"].pin,role_count:29,total_member_count:N,selected_member_reads:0,whole_archive_reads:0});
  emit("metadata/metadata_request_budget.json",{schema:"p196.factored6.same_object_official1.artifact.request_budget.v1",fixed_preflight_requests:8,held_artifact_seal_requests:1,maximum_selected_rows:N,maximum_distinct_blob_posts:N,maximum_blob_readbacks:N,total_worst_case:2*N+9,current_limit:contract.bounds.metadata_request_limit,unique_content_dedup_can_only_reduce_counts:true,archive_endpoint_requests_separately_bounded:1,archive_redirect_body_requests_separately_bounded:1,source_only:true});
  for(const [path,d] of Object.entries(derivations))emit("derivations/"+path+".json",d);
  return {files,derivations,contract,selection,scope,required_status:status,required_field_names:selectors.consumed_field_names};
}

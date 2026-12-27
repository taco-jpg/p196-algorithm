(function buildConfig(baselineBodies, sourceFiles, sourceTargets, reviewBodies, sourceRows, claim, hash) {
  const json = x => JSON.stringify(x, null, 2) + "\n";
  const old = JSON.parse(baselineBodies["gate_pins.json"]);
  const oldManifest = JSON.parse(baselineBodies["accepted_imports.json"]);
  const srcInputs = JSON.parse(sourceFiles["INPUT_BINDINGS.json"]);
  const admission = JSON.parse(sourceFiles["authority/seven_admission/ROOT_NATIVE_ACCEPTANCE.json"]);
  const rawSeven = srcInputs.accepted_records[47];
  const canonical = value => JSON.stringify(value, function(k,v) { return v && typeof v === "object" && !Array.isArray(v) ? Object.fromEntries(Object.keys(v).sort().map(key=>[key,v[key]])) : v; });
  if (canonical(srcInputs.accepted_records.slice(0,46)) !== canonical(oldManifest.imports.slice(0,46)))
    throw Error("Original46 input rows differ");
  for (const key of ["module","imports","source","object"])
    if (canonical(srcInputs.accepted_records[46][key]) !== canonical(oldManifest.imports[46][key]))
      throw Error("ZeroTail product identity differs: "+key);
  if (srcInputs.accepted_records[46].original_acceptance.commit !== oldManifest.imports[46].original_acceptance.commit)
    throw Error("ZeroTail admission commit differs");
  const row = {...rawSeven,
    source: {...rawSeven.source, git_blob: rawSeven.source.git_blob_sha1, original_mode: rawSeven.source.original_zip_mode},
    object: {...rawSeven.object, git_blob: rawSeven.object.git_blob_sha1}};
  const root = "research/checkpoints/f86-eight18-twelfth-fourteenth-repair-native-20261225";
  const branch = "research/f86-eight18-twelfth-fourteenth-repair-native-20261225";
  const scope = {accepted_inputs:48,new_modules:4,new_endpoints:4,native_stages:12};
  const status = "PASS_EIGHT18_TWELFTH_FOURTEENTH_REPAIR48_SOURCE_CONTROL_REVIEW_INACTIVE";
  const labels = {zero:"TwelfthZero",thirteenth:"Thirteenth",exclusion:"FourteenthExclusion",joint:"FourteenthJoint"};
  const files = {}, targets=[], authorities={}, contracts=[], endpoints=[];
  const imports = s => [...s.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  for (const t of sourceTargets) {
    const review = JSON.parse(reviewBodies[t.name]);
    const sourceFile=t.source.file, auditFile=t.audit.file, label=labels[t.name];
    const source=sourceFiles[sourceFile], audit=sourceFiles[auditFile];
    const sp=hash(source),ap=hash(audit),rp=hash(reviewBodies[t.name]);
    if(sp.sha256!==review.source.sha256||ap.sha256!==review.audit.sha256
      ||review.native_acceptance!==false||review.static_verification.check_count!==1857)
      throw Error("Genuine current source review differs: "+t.name);
    const pub={schema:1,status:"CURRENT_REPAIRED_SOURCE_FULL_TYPES_UNCOMPILED",
      module:t.module,endpoint:t.endpoint,source:{file:sourceFile,...sp},audit:{file:auditFile,...ap},
      original_binders:17,original_premises:14,conclusion_implications:5,
      complete_source_type:review.complete_source_type,complete_literal_audit_type:review.complete_literal_audit_type,
      public_telescope:review.public_telescope};
    const publicFile="source_authorities/"+label+"/PUBLIC_TYPES.json";
    files[publicFile]=json(pub);files["source_authorities/"+label+"/INDEPENDENT_SOURCE_REVIEW.json"]=reviewBodies[t.name];
    files[sourceFile]=source;
    files[auditFile]=audit;
    authorities[t.module]={review_commit:"020145166ecd658765efa40cfcab9c79aef8c172",
      file:"source_authorities/"+label+"/INDEPENDENT_SOURCE_REVIEW.json",bytes:rp.bytes,sha256:rp.sha256,
      candidate_commit:"843d9f45c944cba4fdb0f9b76717e162a21fe8a8",public_file:publicFile,
      public_sha256:hash(files[publicFile]).sha256,check_count:1857,exact_source_scope:{new_modules:1,endpoints:1}};
    const target={module:t.module,source_file:sourceFile,source_sha256:sp.sha256,source_bytes:sp.bytes,
      audit_file:auditFile,audit_sha256:ap.sha256,audit_bytes:ap.bytes,
      source_imports:imports(source),audit_imports:imports(audit),endpoints:[t.endpoint],audit_print_names:{[t.endpoint]:t.endpoint}};
    targets.push(target);
    endpoints.push({module:t.module,endpoint:t.endpoint,original_binders:17,original_premises:14,conclusion_implications:5,
      literal_type:pub.complete_source_type,audit_literal_type:pub.complete_literal_audit_type,public_telescope:pub.public_telescope,
      literal_type_sha256:hash(pub.complete_source_type).sha256,audit_literal_type_sha256:hash(pub.complete_literal_audit_type).sha256});
    contracts.push({label,name:t.name,prefix:"current_repair",review_commit:authorities[t.module].review_commit,module:t.module,
      endpoint:t.endpoint,candidate_commit:authorities[t.module].candidate_commit,review_pin:rp,source:sp,audit:ap,
      source_imports:target.source_imports,audit_imports:target.audit_imports,source_file:sourceFile,audit_file:auditFile,
      review_file:authorities[t.module].file,public_file:publicFile,public_pin:hash(files[publicFile]),review_static_count:1857,
      compile_print_axioms:t.compile_print_axioms,audit_print_axioms:t.audit_print_axioms});
  }
  const authority={status:"ROOT_ACCEPTED_SEVEN_ORIGINAL_PREFIX_RESTORE_ONLY",
    root_acceptance_commit:"8d7ee726bbca1c4dd3ae6cddbdaac75e507106f7",
    root_acceptance_file:"accepted_seven/ROOT_NATIVE_ACCEPTANCE.json",
    root_acceptance_sha256:hash(sourceFiles["authority/seven_admission/ROOT_NATIVE_ACCEPTANCE.json"]).sha256,
    source_control_authorities:admission.source_control_authorities,original_run:admission.original_run,
    original_selected_custody:admission.original_selected_custody,qualifications:admission.qualifications};
  const manifest={...oldManifest,purpose:"Restore48 exact original accepted inputs including Seven; four repaired full-type consumers only",
    accepted_roots:[row.module],imports:[...oldManifest.imports,row],
    authority:{...oldManifest.authority,historical47_authority_unchanged:true,current_extension:"seven_extension_authority"},
    seven_extension_authority:authority};
  const graph=Object.fromEntries(manifest.imports.map(r=>[r.module,r.imports]));
  const targetGraph=Object.fromEntries(targets.map(t=>[t.module,t.source_imports]));
  const fullGraph={...graph,...targetGraph};
  const closure={schema:1,status:"EXACT_ACCEPTED48_PLUS_FOUR_CURRENT_UNCOMPILED_TARGETS",
    accepted_inputs:48,pending_inputs:0,new_modules:4,endpoints:4,native_stages:12,
    total_nodes:Object.keys(fullGraph).length,
    project_edges:Object.values(fullGraph).flat().filter(x=>x.startsWith("P196.")||x.startsWith("P196Research13.")).length,
    standard_edges:Object.values(fullGraph).flat().filter(x=>x==="Std").length,
    accepted_graph:graph,target_graph:targetGraph,graph:fullGraph,
    original47_rows_and_providers_unchanged:true,seven_restore_only:true,
    historical_source_freeze_metadata_preserved:true,current_source_review:"020145166ecd658765efa40cfcab9c79aef8c172"};
  if(closure.total_nodes!==52||closure.project_edges!==88||closure.standard_edges!==5)throw Error("Closure mismatch");
  files["accepted_imports.json"]=json(manifest);
  files["SEVEN_ACCEPTED_COMPONENT.json"]=json({schema:1,status:"GENUINE_ACCEPTED_SEVEN_ORIGINAL_REUSE_ONLY",row,
    raw_source_record:rawSeven,authority,root_acceptance:admission,
    root_acceptance_commit:authority.root_acceptance_commit,source_record_adapter:"SEVEN_PROVIDER_ADAPTER.json"});
  files["SEVEN_PROVIDER_ADAPTER.json"]=json({schema:1,status:"EXPLICIT_RESOLVER_FIELD_PROJECTION_NO_PROVIDER_IDENTITY_CHANGE",
    original_source_record:rawSeven,operative_record:row,
    exact_additions:[{path:"source/git_blob",value:rawSeven.source.git_blob_sha1,from:"source/git_blob_sha1"},
      {path:"source/original_mode",value:rawSeven.source.original_zip_mode,from:"source/original_zip_mode"},
      {path:"object/git_blob",value:rawSeven.object.git_blob_sha1,from:"object/git_blob_sha1"}],
    original47_records_or_providers_changed:false,all_original_seven_fields_preserved:true,
    resolver_unchanged:true,original_zip_mode_distinct_from_saved_git_mode:true,provider_availability:"NOT_PROBED_BY_AUTHOR"});
  files["SEVEN_DEPENDENCY_ADMISSION_RESOLUTION.json"]=json({schema:1,
    status:"EXPLICIT_SEVEN_PREFIX_ADMISSION_FOUR_REPAIRED_TARGETS_STILL_UNCOMPILED",
    current_accepted_row:row,current_target_modules:targets.map(t=>t.module),
    root_acceptance_commit:authority.root_acceptance_commit,historical_source_freeze_labels_unchanged:true,
    native_acceptance_of_new_targets:null,old_proof_reexecution:0,qualification:admission.qualifications});
  files["ACCEPTED48_HANDOFF.json"]=json({schema:1,status:"GENUINE_ACCEPTED48_INPUT_BINDING",
    original47_head:"ffda28338edc3a97118b97b9b44aa9757c2832b5",
    original47_manifest_sha256:hash(baselineBodies["accepted_imports.json"]).sha256,
    accepted48_manifest_sha256:hash(files["accepted_imports.json"]).sha256,
    root_seven_acceptance_commit:authority.root_acceptance_commit,
    original47_records_and_providers_unchanged:true,new_consumers_accepted:false,accepted_inputs:48,
    current_scope:scope,full_source_closure:closure,original_nulls_and_mode_qualifications_preserved:true,
    source_provider_projection:"SEVEN_PROVIDER_ADAPTER.json",old_source_compilations:0,old_replays:0});
  files["SOURCE_INPUT_INTERFACE.json"]=json({schema:1,status:"EXPLICIT_SOURCE_METADATA_AND_OPERATIVE_INTAKE_JOIN",
    original46_records_identical:true,zero_tail_module_source_object_imports_identical:true,
    source_zero_tail_record:srcInputs.accepted_records[46],operative_zero_tail_record:oldManifest.imports[46],
    source_seven_record:rawSeven,operative_seven_record:row,
    qualification:"The source-only packet preserves its historical rich admission record. The actual ffda operative ZeroTail original_acceptance layout also retains native_receipt, stages and historical nulls. Both bind the same737e admission and exact products. The current operative first47 records are copied verbatim from ffda; the source packet remains unchanged.",
    source_packet_unchanged:true,original47_operative_rows_unchanged:true});
  files["EXACT_SOURCE_CLOSURE.json"]=json(closure);
  files["TARGET_CONTRACTS.json"]=json({schema:1,status:"GENUINE_CURRENT_FOUR_SOURCE_APPROVALS_NO_NEW_NATIVE_ADMISSION",targets:contracts});
  files["ENDPOINTS.json"]=json({schema:1,endpoints});
  files["SOURCE_REVIEW_BINDING.json"]=json({schema:1,source_authorities:authorities,ordered_targets:targets.map(t=>t.module),
    historical_source_freeze_labels_unchanged:true,current_new_target_native_acceptance:null,new_accepted_proof_execution:0});
  files["ACTUAL_NATIVE_CLAIM.json"]=json({schema:1,task:claim,scope,
    snapshot_not_live_lease_assertion:true,previous_fence:1,previous_fence_expired_before_activation:true,
    root_reclaimed_fence:2,activation_delegated:false});
  files["CURRENT_REPAIR_BODY_BINDINGS.json"]=json({schema:1,current_prefix:"current_repair/",rows:sourceRows});
  files["CURRENT_REPAIR_GRAFT.json"]=json({schema:1,source_commit:"843d9f45c944cba4fdb0f9b76717e162a21fe8a8",
    source_review_commit:"020145166ecd658765efa40cfcab9c79aef8c172",current_prefix:"current_repair/",
    files:191,packet_tree:null,source_packet_files:176,review_additions:15,
    original_source_and_all_genuine_review_bytes_unchanged:true,source_status:"PASS_UNCOMPILED"});
  files["INDEPENDENT_CONTROL_REVIEW.json"]=json({schema:1,status:"PENDING_INDEPENDENT_CURRENT_CONTROL_REVIEW",
    required_status:status,candidate:null,approved_scope:null,approved_limits:null,
    approved_code_sha256:null,approved_immutable_input_sha256:null,approved_workflow_sha256:null,
    approved_input_handoff_sha256:null,approved_operative_closure:null,
    author_is_not_current_control_reviewer:true,native_acceptance:false});
  return {files,targets,authorities,contracts,endpoints,row,rawSeven,manifest,closure,scope,status,root,branch,old};
})

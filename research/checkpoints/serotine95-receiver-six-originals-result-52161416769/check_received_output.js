function checkReceivedOutput(I) {
 const checks=[]; const C=(id,pass)=>checks.push({id,pass:!!pass});
 const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const pin=v=>({bytes:v.bytes,sha256:v.sha256,git_blob:v.git_blob});
 const leaves=new Map(I.delta.map(x=>[x.path,x.after]));
 const batch=I.batch, result=I.intake.result, prefix=I.plan.output_prefix;
 C("exact_success_intake",I.intake.status==="EXACT_SUCCESS_MARKERS");
 C("single_receiver_log_and_parser",I.original_log_requests===1&&I.original_parser_invocations===1);
 C("batch_schema",batch.schema==="p196-verified-two-original-bundle-batch-v1"&&batch.status==="VERIFIED");
 C("batch_counts",batch.group_count===2&&batch.selected_module_count===6&&batch.full_endpoint_count===8&&batch.selected_member_count===48&&batch.original_stage_receipts===18);
 C("batch_actions",batch.received_original_requests===2&&batch.native_processes===0&&batch.accepted_proof_processes===0&&batch.ref_mutations===0);
 C("batch_groups_literal",eq(batch.groups,result.groups));
 C("batch_module_order",eq(batch.module_order,I.plan.module_order));
 C("exact63_only_additions",I.delta.length===63&&I.delta.every(x=>!x.before&&x.after&&x.path.startsWith(prefix+"/")&&x.after.mode==="100644"));
 C("batch_actual_tree",I.commits[result.final_commit].tree.sha===result.tree);
 let previous=I.intake.terminal_identity.head,totalMembers=0,totalEndpoints=0;
 for(let index=0;index<I.cases.length;index++){
  const c=I.cases[index],g=result.groups[index],d=I.descriptors[index],m=I.metadata[index],id=c.case_id,order=c.providers.map(p=>p.module),core=I.commits[g.data_core_commit],final=I.commits[g.descriptor_origin.commit];
  C(id+"/actual_core_parent",eq(core.parents.map(x=>x.sha),[previous]));
  C(id+"/actual_descriptor_parent",eq(final.parents.map(x=>x.sha),[core.sha])); previous=final.sha;
  C(id+"/descriptor_identity",d.schema==="p196-verified-original-modules-receiving-v2"&&d.status==="VERIFIED"&&d.case_id===id);
  C(id+"/literal_original",eq(d.original,c.original)&&eq(d.original_partition,c.original_partition)&&d.original_source_packet_commit===c.original_source_packet_commit);
  C(id+"/literal_old_context",d.historical_context_provider_count===c.original_old_module_count&&d.dependency_context_sha256===c.dependency_context_sha256&&eq(d.expected_old_objects,c.expected_old_objects));
  C(id+"/literal_acceptance",eq(d.accepted_records,c.providers.map(p=>p.accepted_record)));
  C(id+"/literal_order",eq(d.module_order,order)&&eq(g.module_order,order));
  C(id+"/no_new_keys",Object.keys(d.canonical_keys).length===order.length&&order.every(n=>d.canonical_keys[n]===null));
  C(id+"/actions",d.received_original_requests===1&&d.native_processes===0&&d.accepted_proof_processes===0&&d.ref_mutations===0);
  C(id+"/receiver_identity",d.receiver.head===I.intake.terminal_identity.head&&d.receiver.reviewed_source_commit===I.plan.reviewed_source_commit&&d.receiver.run_id===I.intake.terminal_identity.run_id&&d.receiver.run_attempt===1&&d.receiver.job==="receive");
  C(id+"/carrier_identity",d.carrier.format==="immutable-git-members"&&d.carrier.commit===core.sha&&d.carrier.tree===core.tree.sha);
  C(id+"/case_copy",d.case_origin.commit===core.sha&&d.case_origin.path===c.output_prefix+"/CASE.json"&&eq(pin(d.case_origin),I.prepared_input_pins["cases/"+id+"/CASE.json"]));
  C(id+"/member_stage_counts",d.selected_member_count===c.selected_member_count&&d.original_stage_receipts===3*order.length);
  const custody=m.CUSTODY_AT_VERIFICATION,original=c.original;
  C(id+"/custody_historical_stage",custody.status==="VERIFIED_UNPUBLISHED"&&custody.original_download_requests===1&&custody.original_bytes_verified===true&&custody.selected_members_verified===true);
  C(id+"/custody_original",eq(custody.original,original)&&eq(custody.module_order,order)&&custody.selected_member_count===c.selected_member_count);
  C(id+"/zip_bytes",custody.actual_zip.bytes===original.zip_bytes&&custody.actual_zip.sha256===original.zip_sha256);
  C(id+"/raw_gzip_bytes",custody.actual_tar_gzip.bytes===original.tar_bytes&&custody.actual_tar_gzip.sha256===original.tar_sha256);
  const md=m.ORIGINAL_METADATA;
  C(id+"/artifact_metadata",md.artifact.id===original.artifact_id&&md.artifact.name===original.artifact_name&&md.artifact.size_in_bytes===original.zip_bytes&&md.artifact.digest==="sha256:"+original.zip_sha256&&md.artifact.workflow_run.id===original.run_id&&md.artifact.workflow_run.head_sha===original.head);
  C(id+"/original_run_metadata",md.run.id===original.run_id&&md.run.head_sha===original.head&&md.run.run_attempt===1&&md.run.status==="completed"&&md.run.conclusion===c.original_conclusion);
  C(id+"/original_job_metadata",md.job.id===original.job_id&&md.job.run_id===original.run_id&&md.job.head_sha===original.head&&md.job.status==="completed"&&md.job.conclusion===c.original_conclusion);
  C(id+"/zip_inventory",m.ZIP_INVENTORY.length===1&&m.ZIP_INVENTORY[0].path===original.tar_member&&m.ZIP_INVENTORY[0].bytes===original.tar_bytes);
  C(id+"/tar_inventory_unique",new Set(m.TAR_INVENTORY.map(x=>x.path)).size===m.TAR_INVENTORY.length);
  const val=m.VALIDATION;
  C(id+"/validator_status",val.status==="VERIFIED"&&val.selected_member_count===c.selected_member_count&&val.original_stage_receipts===3*order.length&&val.native_processes===0&&val.accepted_proof_processes===0);
  C(id+"/validator_same_context",val.historical_context_provider_count===c.original_old_module_count&&eq(val.original_partition,c.original_partition)&&eq(val.module_order,order)&&eq(val.providers,d.providers));
  const wanted=new Map();
  for(const [role,path]of Object.entries(c.shared_member_paths))wanted.set(role,path);
  for(const p of c.providers){
   const out=d.providers[p.module]; totalEndpoints+=p.endpoints.length;
   C(id+"/"+p.module+"/provider",out&&eq(out.imports,p.imports)&&out.acceptance_kind===p.acceptance_kind&&eq(out.accepted_key,p.accepted_key));
   C(id+"/"+p.module+"/source",out.source.bytes===p.source.bytes&&out.source.sha256===p.source.sha256);
   C(id+"/"+p.module+"/object",out.object.bytes===p.object.bytes&&out.object.sha256===p.object.sha256);
   C(id+"/"+p.module+"/complete_full_types",eq(d.full_public_types[p.module],p.full_type));
   for(const [role,path]of Object.entries(p.member_paths))wanted.set(p.module+"/"+role,path);
   for(const role of ["source","audit","object"]){const got=d.carrier.members[p.module+"/"+role],expected=p[role];C(id+"/"+p.module+"/"+role+"_carrier_pin",got.bytes===expected.bytes&&got.sha256===expected.sha256&&(!expected.git_blob||got.git_blob===expected.git_blob));}
  }
  C(id+"/exact_carrier_key_set",eq(Object.keys(d.carrier.members).sort(),[...wanted.keys()].sort()));
  for(const [role,origin]of Object.entries(d.carrier.members)){
   const leaf=leaves.get(origin.path),member=wanted.get(role),inventory=m.TAR_INVENTORY.filter(x=>x.path===member);
   C(id+"/"+role+"/origin",origin.commit===core.sha&&origin.original_member===member&&origin.path===c.output_prefix+"/members/"+member);
   C(id+"/"+role+"/tree_leaf",leaf&&leaf.type==="blob"&&leaf.mode==="100644"&&leaf.sha===origin.git_blob&&leaf.size===origin.bytes);
   C(id+"/"+role+"/validator_full_pin",eq(pin(origin),val.selected_members[member]));
   C(id+"/"+role+"/original_inventory",inventory.length===1&&inventory[0].type==="regular"&&inventory[0].bytes===origin.bytes);
   totalMembers++;
  }
  C(id+"/case_actual_leaf",leaves.get(d.case_origin.path)?.sha===d.case_origin.git_blob&&leaves.get(d.case_origin.path)?.size===d.case_origin.bytes);
  C(id+"/descriptor_actual_leaf",leaves.get(g.descriptor_origin.path)?.sha===g.descriptor_origin.git_blob&&leaves.get(g.descriptor_origin.path)?.size===g.descriptor_origin.bytes);
 }
 C("batch_parent",eq(I.commits[result.final_commit].parents.map(x=>x.sha),[previous]));
 C("exact48_members8_full_endpoints",totalMembers===48&&totalEndpoints===8);
 C("batch_leaf",leaves.get(result.batch_origin.path)?.sha===result.batch_origin.git_blob&&leaves.get(result.batch_origin.path)?.size===result.batch_origin.bytes);
 return {schema:"p196-root95-receiver6-output-adoption-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,final_output_commit:result.final_commit,final_output_tree:result.tree,original_log_capture:I.original_log_capture,group_origins:result.groups,batch_origin:result.batch_origin,original_bundles_closed_once:checks.every(x=>x.pass),receiver_log_requests:I.original_log_requests,receiver_initial_parser_invocations:I.original_parser_invocations,producing_terminal_or_parser_reacquisitions:0,proof_replays:0,new_theorem_acceptances:0,p196:"UNDECIDED",qualification:"Adopts exact portable custody of six already accepted original source/object pairs. Root read full descriptors and ten new ordinary metadata files, and checked all63 actual leaves. Receiver validated all48 member byte streams; Root did not reacquire original bundles or read opaque object payloads."};
}

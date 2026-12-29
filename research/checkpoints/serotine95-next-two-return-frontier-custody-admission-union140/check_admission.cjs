"use strict";
function stable(x){return Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;}
function equal(a,b){return JSON.stringify(stable(a))===JSON.stringify(stable(b));}
function check(input,H){
 const checks=[];const C=(id,ok)=>{checks.push({id,ok:!!ok});};
 const f=input.files,j=k=>JSON.parse(f[k]),d=j("descriptor"),b=j("batch"),c=j("case"),old=j("base_union"),native=j("native_result");
 for(const r of input.references){const p=H(f[r.key]);C("whole:"+r.key,p.bytes===r.bytes&&p.sha256===r.sha256&&p.git_blob===r.git_blob&&!r.path.endsWith(".olean"));}
 C("descriptor_schema",d.schema==="p196-verified-original-modules-receiving-v2"&&d.status==="VERIFIED");
 C("batch_schema",b.schema==="p196-verified-one-original-next-two-return-frontier-bundle-batch-v1"&&b.status==="VERIFIED");
 C("current_counts",d.module_order.length===2&&d.selected_member_count===17&&d.original_stage_receipts===6&&d.historical_context_provider_count===138&&b.full_endpoint_count===3);
 C("native_result_full_acceptance",native.transcript_valid===true&&native.full_cohort_native_acceptance===true&&native.accepted_module_count===2&&native.accepted_endpoint_count===3&&native.native_stage_count===6&&native.checks_failed===0);
 C("accepted_records_literal",equal(d.accepted_records,native.accepted)&&equal(d.accepted_records,c.original_accepted_records));
 C("order_and_partition",equal(d.module_order,c.original_partition.accepted)&&equal(d.original_partition,c.original_partition)&&equal(b.module_order,d.module_order)&&d.original_partition.failed.length===0&&d.original_partition.unattempted.length===0&&d.original_partition.incomplete_unaccepted.length===0);
 C("native_identity",d.original.run_id===52415921890&&d.original.job_id===162139352668&&d.original.run_attempt===1&&d.original.head==="7f27361d57a6f8cad0c08f052a739d0d474af96f"&&equal(d.original,c.original));
 C("receiver_identity",d.receiver.run_id===52421854270&&d.receiver.run_attempt===1&&d.receiver.head==="59bf0e945ff8551879525092c24407964290cb2c"&&d.receiver.reviewed_source_commit==="ee0e3ae54affaad16999e7042afcc192d054c4d8");
 C("no_new_native_or_refs",d.native_processes===0&&d.accepted_proof_processes===0&&d.ref_mutations===0&&b.native_processes===0&&b.ref_mutations===0);
 C("one_archive_only",d.received_original_requests===1&&b.received_original_requests===1);
 C("historical_selected138",old.provider_count===138&&old.providers.length===138&&old.order.length===138);
 C("old_objects_literal",equal(d.expected_old_objects,c.expected_old_objects)&&equal(d.expected_old_objects,native.complete_expected_old_objects));
 const context=j("dependency_context"),bindings=j("artifact_bindings"),identity=j("run_identity"),validation=j("administrative/VALIDATION.json"),custody=j("administrative/CUSTODY_AT_VERIFICATION.json");
 C("context_complete_pin",H(f.dependency_context).sha256===d.dependency_context_sha256&&d.dependency_context_sha256===c.dependency_context_sha256);
 C("context_current_identity",context.head===d.original.head&&context.provider_union_count===138&&context.old_module_count===138&&Object.keys(context.dependencies).length===138);
 const expectedDeps=Object.fromEntries(old.providers.map(p=>[p.module,{source:{bytes:p.source.bytes,sha256:p.source.sha256},object:{bytes:p.object.bytes,sha256:p.object.sha256}}]));
 const actualDeps=Object.fromEntries(Object.entries(context.dependencies).map(([m,p])=>[m,{source:p.source,object:p.object}]));
 C("complete138_source_object_pairs",equal(expectedDeps,actualDeps));
 C("run_identity",identity.source_commit===d.original.head&&Number(identity.github_run_id)===d.original.run_id&&Number(identity.github_run_attempt)===1&&identity.full_cohort_acceptance_present===true);
 C("artifact_binding_head",bindings.head===d.original.head);
 C("validation_corresponds",validation.status==="VERIFIED"&&equal(validation.providers,d.providers)&&validation.selected_member_count===17&&validation.original_stage_receipts===6);
 C("custody_verified_once",custody.original_download_requests===1&&custody.original_bytes_verified===true&&custody.selected_members_verified===true&&custody.selected_member_count===17);
 C("zip_original_hash",custody.actual_zip.bytes===d.original.zip_bytes&&custody.actual_zip.sha256===d.original.zip_sha256);
 C("tar_original_hash",custody.actual_tar_gzip.bytes===d.original.tar_bytes&&custody.actual_tar_gzip.sha256===d.original.tar_sha256);
 C("two_opaque_leaves_only",input.git.opaque_members.length===2&&input.git.opaque_body_reads===0);
 C("actual_tree_diffs",input.git.diffs.core.length===23&&input.git.diffs.descriptor.length===1&&input.git.diffs.batch.length===1&&Object.values(input.git.diffs).flat().every(x=>x.before===null&&x.path.startsWith(input.git.output_prefix+"/")));
 C("actual_chain",input.git.commits[0].parents.length===1&&input.git.commits[0].parents[0].sha===d.receiver.head&&input.git.commits[1].parents.length===1&&input.git.commits[1].parents[0].sha===input.git.commits[0].sha&&input.git.commits[2].parents.length===1&&input.git.commits[2].parents[0].sha===input.git.commits[1].sha);
 for(const [role,origin] of Object.entries(d.carrier.members)){
  const leaf=input.git.leaves.find(x=>x.role===role)?.leaf;
  C("actual_member:"+role,leaf&&leaf.type==="blob"&&leaf.mode==="100644"&&leaf.sha===origin.git_blob&&leaf.size===origin.bytes);
  C("validator_member:"+role,equal(validation.selected_members[origin.original_member],{bytes:origin.bytes,git_blob:origin.git_blob,sha256:origin.sha256}));
  if(!role.endsWith("/object"))C("member_text:"+role,equal(H(f[role]),{bytes:origin.bytes,sha256:origin.sha256,git_blob:origin.git_blob}));
 }
 let endpoints=0;
 for(let n=0;n<c.providers.length;n++){
  const p=c.providers[n],m=p.module,dp=d.providers[m],record=native.accepted[n];endpoints+=p.endpoints.length;
  C("provider_index:"+m,d.module_order[n]===m&&record.module===m&&equal(record,p.accepted_record));
  C("provider_identity:"+m,equal(dp.source,{bytes:p.source.bytes,sha256:p.source.sha256})&&equal(dp.object,p.object)&&equal(dp.imports,p.imports)&&dp.accepted_key===null);
  C("complete_type_inventory:"+m,equal(d.full_public_types[m],p.full_type));
  C("source_full_pin:"+m,equal(H(f[m+"/source"]),p.source));
  C("audit_full_pin:"+m,equal(H(f[m+"/audit"]),p.audit));
  C("accepted_record_file:"+m,equal(j(m+"/accepted_record"),record));
  C("object_matches_native:"+m,d.carrier.members[m+"/object"].bytes===record.object.bytes&&d.carrier.members[m+"/object"].sha256===record.object.sha256);
  C("all_imports_exact:"+m,equal([...f[m+"/source"].matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),p.imports));
  for(const endpoint of p.endpoints){
   const raw=p.full_type.raw_public_types[endpoint];
   C("complete_interface:"+endpoint,typeof raw==="string"&&raw===p.full_type.raw_expanded_types[endpoint]&&raw.trim()===p.full_type.full_public_types[endpoint]&&raw.trim()===p.full_type.full_expanded_types[endpoint]&&f[m+"/source"].includes(raw)&&f[m+"/audit"].includes(raw));
   C("callers:"+endpoint,p.full_type.argument_order[endpoint].length===p.full_type.explicit_argument_counts[endpoint]);
  }
  for(let k=0;k<3;k++){
   const kind=["compile","replay","audit"][k],stage=j(m+"/"+kind+"_receipt"),saved=p.saved_stage_records[k];
   C("original_stage_literal:"+m+":"+kind,equal(stage,saved));
   C("stage_pass:"+m+":"+kind,stage.status==="PASS"&&stage.kind===kind&&stage.module===m&&stage.returncode===0&&stage.failure===null&&!stage.warning_seen&&!stage.timed_out&&!stage.interrupted);
   C("stage_hash:"+m+":"+kind,H(f[m+"/"+kind+"_receipt"]).sha256===record.stage_receipts[k].sha256);
   C("same_object_after:"+m+":"+kind,equal(stage.object_hashes_after[m],record.object));
   if(kind!=="compile")C("same_object_before:"+m+":"+kind,equal(stage.object_hashes_before[m],record.object));
   C("same_context:"+m+":"+kind,stage.dependency_context_sha256===d.dependency_context_sha256);
  }
 }
 C("all_three_endpoints",endpoints===3);
 C("no_canonical_key_promotion",Object.values(d.canonical_keys).every(x=>x===null)&&native.accepted.every(x=>x.canonical_replay_key===null&&x.canonical_verifier_invoked===false));
 const failed=checks.filter(x=>!x.ok);
 return {schema:"p196-next2-current-receiving-admission-checks-v1",status:failed.length?"FAIL":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,original_requests:0,archive_requests:0,native_processes:0,old_proof_replays:0,old_transcript_parser_invocations:0,opaque_body_reads:0,qualification:"Current ordinary-source custody and identity checks. Existing native acceptance is consumed from its saved result; no mathematical proof is replayed."};
}
module.exports={check};

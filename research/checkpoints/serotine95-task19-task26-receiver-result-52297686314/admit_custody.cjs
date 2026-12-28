"use strict";
function admitCustody(input,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass});
 function ordered(x){if(Array.isArray(x))return x.map(ordered);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,ordered(x[k])]));return x;}
 const eq=(a,b)=>JSON.stringify(ordered(a))===JSON.stringify(ordered(b));
 const {descriptor:d,batch:b,caseData:c,validation:v,custody:u,metadata:m,terminal:t,nativeResult:n,commits,memberLeaves,publicationDeltas}=input;
 add("receiver terminal accepted",t.checks_failed===0&&t.checks_passed===18&&t.status==="RECEIVER_TERMINAL_VALID_PUBLISHED_OUTPUT_PENDING_ADMISSION");
 add("exact data parent",eq(commits.data.parents.map(x=>x.sha),[t.activation])&&commits.data.sha===t.data.commit&&commits.data.tree.sha===t.data.tree);
 add("exact descriptor parent",eq(commits.descriptor.parents.map(x=>x.sha),[t.data.commit])&&commits.descriptor.sha===t.group.descriptor_origin.commit);
 add("exact batch parent",eq(commits.batch.parents.map(x=>x.sha),[commits.descriptor.sha])&&commits.batch.sha===t.final.final_commit&&commits.batch.tree.sha===t.final.tree);
 add("descriptor schema status",d.schema==="p196-verified-original-modules-receiving-v2"&&d.status==="VERIFIED");
 add("batch schema status",b.schema==="p196-verified-one-original-task19-task26-bundle-batch-v1"&&b.status==="VERIFIED");
 add("same original identity",eq(d.original,c.original)&&eq(u.original,c.original));
 add("same original failed partition",eq(d.original_partition,n.partition)&&eq(v.original_partition,n.partition));
 add("only two accepted modules",eq(d.module_order,n.verified_accepted_modules)&&eq(b.module_order,d.module_order)&&eq(v.module_order,d.module_order)&&Object.keys(d.providers).length===2);
 add("batch group is terminal group",eq(b.groups,t.final.groups)&&b.groups.length===1);
 add("all accepted records retained",eq(d.accepted_records,n.accepted));
 add("full historical124 context",d.historical_context_provider_count===124&&v.historical_context_provider_count===124&&eq(d.expected_old_objects,n.complete_expected_old_objects));
 add("exact receiver activation",d.receiver.head===t.activation&&d.receiver.run_id===t.receiver_run&&d.receiver.run_attempt===1&&d.receiver.job==="receive"&&d.receiver.reviewed_source_commit==="04b0d6cd9dc2746272772bcf128c976ad66ed8b6");
 for(const[label,row]of [["descriptor",d],["batch",b]]){add(label+" explicit transfer counts",row.received_original_requests===1&&row.receiver_archive_requests===1&&row.prior_archive_tool_requests===1&&row.combined_archive_transfers===2);add(label+" no mathematical execution",row.native_processes===0&&row.accepted_proof_processes===0&&row.ref_mutations===0);}
 add("closed prior acquisition retained",eq(d.prior_archive_tool_acquisition,c.prior_archive_tool_acquisition)&&eq(b.prior_archive_tool_acquisition,c.prior_archive_tool_acquisition));
 add("same exception origin",eq(d.transport_exception_origin,b.transport_exception_origin)&&d.transport_exception_origin.commit==="04b0d6cd9dc2746272772bcf128c976ad66ed8b6"&&d.transport_exception_origin.sha256===c.transport_exception_sha256);
 add("verified raw archive and selected members",u.original_download_requests===1&&u.prior_archive_tool_requests===1&&u.original_bytes_verified===true&&u.selected_members_verified===true&&u.selected_member_count===17);
 add("actual outer ZIP identity",u.actual_zip.bytes===c.original.zip_bytes&&u.actual_zip.sha256===c.original.zip_sha256);
 add("actual inner archive identity",u.actual_tar_gzip.bytes===c.original.tar_bytes&&u.actual_tar_gzip.sha256===c.original.tar_sha256);
 add("original live artifact metadata",m.artifact.id===c.original.artifact_id&&m.artifact.size_in_bytes===c.original.zip_bytes&&m.artifact.digest==="sha256:"+c.original.zip_sha256&&m.artifact.expired===false);
 add("original live run metadata",m.run.id===c.original.run_id&&m.run.head_sha===c.original.head&&m.run.run_attempt===1&&m.run.conclusion===c.original_conclusion);
 add("original live job metadata",m.job.id===c.original.job_id&&m.job.run_id===c.original.run_id&&m.job.conclusion===c.original_conclusion);

 add("same immutable carrier",d.carrier.format==="immutable-git-members"&&d.carrier.commit===commits.data.sha&&d.carrier.tree===commits.data.tree.sha);
 add("seventeen exact selected member origins",Object.keys(d.carrier.members).length===17&&memberLeaves.length===17&&d.selected_member_count===17&&b.selected_member_count===17&&v.selected_member_count===17);
 add("six original PASS receipts",d.original_stage_receipts===6&&b.original_stage_receipts===6&&v.original_stage_receipts===6);
 for(const provider of c.providers){const module=provider.module,got=d.providers[module],auth=n.accepted_authority.find(x=>x.module===module);
  add(module+" object",eq(got.object,provider.object)&&eq(got.object,auth.object));
  add(module+" source",eq(got.source,{bytes:provider.source.bytes,sha256:provider.source.sha256}));
  add(module+" imports",eq(got.imports,provider.imports));
  add(module+" unchanged full type inventory",eq(d.full_public_types[module],auth.full_type_inventory));
  add(module+" standalone acceptance only",got.accepted_key===null&&d.canonical_keys[module]===null&&got.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT");
 }
 add("validator providers identical",eq(v.providers,d.providers));
 for(const[role,origin]of Object.entries(d.carrier.members)){const leaf=memberLeaves.find(x=>x.role===role),actual=v.selected_members[origin.original_member];add("actual member custody "+role,!!leaf&&leaf.path===origin.path&&leaf.bytes===origin.bytes&&leaf.git_blob===origin.git_blob&&eq(actual,{bytes:origin.bytes,sha256:origin.sha256,git_blob:origin.git_blob}));}
 for(const[key,count]of [["data",23],["descriptor",1],["batch",1]])add("exact additive publication "+key,publicationDeltas[key].length===count&&publicationDeltas[key].every(x=>!x.before&&x.path.startsWith(input.output_prefix+"/")));
 add("Task42 never promoted",!Object.keys(d.providers).some(x=>x.endsWith("OneFiveThirteenNineReturnFrontier")));
 add("native status remains undecided",d.original196_status==="UNDECIDED");
 const failed=checks.filter(x=>!x.pass).length;
 return{schema:"p196-task19-task26-portable-custody-admission-v1",status:failed?"REJECTED":"PORTABLE_CUSTODY_ADMITTED",checks,checks_passed:checks.length-failed,checks_failed:failed,descriptor_origin:t.group.descriptor_origin,batch_origin:t.final.batch_origin,data_commit:commits.data.sha,output_subtree:input.output_subtree,accepted_module_count:2,accepted_endpoint_count:6,original_stage_receipts:6,selected_member_count:17,previous_selected_count:124,next_selected_available_count:failed?124:126,previous_lane_portable_count:125,current_lane_portable_count:failed?125:127,task33_remains_outside_selected126:true,current_native_selection_activated:false,new_theorems_claimed_by_receiving:0,original_receiver_log_requests:1,receiver_terminal_parser_invocations:1,prior_archive_tool_requests:1,receiver_archive_requests:1,combined_archive_transfers:2,original_native_log_latch:"CLOSED1",original_native_parser_latch:"CLOSED1",new_native_processes:0,accepted_proof_replays:0,opaque_body_reads_by_root:0,original196_status:"UNDECIDED"};
}
module.exports={admitCustody};

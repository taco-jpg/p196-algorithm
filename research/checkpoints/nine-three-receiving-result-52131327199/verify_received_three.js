function verifyReceivedThree(I,H){
 const checks=[],C=(name,pass)=>checks.push({name,pass:pass===true});
 const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
 const eq=(a,b)=>canon(a)===canon(b), J=s=>JSON.parse(s), O="research/checkpoints/serotine134-received-three-originals-52115152059";
 const d=J(I.descriptor),p=J(I.plan),e=J(I.expectedPlan),b=J(I.binding),c=J(I.custody),v=J(I.validation),om=J(I.originalMetadata),m=I.marker,id=I.identity;
 C("successful_exact_receiver_run",I.run.id===id.run_id&&I.run.head_sha===id.head&&I.run.run_attempt===1&&I.run.status==="completed"&&I.run.conclusion==="success"&&I.job.id===id.job_id&&I.job.run_id===id.run_id&&I.job.conclusion==="success");
 C("closed_single_receiver_marker",m.status==="CLOSED_VERIFIED_PUBLISHED"&&m.original_requests===1&&m.native_processes===0&&m.ref_mutations===0);
 C("source_ancestry_core_descriptor_final",I.core.parents.length===1&&I.core.parents[0].sha===id.head&&I.descriptorActual.parents.length===1&&I.descriptorActual.parents[0].sha===I.core.sha&&I.final.parents.length===1&&I.final.parents[0].sha===I.descriptorActual.sha);
 C("marker_actual_publication_identities",m.data_core===I.core.sha&&m.descriptor_origin.commit===I.descriptorActual.sha&&m.final_commit===I.final.sha&&m.tree===I.final.tree.sha);
 for(const [name,text,pin]of[["descriptor",I.descriptor,m.descriptor_origin],["ready_plan",I.plan,m.plan_origin],["bound_restorer",I.restorer,m.restorer_origin]])C("complete_"+name+"_pin",eq(H(text),{bytes:pin.bytes,sha256:pin.sha256,git_blob:pin.git_blob}));
 for(const[k,n]of[["core",29],["descriptor",1],["binding",3]])C("exact_"+k+"_output_delta",I.deltas[k].length===n&&I.deltas[k].every(x=>!x.before&&x.after&&x.path.startsWith(O+"/")));
 C("exact_three_original_modules",e.providers.length===3&&eq(d.module_order,e.providers.map(x=>x.module))&&eq(c.module_order,d.module_order)&&eq(v.module_order,d.module_order));
 C("original_partition_preserved",eq(d.original_partition,e.original_partition)&&eq(v.original_partition,e.original_partition)&&eq(d.module_order,e.original_partition.accepted));
 C("only_original_three_original_records",eq(d.accepted_records,e.providers.map(x=>x.accepted_record)));
 C("same_original_identity",eq(d.original,e.original)&&eq(c.original,e.original));
 C("original_metadata_identifies_old_run",om.run.id===e.original.run_id&&om.run.head_sha===e.original.head&&om.run.run_attempt===e.original.run_attempt&&om.job.id===e.original.job_id&&om.job.run_id===e.original.run_id&&om.artifact.id===e.original.artifact_id);
 C("original_zip_and_raw_tar_pins",c.actual_zip.bytes===e.original.zip_bytes&&c.actual_zip.sha256===e.original.zip_sha256&&c.actual_tar_gzip.bytes===e.original.tar_bytes&&c.actual_tar_gzip.sha256===e.original.tar_sha256);
 C("single_archive_verified_custody",c.original_download_requests===1&&c.original_bytes_verified===true&&c.selected_members_verified===true&&c.selected_member_count===24);
 C("no_native_or_proof_replay_or_ref",c.native_processes===0&&c.accepted_proof_replays===0&&c.ref_mutations===0&&d.native_processes===0&&d.accepted_proof_processes===0&&d.ref_mutations===0&&d.received_original_requests===1);
 C("descriptor_exact_receiver_identity",d.receiver.head===id.head&&d.receiver.run_id===id.run_id&&d.receiver.run_attempt===1&&d.receiver.job===I.job.name);
 C("descriptor_verified_scope",d.schema==="p196-verified-original-modules-receiving-v1"&&d.status==="VERIFIED"&&d.selected_member_count===24&&d.original_stage_receipts===9&&d.original196_status==="UNDECIDED");
 C("no_canonical_keys_created",eq(Object.keys(d.canonical_keys).sort(),[...d.module_order].sort())&&Object.values(d.canonical_keys).every(x=>x===null)&&e.providers.every(x=>x.accepted_key===null));
 C("base91_union_and_context_preserved",eq(d.base_union_pin,e.base_union_pin)&&d.dependency_context_sha256===e.dependency_context_sha256&&d.original_source_packet_commit===e.original_source_packet_commit&&eq(d.original_terminal,e.original_terminal_pin));
 C("exact_24_distinct_origins",Object.keys(d.carrier.members).length===24&&new Set(Object.values(d.carrier.members).map(x=>x.path)).size===24&&d.carrier.commit===I.core.sha&&d.carrier.tree===I.core.tree.sha&&d.carrier.format==="immutable-git-members");
 for(const [role,origin]of Object.entries(d.carrier.members)){
  const tree=I.memberBindings.find(x=>x.role===role);
  C("actual_member_"+role,origin.commit===I.core.sha&&origin.path===O+"/members/"+origin.original_member&&tree?.actual?.leaf?.sha===origin.git_blob&&tree.actual.leaf.size===origin.bytes&&eq(tree.origin,origin)&&eq(v.selected_members[origin.original_member],{bytes:origin.bytes,sha256:origin.sha256,git_blob:origin.git_blob}));
 }
 C("three_opaque_objects_only",Object.values(d.carrier.members).filter(x=>x.original_member.endsWith(".olean")).length===3);
 C("validation_base91_to94",v.status==="VERIFIED"&&v.base_provider_count===91&&v.result_provider_count===94&&v.original_stage_receipts===9&&v.selected_member_count===24&&eq(v.providers,d.providers));
 const want=J(I.expectedPlan);want.status="VERIFIED_RECEIVED_MEMBERS";want.carrier=d.carrier;want.descriptor_origin=m.descriptor_origin;
 want.shared_members=Object.fromEntries(Object.entries(want.shared_member_paths).map(([role])=>[role,d.carrier.members[role]]));
 for(const provider of want.providers)provider.members=Object.fromEntries(Object.keys(provider.member_paths).map(role=>[role,d.carrier.members[provider.module+"/"+role]]));
 want.qualification="Verified original three-module Git custody. This installer plan performs no original acquisition or accepted proof replay.";
 C("ready_plan_exact_prescribed_binding",eq(p,want));
 C("ready94_source_object188",p.provider_count_before===91&&p.extra_provider_count===3&&p.provider_count_after===94&&p.source_object_files_before===182&&p.source_object_files_added===6&&p.source_object_files_after===188);
 C("binding_schema_and_inverse_claim",b.schema==="p196-received-git3-plan-pin-binding-v1"&&b.status==="EXACT_ONE_LITERAL_BINDING"&&b.inverse_equal===true&&b.all_other_program_bytes_unchanged===true);
 C("all_four_complete_binding_pins",eq(b.prepared_source,H(I.preparedRestorer))&&eq(b.bound_source,H(I.restorer))&&eq(b.prepared_plan,H(I.expectedPlan))&&eq(b.bound_plan,H(I.plan)));
 const before="PLAN_PIN = "+JSON.stringify(H(I.expectedPlan)),after="PLAN_PIN = "+JSON.stringify(H(I.plan));
 C("binding_pin_literals_exact",b.before===before&&b.after===after&&I.preparedRestorer.split(before+"\n").length===2&&I.restorer.split(after+"\n").length===2);
 C("restorer_forward_one_literal",I.preparedRestorer.replace(before+"\n",after+"\n")===I.restorer);
 C("restorer_inverse_one_literal",I.restorer.replace(after+"\n",before+"\n")===I.preparedRestorer);
 C("binding_descriptor_origin",eq(b.descriptor_origin,m.descriptor_origin));
 const failed=checks.filter(x=>!x.pass);
 return{schema:"p196-root95-received-three-actual-binding-v1",status:failed.length?"FAIL":"PASS_VERIFIED_ORIGINAL_GIT_CUSTODY",checks,checks_passed:checks.length-failed.length,checks_failed:failed.length,blockers:failed.map(x=>x.name),identity:id,actual_data_core:I.core.sha,actual_descriptor:I.descriptorActual.sha,actual_received_final:I.final.sha,original_download_requests:1,root_archive_requests:0,root_opaque_object_reads:0,new_native_processes:0,old_proof_replays:0,new_mathematical_credit:0,original196_status:"UNDECIDED",qualification:"Actual publication ancestry, complete ordinary control bodies,24 immutable Git member identities and the exact PLAN_PIN-only installer change are bound to the sole successful receiver. Previously verified proofs are reused; no new theorem is claimed."};
}

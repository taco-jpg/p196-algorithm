function reviewFive95ReadyData(I,H){
 const checks=[],add=(name,passed)=>checks.push({name,passed:!!passed});
 function stable(x){return x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";}
 const eq=(a,b)=>stable(a)===stable(b),pin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]),pair=x=>({bytes:x.bytes,sha256:x.sha256});
 const D=JSON.parse(I.descriptor.body),C=JSON.parse(I.case.body),U=JSON.parse(I.union94.body),N=JSON.parse(I.union95.body),P=JSON.parse(I.plan.body),module=C.providers[0].module;
 add("actual_descriptor_full_pin",pin(H(I.descriptor.body),I.descriptor.origin));
 add("descriptor_actual_path_leaf",I.descriptor.binding.entry.sha===I.descriptor.origin.git_blob&&I.descriptor.binding.entry.size===I.descriptor.origin.bytes);
 add("descriptor_actual_single_parent",I.descriptor.metadata.parents.length===1&&I.descriptor.metadata.parents[0].sha===I.carrier_metadata.sha);
 add("carrier_actual_identity",D.carrier.commit===I.carrier_metadata.sha&&D.carrier.tree===I.carrier_metadata.tree.sha);
 add("reviewed_receiver_source",D.receiver.reviewed_source_commit==="92b631b115190544f79873c93784caa0ca68be52");
 add("only_received174",eq(D.module_order,[module])&&module==="P196.Actual196NongrowthAdjacency.TenSeventeenFourIncomingProfile");
 add("exact_v2_schema_status",D.schema==="p196-verified-original-modules-receiving-v2"&&D.status==="VERIFIED");
 add("original_run_and_partition",eq(D.original,C.original)&&eq(D.original_partition,C.original_partition)&&D.original_source_packet_commit===C.original_source_packet_commit);
 add("exact_original_CASE_pin",pin(H(I.case.body),D.case_origin)&&eq(D.case_origin,P.case_origin));
 add("original94_case_scope",C.original_old_module_count===94&&C.original_scope.old_module_count===94&&C.original_scope.provider_union_count===94&&C.original_scope.targets.length===6);
 add("original_only_first_target_accepted",eq(C.original_partition.accepted,[module])&&C.original_scope.targets[0].module===module&&C.full_cohort_acceptance_present===false);
 add("received_once_with_no_proof_or_ref",D.received_original_requests===1&&D.native_processes===0&&D.accepted_proof_processes===0&&D.ref_mutations===0);
 add("no_synthetic_canonical_keys",eq(D.canonical_keys,{[module]:null}));
 add("literal_complete_accepted_types",eq(D.full_public_types,Object.fromEntries(C.providers.map(r=>[r.module,r.full_type]))));
 add("literal_complete_accepted_records",eq(D.accepted_records,C.providers.map(r=>r.accepted_record)));
 add("10_members_and3_stages",D.selected_member_count===10&&Object.keys(D.carrier.members).length===10&&D.original_stage_receipts===3);
 add("plan_original_authority",eq(P.original,D.original)&&eq(P.original_partition,D.original_partition)&&P.original_source_packet_commit===D.original_source_packet_commit);
 add("plan_actual_descriptor_authority",eq(P.descriptor_origin,I.descriptor.origin)&&eq(P.carrier,D.carrier)&&eq(P.receiver_identity,D.receiver));
 add("ready_plan_schema_status",P.schema==="p196-five-received-git1-restoration-plan-v1"&&P.status==="VERIFIED_RECEIVED_MEMBERS");
 add("exact94_plus1_plan",P.provider_count_before===94&&P.provider_count_after===95&&P.extra_provider_count===1&&P.source_object_files_before===188&&P.source_object_files_added===2&&P.source_object_files_after===190);
 add("fixed_transport_caps",eq(P.limits,{max_object_bytes:4194304,max_metadata_bytes:1048576,max_total_bytes:8388608}));
 const assignment=I.installer.match(/^PLAN_PIN = (.+)$/m),pinned=assignment?JSON.parse(assignment[1]):null;
 add("installer_exact_PLAN_PIN",!!assignment&&eq(pinned,H(I.plan.body)));
 add("installer_only_PLAN_PIN_changed",!!assignment&&I.installer.replace(assignment[0],"PLAN_PIN = None")===I.installer_template);
 add("literal_original_validator",I.validator===I.validator_original);
 add("original_union94_pinned",pin(P.base_union_pin,H(I.union94.body)));
 add("case_and_validator_pinned",pin(P.case_pin,H(I.case.body))&&pin(P.validator_pin,H(I.validator)));
 const ctx=JSON.parse(I.member_texts.dependency_context),accepted=JSON.parse(I.member_texts[module+"/accepted_record"]);
 add("actual_original_context_hash",H(I.member_texts.dependency_context).sha256===C.dependency_context_sha256);
 add("original94_membership",eq(Object.keys(ctx.dependencies).sort(),U.order.slice().sort())&&U.order.length===94);
 add("original94_context_header",ctx.old_module_count===94&&ctx.provider_union_count===94&&ctx.source_object_files===188&&ctx.provider_union_sha256===H(I.union94.body).sha256);
 for(const row of U.providers)for(const role of ["source","object"])add("original94_exact_pair:"+row.module+"/"+role,eq(ctx.dependencies[row.module][role],pair(row[role])));
 add("new95_retains94_rows",eq(N.providers.slice(0,94),U.providers)&&eq(N.order.slice(0,94),U.order));
 add("new95_appends_only174",N.provider_count===95&&N.source_object_files===190&&N.order.length===95&&N.order[94]===module&&new Set(N.order).size===95);
 const added=N.providers[94],provided=D.providers[module],expected=C.providers[0];
 add("new174_authority_matches_accepted",eq(pair(added.source),provided.source)&&eq(pair(added.object),provided.object)&&eq(added.imports,provided.imports)&&added.accepted_key===null&&added.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT");
 add("new174_actual_member_origins",["source","object"].every(role=>["commit","path","bytes","sha256","git_blob"].every(k=>added[role][k]===D.carrier.members[module+"/"+role][k])));
 add("accepted_record_is_exact",eq(accepted,expected.accepted_record));
 add("accepted_record_no_new_acceptance_claim",accepted.status==="STANDALONE_ACCEPTED_MODULE"&&accepted.canonical_replay_key===null&&accepted.trace===null&&accepted.old_module_builds===0&&accepted.old_module_replays===0);
 const sources=Object.fromEntries(C.original_scope.targets.map(t=>[t.module,t.source_sha256]));
 for(const kind of ["compile","replay","audit"]){
  const text=I.member_texts[module+"/"+kind+"_receipt"],stage=JSON.parse(text),receipt=accepted.stage_receipts.find(r=>r.name==="01-"+kind);
  add("stage_exact_receipt_hash:"+kind,receipt?.status==="PASS"&&H(text).sha256===receipt.sha256);
  add("stage_original_PASS:"+kind,stage.kind===kind&&stage.module===module&&stage.status==="PASS"&&stage.returncode===0&&stage.failure===null&&stage.warning_seen===false&&stage.interrupted===false&&stage.timed_out===false);
  add("stage_original_full_source_map:"+kind,eq(stage.source_hashes_before,sources)&&eq(stage.source_hashes_after,sources));
  add("stage_original_context:"+kind,stage.dependency_context_sha256===C.dependency_context_sha256);
  add("stage_same_object_binding:"+kind,eq(stage.object_hashes_after[module],expected.object)&&(kind==="compile"?stage.object_hashes_before[module]===null:eq(stage.object_hashes_before,stage.object_hashes_after)));
 }
 let total=H(I.descriptor.body).bytes;
 for(const [role,origin]of Object.entries(D.carrier.members)){
  total+=origin.bytes;const evidence=I.member_bindings[role];
  add("actual_member_leaf:"+role,evidence.entry.mode==="100644"&&evidence.entry.type==="blob"&&evidence.entry.sha===origin.git_blob&&evidence.entry.size===origin.bytes);
  add("actual_member_origin:"+role,origin.commit===I.carrier_metadata.sha&&origin.path===C.output_prefix+"/members/"+origin.original_member);
  if(role.endsWith("/object"))add("opaque_member_metadata_only",evidence.body_read===false&&origin.bytes===2548208&&origin.sha256==="3cbce585d9760d3a522d2a90d8648d54100be93c1d27d81702521961ec54e767");
  else add("ordinary_member_full_hash:"+role,pin(H(I.member_texts[role]),origin));
 }
 add("aggregate_cap_covers_exact_group",total<=P.limits.max_total_bytes);
 const failures=checks.filter(x=>!x.passed);
 return {schema:"p196-five95-independent-received174-data-review-v1",status:failures.length?"FAILED":"ACTUAL_RECEIVED_DATA_PASS_RUNTIME_CONTROL_SEPARATE",checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,failures,native_execution:false,original_requests:0,opaque_body_reads:0,current_runtime_approval:false};
}

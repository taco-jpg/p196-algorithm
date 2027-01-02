function buildObservationSixRenderer(I){
 let r=I.base;
 function replace(a,b){if(!r.includes(a))throw Error("Renderer match missing: "+a.slice(0,70));r=r.replace(a,b);}
 replace("function renderObservationNineAuthority(","function renderObservationSixContinuationAuthority(");
 replace("original196-prebadge-observation-cache-and-remaining-nine-current11-artifact-only-",I.stem+"-");
 replace('catalog.sources.length===9&&providers.count===11&&providers.accepted_pairs.length===6&&providers.compiled_proof_providers.length===5','catalog.sources.length===6&&providers.count===14&&providers.required_union===14&&providers.unused_providers===0&&providers.accepted_pairs.length===6&&providers.compiled_proof_providers.length===8');
 replace("Observation nine-source/eleven-copy cardinality differs","Observation six-source/fourteen-copy cardinality differs");
 const oldOrder=r.split("\n").find(x=>x.startsWith(" const ordered="));
 replace(oldOrder," const ordered="+JSON.stringify(I.catalog.sources.map(t=>t.source_identity.git_blob))+";");
 const srLine=r.split("\n").find(x=>x.startsWith(" ensure(eq(sr,"));
 replace(srLine," ensure(eq(sr,"+JSON.stringify(I.sourceReview)+')&&eq(sr.selected_source_ids,ordered),"Exact closed repaired Part03 and unchanged-five source reviews are required");');
 const policyBlock=String.raw` const policy=m.zero_entry_continuation_policy;
 ensure(eq(identityOf(JSON.stringify(policy,null,2)+"\n"),m.zero_entry_continuation_policy_identity),"Exact complete continuation policy bytes differ");
 ensure(eq(m.unentered_original_admissions,ordered.slice(1))&&policy.schema==="P196_OBSERVATION_STACK_REPAIR_FIVE_ZERO_ENTRY_POLICY_V1"&&m.prior_source_current_disposition==="ONE_FRESH_OBSERVATION_REPAIR_AND_FIVE_ORIGINAL_ZERO_ENTRY_CONTINUATIONS_CURRENT14_NO_REPLAY","Only the exact five held original first continuations are authorized");
 ensure(policy.original_run_id==="53289231420"&&policy.original_job_id===165029610100&&policy.original_head==="c43b092c34bf1503655bd602b5e5d11b527b65b3"&&eq(policy.original_terminal_statuses.map(r=>r.status),["PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS","PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS","PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS","COMPILE_OR_INLINE_AUDIT_REJECTED","UNENTERED_BLOCKED","UNENTERED_BLOCKED","UNENTERED_BLOCKED","UNENTERED_BLOCKED","UNENTERED_BLOCKED"])&&policy.original_admission_accepted===true&&policy.original_admission_failure===null,"Original three-PASS/one-stack-rejected/five-blocked disposition differs");
 ensure(policy.source_contracts.length===5&&eq(policy.source_contracts.map(c=>c.source.git_blob),ordered.slice(1))&&eq(policy.current_source_catalog,m.source_catalog)&&eq(policy.current_copy_base,m.provider_catalog)&&policy.current_context_count===14&&policy.maximum_continuation_claims_per_source===1&&policy.maximum_total_compiler_entries_per_source===1&&policy.recursive_continuation===false&&policy.old_run_retry===false&&policy.old_global_file_overwrites===0,"Exact original-source continuation policy differs");
 ensure(String(run.id)!==policy.original_run_id&&run.head_sha!==policy.original_head&&eq(m.source_selection.continued_target_indices,[2,3,4,5,6])&&eq(m.source_selection.fresh_target_indices,[1]),"Current continuation must be a distinct first-entry run");
 ensure(ordered.every(source=>!m.excluded_prior_source_ids.includes(source))&&["36a6d71bc5b83742319422d6bd15477a94f296ff","b4f36826cdb37d3b13c28c3e3d8c0b4b56934af6","196942d7e5039321c1b00cdd3105b292d8b4b915","cddd907dc1982ad2c5556136a6f52c22d66882cc"].every(source=>m.excluded_prior_source_ids.includes(source)),"Accepted caches and consumed stack-failed source stay excluded");
 ensure(eq(catalog.audit_vector,[1,0,0,0,0,9])&&eq(catalog.imported_full_type_vector,[1,4,4,4,4,19])&&eq(catalog.sources.map(t=>t.diagnostics.length),[82,32,32,32,32,12])&&eq(catalog.selected_target_dependencies,policy.current_same_run_edges)&&catalog.selected_target_dependencies.length===5&&catalog.actual_selected_required_union===14,"Exact copied union, selected edges and full drivers differ");
 ensure(m.global_continuation_entry_prefix===policy.continuation_entry_prefix&&m.global_source_entry_prefix===policy.global_entry_prefix,"Exact separate global and first-continuation routes required");
`;
 replace(" const sr=m.review_evidence.source_review;",policyBlock+" const sr=m.review_evidence.source_review;");
 const plans=I.catalog.sources.map((t,i)=>t.imports.map(module=>{
  const j=I.catalog.sources.slice(0,i).findIndex(q=>q.module===module);
  if(j>=0){const p=I.catalog.sources[j];return {kind:"PLANNED_EARLIER_FRESH_TARGET",module,source:p.source_identity,target_index:j+1,ordered_audits:p.exact_ordered_audit_names,verification_scope:p.verification_scope,required_status:"REQUIRE_FULL_PASS",object_resolution:"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"};}
  const p=[...I.providers.accepted_pairs,...I.providers.compiled_proof_providers].find(p=>p.module===module);
  if(!p)throw Error("Missing copied parent");return {kind:"COPIED_EXACT_PROVIDER",module,source:p.source,object:p.object};
 }));
 replace(" const files=catalog.sources.map((t,i)=>{"," const expectedPlans="+JSON.stringify(plans)+";\n const files=catalog.sources.map((t,i)=>{");
 replace('  const path=m.global_source_entry_prefix+"/"+t.source_identity.git_blob+".json";',
 '  ensure(eq(plan,expectedPlans[i]),"Complete exact current dependency plan differs");\n  const continued=i>0;\n  const path=(continued?m.global_continuation_entry_prefix:m.global_source_entry_prefix)+"/"+t.source_identity.git_blob+".json";');
 const held=String.raw`  let keys=expectedKeys.slice();
  if(continued){
   const contract=policy.source_contracts[i-1];
   ensure(t.entry_kind==="ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION"&&t.native_entries_at_preparation===0&&t.original_catalog_sequence===i+4&&eq(t.source_identity,contract.source)&&eq(plan,contract.current_dependency_plan)&&contract.original_target_index===i+4&&contract.current_target_index===i+1&&contract.original_status==="UNENTERED_BLOCKED"&&contract.original_native_entries===0&&contract.original_entry===null&&contract.current_parent_is_continued===(i>1),"Exact old-five/current-five held source and SAME-run parent plan differ");
   Object.assign(binding,{schema:policy.current_binding_schema,status:"ROOT_CREATE_ONLY_ZERO_ENTRY_CONTINUATION_RESERVED_FOR_THIS_RUN_ATTEMPT",maximum_total_selected_source_native_entries:1,original_run_authority:{run_id:policy.original_run_id,run_attempt:1,head:policy.original_head,job_id:policy.original_job_id,binding_path:contract.original_global_path,binding_identity:contract.original_binding_identity,binding_commit:contract.original_binding_commit,binding_schema:policy.original_binding_schema,summary_record:contract.original_summary_record,evidence:policy.pins,original_native_entries:0,status:contract.original_status},recursive_continuation:false,original_global_entry_path:contract.original_global_path,continuation_entry_path:path});
   keys=keys.concat(["maximum_total_selected_source_native_entries","original_run_authority","recursive_continuation","original_global_entry_path","continuation_entry_path"]);
  }else{
   ensure(i===0&&t.entry_kind==="FRESH_ORIGINAL"&&t.native_entries_at_preparation===0&&t.original_catalog_sequence===null,"Only the exact repaired Part03 is a fresh original");
  }
`;
 replace("  ensure(eq(Object.keys(binding).sort(),expectedKeys.slice().sort())",held+"  ensure(eq(Object.keys(binding).sort(),keys.sort())");
 replace('input.original_successes.length===9,"Exactly nine supported original create-file successes required"','input.original_successes.length===6,"Exactly six supported original create-file successes required"');
 r=r.replaceAll("FFBA_ROOT_OBSERVATION_CACHE_REMAINING_NINE11_FIRST_ENTRY_ADMISSIONS_V1",I.admissionSchema);
 replace("head:run.head_sha,manifest:mid,entries};","head:run.head_sha,manifest:mid,zero_entry_adoption:policy.pins.adoption,entries};");
 replace('["schema","repository","run_id","run_attempt","head","manifest","entries"].sort())','["schema","repository","run_id","run_attempt","head","manifest","zero_entry_adoption","entries"].sort())');
 replace("Exact current seven-field admission required","Exact current eight-field admission required");
 return r;
}
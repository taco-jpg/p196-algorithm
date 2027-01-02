function buildRenderer(base,D,P){
 let s=base;const operations=[];
 const rep=(a,b)=>{let at=s.indexOf(a);if(at<0||s.indexOf(a,at+a.length)>=0)throw Error("Renderer anchor not unique: "+a.slice(0,120));operations.push({start_utf16:at,before:a,after:b});s=s.slice(0,at)+b+s.slice(at+a.length);};
 const line=(needle,b)=>{const ls=s.split("\n").filter(x=>x.includes(needle));if(ls.length!==1)throw Error("Renderer line: "+needle);rep(ls[0],b);};
 rep("renderGapBadKeyedCurrent24Authority","renderKeyedParentTransferCurrent24Authority");
 rep("original196-gap-bad-repair-attachment-continuation-current24-artifact-only-",D.scope.stem+"-");
 line('catalog.sources.length===4',` ensure(catalog.sources.length===2&&providers.count===24&&providers.required_union===24&&providers.unused_providers===0&&providers.accepted_pairs.length===12&&providers.compiled_proof_providers.length===12&&providers.native_inline_providers.length===0&&providers.donors.length===0,"Two-target/twenty-four-copy cardinality differs");`);
 line('const ordered=',` const ordered=${JSON.stringify(D.scope.sourceIDs)};`);
 line('ensure(eq(m.unentered_original_admissions',` ensure(eq(m.unentered_original_admissions,[ordered[0]])&&policy.schema===${JSON.stringify(P.schema)}&&m.prior_source_current_disposition==="ONE_HELD_FIRST_CONTINUATION_ONE_FRESH_KEYED_PARENT_CURRENT24","Only the exact b87 first continuation is authorized");`);
 line('policy.original_run_id==="53272308018"',` ensure(policy.original_run_id===${JSON.stringify(P.original_run_id)}&&policy.original_job_id===${P.original_job_id}&&policy.original_head===${JSON.stringify(P.original_head)}&&eq(policy.original_terminal_statuses,${JSON.stringify(P.original_terminal_statuses)})&&eq(policy.original_invocation_vector,${JSON.stringify(P.original_invocation_vector)})&&eq(policy.original_binding_field_counts,[31,31,36,31])&&policy.original_admission_accepted===true&&policy.original_admission_failure===null,"Original PASS/rejected/blocked/blocked disposition differs");`);
 rep('[ordered[2]]','[ordered[0]]');
 rep('eq(m.source_selection.continued_target_indices,[3])&&eq(m.source_selection.fresh_target_indices,[1,2,4])','eq(m.source_selection.continued_target_indices,[1])&&eq(m.source_selection.fresh_target_indices,[2])');
 line('Consumed originals and accepted Safe remain excluded',` ensure(ordered.every(source=>!m.excluded_prior_source_ids.includes(source))&&["8caeee1750a4a215143583713f785010618b5e02","8cc71805ad7009bd698a8f78d9960bd8eceff325","08a08efcb18dd68cc75d03d783bac603433e2f53","f66276ad5134aef8292251d85c426f079b8e161d","ee5198cc2dae7b14bb2b6075bf717bf83cae8238","b832173d2245d747840f2706c2589c1295170d18"].every(source=>m.excluded_prior_source_ids.includes(source)),"Consumed originals, accepted copies and already-held b832 remain excluded");`);
 line('ensure(eq(catalog.audit_vector',` ensure(eq(catalog.audit_vector,[5,3])&&eq(catalog.full_imported_type_vector,[6,4])&&eq(catalog.sources.map(t=>t.diagnostics.lines.length),[0,0])&&eq(catalog.selected_target_dependencies,policy.current_same_run_edges)&&catalog.selected_target_dependencies.length===1&&catalog.actual_selected_required_union===24,"Exact copied union, selected edge and public driver scope differ");`);
 const peers=D.catalog.sources.map(t=>t.source_review.peer||t.source_review);
 line('ensure(sr.status===',` ensure(sr.status==="CLOSED_DISTINCT_SOURCE_REVIEWS"&&eq(sr.peers,${JSON.stringify(peers)})&&eq(sr.selected_source_ids,ordered),"Exact closed source-peer sequence required");`);
 const all=new Map([...D.providers.accepted_pairs,...D.providers.compiled_proof_providers].map(p=>[p.module,p]));
 const sel=new Map(D.catalog.sources.map((t,i)=>[t.module,[i+1,t]]));
 const plans=D.catalog.sources.map((t,i)=>t.imports.filter(m=>m.startsWith("P196.")).map(module=>{
   if(all.has(module)){const p=all.get(module);return{kind:"COPIED_EXACT_PROVIDER",module,source:p.source,object:p.object};}
   const [target_index,p]=sel.get(module);if(target_index>=i+1)throw Error("Not topological");
   return {kind:"PLANNED_EARLIER_FRESH_TARGET",module,source:p.source_identity,target_index,ordered_audits:p.exact_ordered_audit_names,verification_scope:p.verification_scope,required_status:"REQUIRE_FULL_PASS",object_resolution:"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"};
 }));
 line('const expectedPlans=',` const expectedPlans=${JSON.stringify(plans)};`);
 rep('const continued=i===2;','const continued=i===0;');
 line('Unchanged old4/current3 held source',`   ensure(t.entry_kind==="ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION"&&t.native_entries_at_preparation===0&&t.original_catalog_sequence===4&&eq(t.source_identity,contract.source)&&eq(plan,contract.current_dependency_plan)&&contract.original_target_index===4&&contract.current_target_index===1&&contract.original_status==="UNENTERED_BLOCKED"&&contract.original_native_entries===0&&contract.original_entry===null&&contract.current_parent_is_continued===false,"Unchanged old4/current1 held source or exact copied Bad parent differs");`);
 line('Only exact Gap Bad and keyed subjects',`   ensure(i===1&&t.entry_kind==="FRESH_ORIGINAL_FIRST_COMPILATION"&&t.native_entries_at_preparation===0&&t.original_catalog_sequence===null,"Only the exact aecf attachment is a fresh original");`);
 rep('input.original_successes.length===4,"Exactly four supported original create-file successes required"','input.original_successes.length===2,"Exactly two supported original create-file successes required"');
 const oldSchema="FFBA_ROOT_GAP_BAD_REPAIR_ATTACHMENT_CURRENT24_ADMISSIONS_V1";
 while(s.includes(oldSchema)){const at=s.indexOf(oldSchema);operations.push({start_utf16:at,before:oldSchema,after:D.scope.admission_schema});s=s.slice(0,at)+D.scope.admission_schema+s.slice(at+oldSchema.length);}
 rep("policy.old_global_file_overwrites===false","policy.old_global_file_overwrites===0");
 return {text:s,operations};
}

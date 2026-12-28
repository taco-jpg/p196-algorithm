function reviewContextSuccessor(input,H) {
 const checks=[];const ck=(name,pass)=>checks.push({name,pass:!!pass});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const {before,after,oldRecords,newRecords,api,priorApi,inverse,evidence,sourceIndex,nativeScope,importText}=input;
 ck("before_pin",eq(H.pin(before.text),before.pin));
 ck("after_pin",eq(H.pin(after.text),after.pin));
 ck("inverse_before_full",inverse.before_source===before.text&&eq(inverse.before,before.pin));
 ck("inverse_after_full",inverse.after_source===after.text&&eq(inverse.after,after.pin));
 ck("one_whole_edit_region",inverse.operations.length===1);
 let forward=before.text,reverse=after.text;
 for(const o of inverse.operations){
   ck("whole_region_exact_at_offset",forward.slice(o.char_offset,o.char_offset+o.before.length)===o.before);
   ck("whole_region_utf8_offset",H.utf8(forward.slice(0,o.char_offset)).length===o.byte_offset);
   forward=forward.slice(0,o.char_offset)+o.after+forward.slice(o.char_offset+o.before.length);
 }
 for(const o of [...inverse.operations].reverse()){
   ck("reverse_region_exact_at_offset",reverse.slice(o.char_offset,o.char_offset+o.after.length)===o.after);
   reverse=reverse.slice(0,o.char_offset)+o.before+reverse.slice(o.char_offset+o.after.length);
 }
 ck("whole_forward_inverse",forward===after.text);
 ck("whole_reverse_inverse",reverse===before.text);
 ck("old_nine_declarations",oldRecords.length===9);
 ck("current_fourteen_declarations",newRecords.length===14);
 for(const old of oldRecords){
   const current=newRecords.find(x=>x.name===old.name);
   ck("old_declaration_retained:"+old.name,!!current);
   if(!current)continue;
   ck("type_exact:"+old.name,current.type===old.type);
   ck("separator_exact:"+old.name,current.separator===old.separator);
   ck("visibility_exact:"+old.name,current.visibility===old.visibility);
   ck((old.name==="columns_to_profile"?"proof_changed:":"full_exact:")+old.name,
     old.name==="columns_to_profile"?current.body!==old.body:current.full===old.full);
 }
 const additions=newRecords.filter(x=>!oldRecords.some(o=>o.name===x.name));
 ck("exact_five_private_helpers",additions.map(x=>x.name).join(",")==="column_carry_bound,digit_three,digit_twelve,selected_value_bound,chain_lower"&&additions.every(x=>x.visibility==="private"));
 const oldPublic=oldRecords.find(x=>x.name==="columns_to_profile");
 const newPublic=newRecords.find(x=>x.name==="columns_to_profile");
 let projected=oldPublic.full;
 ck("five_internal_proof_edits",inverse.internal_public_proof_edits.length===5);
 for(const [i,e]of inverse.internal_public_proof_edits.entries()){
   ck("internal_unique:"+i,projected.split(e.before).length===2);
   projected=projected.replace(e.before,e.after);
 }
 ck("complete_public_proof_projection",projected===newPublic.full);
 ck("public_proof_no_ambient_omega",!/\bomega\b/.test(newPublic.body));
 for(const name of ["chain_gate","one_input_gate","six_input_gate"]){
   ck("finite_gate_untouched:"+name,oldRecords.find(x=>x.name===name).full===newRecords.find(x=>x.name===name).full);
 }
 const controlLines=t=>t.split("\n").filter(l=>/^(import |set_option |#print axioms )/.test(l));
 ck("imports_options_prints_exact",eq(controlLines(before.text),controlLines(after.text)));
 ck("algebra_six_audits",after.text.split("\n").filter(l=>l.startsWith("#print axioms ")).length===6);
 ck("no_unchecked_escape",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(after.text));
 const whole=new Map(api.whole_sources.map(w=>[w.module,w]));
 ck("twelve_distinct_whole_sources",whole.size===12);
 for(const w of whole.values())ck("whole_pin:"+w.module,eq(H.pin(w.source_text),w.pin));
 for(const row of [...api.own,...api.called]){
   const w=whole.get(row.module),s=row.span,n=row.module+"."+row.name;
   ck("source_exists:"+n,!!w);if(!w)continue;
   ck("source_pin:"+n,eq(row.source,w.pin));
   ck("source_path:"+n,row.source_file===w.path);
   ck("full_span:"+n,w.source_text.slice(s.char_start,s.char_end)===row.full);
   ck("utf8_start:"+n,H.utf8(w.source_text.slice(0,s.char_start)).length===s.byte_start);
   ck("utf8_end:"+n,H.utf8(w.source_text.slice(0,s.char_end)).length===s.byte_end);
   ck("type_body_join:"+n,row.type+row.separator+row.body===row.full);
   for(const k of ["full","type","body"])ck(k+"_pin:"+n,eq(H.pin(row[k]),row[k+"_pin"]));
 }
 ck("called_records_unchanged",eq(api.called,priorApi.called));
 ck("audit_records_unchanged",eq(api.prints,priorApi.prints));
 ck("actual_records_unchanged",eq(api.own.filter(x=>x.module.endsWith("Actual")),priorApi.own.filter(x=>x.module.endsWith("Actual"))));
 for(const old of priorApi.whole_sources)if(!old.module.endsWith("FifthAlgebra"))
   ck("unchanged_whole:"+old.module,eq(whole.get(old.module),old));
 ck("api_counts_exact",api.own.length===36&&api.called.length===21&&api.prints.length===9&&eq(api.counts,{own:36,called:21,whole_sources:12,prints:9}));
 for(const p of api.prints)ck("print_has_complete_decl:"+p.selector,api.own.some(r=>r.module===p.module&&r.qualified_name===p.selector));
 ck("observed_failed_source",eq(evidence.source,before.pin));
 ck("observed_wall_limit",evidence.returncode===-9&&evidence.termination==="WALL_LIMIT");
 ck("observed_exact_elapsed",evidence.elapsed_seconds===1200.0354897940051);
 ck("observed_empty_logs",evidence.stdout.bytes===0&&evidence.stderr.bytes===0);
 ck("observed_no_audits_no_object",evidence.printed_axioms.length===0&&evidence.object===null&&!evidence.adoptable_object);
 ck("observed_single_invocation",evidence.compiler_invocations===1);
 ck("same_process_limits",eq(evidence.limits,nativeScope.limits)&&nativeScope.limits.wall_seconds_per_source===1200&&nativeScope.limits.address_space_bytes===6442450944&&nativeScope.limits.threads===1);
 ck("same_scope",nativeScope.subject_count===2&&nativeScope.retained_originals===82&&nativeScope.total_modules===84&&nativeScope.print_count===9);
 ck("retained_inventory_exact",eq(H.pin(importText),nativeScope.retained_imports));
 ck("source_index_subjects_match",eq(nativeScope.subjects,sourceIndex.subjects));
 for(const s of nativeScope.subjects){
   const w=whole.get(s.module);ck("subject_whole_binding:"+s.module,eq(s.pin,w.pin));
   ck("subject_print_binding:"+s.module,eq(s.prints,api.prints.filter(p=>p.module===s.module)));
   for(const im of s.imports||[])if(whole.has(im.module))ck("direct_import_pin:"+s.module+"/"+im.module,eq(im.pin,whole.get(im.module).pin));
 }
 ck("current_algebra_pin",eq(nativeScope.subjects[0].pin,after.pin));
 ck("actual_never_invoked",nativeScope.subjects[1].status==="BLOCKED_FIRST_INVOCATION_NOT_ENTERED");
 ck("no_cause_or_declaration_attribution",nativeScope.current_observation.underlying_workload_cause==="UNAVAILABLE"&&nativeScope.current_observation.declaration_attribution==="UNAVAILABLE");
 ck("owner_retained",nativeScope.owner==="/root/runtime_setup"&&nativeScope.no_author_native===true&&nativeScope.accepted_sources_restore_only===true);
 ck("no_query_or_predicate_replay",nativeScope.no_query_or_predicate_replay===true&&inverse.author_native_invocations===0);
 return {schema:"six-one-context-successor-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length,checks,
   scope:"Source, exact interface, inverse and retained-outcome comparison only; no Lean, predicate, graph or query invocation.",
   no_native_invocation:true,no_predicate_or_query_replay:true};
}

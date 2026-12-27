function reviewPersistentPrefixRepair(inputs,H){
 const q=JSON.parse(inputs['review_request.json'].raw),d=JSON.parse(inputs['exact_delta.json'].raw),failure=JSON.parse(inputs['Root_failure_verification.json'].raw);
 const old=inputs['original_source.lean'].raw,cur=inputs['current_source.lean'].raw,dfa=inputs['accepted/Agent107DFA.lean'].raw;
 const checks=[],eq=(id,a,b)=>checks.push({id,pass:JSON.stringify(a)===JSON.stringify(b),expected:b,observed:a});
 for(const[path,x]of Object.entries(inputs))eq('identity/'+path,H.pinText(x.raw),x.pin);
 eq('current_source_request',q.source,inputs['current_source.lean'].pin);
 eq('old_source_request',q.original_source,inputs['original_source.lean'].pin);
 eq('delta_original_pin',d.original,inputs['original_source.lean'].pin);
 eq('delta_repaired_pin',d.repaired,inputs['current_source.lean'].pin);
 eq('delta_count',d.edits.length,2);
 let forward=old;const positions=[];
 for(let n=0;n<d.edits.length;n++){
   const edit=d.edits[n],occurrences=forward.split(edit.before).length-1,offset=forward.indexOf(edit.before);
   eq('edit/'+n+'/unique_before',occurrences,1);
   eq('edit/'+n+'/recorded_count',edit.occurrences,1);
   eq('edit/'+n+'/recorded_offset',offset,edit.offset);
   positions.push({site:edit.site,offset,occurrences});
   forward=forward.replace(edit.before,edit.after);
 }
 eq('exact_forward_bytes',forward,cur);
 let inverse=cur;
 for(let n=d.edits.length-1;n>=0;n--){
   eq('inverse/'+n+'/unique_after',inverse.split(d.edits[n].after).length-1,1);
   inverse=inverse.replace(d.edits[n].after,d.edits[n].before);
 }
 eq('exact_inverse_bytes',inverse,old);
 const decls=text=>{
   const matches=[...text.matchAll(/^(?:private )?(?:def|theorem|structure) [A-Za-z0-9_]+/gm)];
   return matches.map((m,n)=>{
     const block=text.slice(m.index,n+1<matches.length?matches[n+1].index:text.length);
     let head=block.indexOf(':=');const where=block.indexOf(' where');
     if(where>=0&&(head<0||where<head))head=where+6;
     if(head<0)head=block.search(/^\s+\|/m);
     return {name:m[0],header:block.slice(0,head<0?block.length:head),block};
   });
 };
 const oldD=decls(old),newD=decls(cur);
 eq('declaration_count',newD.length,23);
 eq('declaration_names',newD.map(x=>x.name),oldD.map(x=>x.name));
 for(let n=0;n<newD.length;n++)eq('declaration_header/'+newD[n].name,newD[n].header,oldD[n]?.header);
 const oldDefs=oldD.filter(x=>/^(?:private )?(?:def|structure) /.test(x.name)),newDefs=newD.filter(x=>/^(?:private )?(?:def|structure) /.test(x.name));
 eq('definitions_count',newDefs.length,10);
 for(let n=0;n<newDefs.length;n++)eq('definition_unchanged/'+newDefs[n].name,newDefs[n].block,oldDefs[n]?.block);
 const imports=x=>x.split('\n').filter(y=>y.startsWith('import '));
 eq('imports_unchanged',imports(cur),imports(old));
 eq('direct_Core_import',imports(cur),['import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core']);
 const prints=x=>x.split('\n').filter(y=>y.startsWith('#print axioms '));
 eq('ordered_prints_unchanged',prints(cur),prints(old));
 eq('ordered_print_count',prints(cur).length,5);
 eq('qualified_endpoint_order',prints(cur).map(x=>'Agent104.DFASafety.NativeRefinements.PersistentPrefixRegister0001.'+x.slice('#print axioms '.length)),q.ordered_endpoints);
 eq('start_definition_supplier',dfa.includes('def start {N : Nat} (M : DFA N) : Fin N := ⟨0, M.positive⟩'),true);
 eq('project_state_formula',cur.includes('def projectState (s : Fin (N * 381)) : Fin N :=\n  ⟨s.val / 381, by have hs := s.isLt; omega⟩'),true);
 eq('first_edit_exact_hstart',d.edits[0].after,'  rw [run_projection]\n  have hstart : projectState (withTwoPairs M).start = M.start := by\n    apply Fin.ext\n    change 0 / 381 = 0\n    exact Nat.zero_div 381\n  rw [hstart]');
 eq('second_edit_exact_transitivity',d.edits[1].after,'  exact (run_prefix_view M xs).symm.trans (hp.trans (run_prefix_view M ys))');
 eq('prefix_congruence_retained',cur.includes('  have hp := congrArg (fun s => twoRegister.view (tagState s)) h'),true);
 eq('forbidden_source_axioms',/\b(?:sorry|admit|axiom|native_decide)\b/.test(cur),false);
 eq('unchanged_registered_new_obligations',(cur.match(/decide \+kernel/g)||[]).length,(old.match(/decide \+kernel/g)||[]).length);
 eq('failure_actual_tuple_adopted',q.failed_actual,failure.actual);
 eq('failure_compiler_status',failure.compiler.status,'COMPILER_ERROR');
 eq('failure_returncode',failure.compiler.returncode,1);
 eq('failure_object_absent',failure.compile_object,null);
 eq('failure_scope_closed',q.whole_original_and_decoder_closed,{original:1,decoder:1,archive:0});
 eq('error_generated_sorryAx_rejected',failure.error_generated_sorryAx_rejected,true);
 eq('accepted_failure_record_checks',failure.checks_passed,34);
 eq('failure_not_full',failure.full_kernel_acceptance,false);
 eq('source_status',q.source_status,'UNCOMPILED');
 eq('closure',[q.accepted_dependencies,q.complete_target_closure],[13,14]);
 eq('no_new_assumptions',q.new_assumptions,0);
 eq('no_new_declarations',q.new_global_declarations,0);
 eq('declared_resource_limits',q.resource_proposal,{compile_seconds:120,kernel_seconds:120,audit_seconds:60,memory_bytes:8589934592,threads:1,stack_kib:262144,warnings_fatal:true});
 eq('actual_null',q.actual,{source_commit:null,run_id:null,job_id:null,object:null,compile_receipt:null,kernel_receipt:null,axiom_receipt:null});
 return {schema:'p196.independent.persistent_prefix.two_site_source_delta_checks.v1',
   checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,
   exact_operations:positions,old_source_validators_replayed:0,
   source_program_calls:0,compiler_calls:0,physical_checker_calls:0,original_calls:0,decoder_calls:0};
}
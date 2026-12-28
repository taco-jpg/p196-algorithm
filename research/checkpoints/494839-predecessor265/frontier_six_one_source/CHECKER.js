function reviewWorkloadSuccessor(input,H) {
 const out=[];const ck=(name,pass)=>out.push({name,pass:!!pass});
 const {kind,before,after,oldRecords,newRecords,api,priorApi,inverse,evidence}=input;
 ck("before_pin",JSON.stringify(H.pin(before.text))===JSON.stringify(before.pin));
 ck("after_pin",JSON.stringify(H.pin(after.text))===JSON.stringify(after.pin));
 let f=before.text,r=after.text;
 for(const o of inverse.operations)f=o.kind==="insert_before"?f.replace(o.marker,o.text+o.marker):f.replace(o.before,o.after);
 for(const o of [...inverse.operations].reverse())r=o.kind==="insert_before"?r.replace(o.text,""):o.kind==="remove_private_block"?r.replace(o.marker,o.before+o.marker):r.replace(o.after,o.before);
 ck("whole_forward_inverse",f===after.text);ck("whole_reverse_inverse",r===before.text);
 const changed=new Set(kind==="kernel"?["chain_gate","one_input_gate","six_input_gate"]:["input_profile","columns_to_profile","zero_moving_preimage"]);
 const removed=[];
 for(const old of oldRecords){
  const n=newRecords.find(x=>x.name===old.name);
  if(!n){removed.push(old.name);ck("private_only_removal:"+old.name,old.visibility==="private");continue;}
  ck("type_exact:"+old.name,n.type===old.type);ck("separator_exact:"+old.name,n.separator===old.separator);
  ck("visibility_exact:"+old.name,n.visibility===old.visibility);
  if(!changed.has(old.name))ck("full_declaration_exact:"+old.name,n.full===old.full);
  else ck("proof_only_change:"+old.name,n.type===old.type&&n.body!==old.body);
 }
 const added=newRecords.filter(n=>!oldRecords.some(o=>o.name===n.name));
 ck("private_additions_only",added.every(x=>x.visibility==="private"));
 if(kind==="kernel"){
  ck("exact_removed_helpers",removed.join(",")==="chain_arithmetic,one_input_arithmetic,six_input_arithmetic");
  ck("no_new_helpers",added.length===0);
  for(const n of ["chain_gate","one_input_gate","six_input_gate"]){
   const row=newRecords.find(x=>x.name===n);const old=input.literalBaseline.find(x=>x.name===n);
   ck("literal_baseline_plus_kernel:"+n,row.full===old.full.replace(/<;> decide$/m,"<;> decide +kernel"));
   ck("closed_Nat_change:"+n,row.body.includes("  change\n    let "));
  }
 }else{
  ck("no_removed_declarations",removed.length===0);
  ck("exact_added_helpers",added.map(x=>x.name).join(",")==="nine_bound_cases,seven_bound_cases,zero_quotient_sum");
  ck("closed_input_substitutions",newRecords.find(x=>x.name==="input_profile").body.includes("subst u")&&newRecords.find(x=>x.name==="input_profile").body.includes("subst v"));
  ck("isolated_quotient_bounds",!newRecords.find(x=>x.name==="columns_to_profile").body.includes("by omega")&&(newRecords.find(x=>x.name==="columns_to_profile").body.match(/zero_quotient_sum/g)||[]).length===3);
 }
 const lines=t=>t.split("\n").filter(l=>/^(import |set_option |#print axioms )/.test(l));
 ck("imports_options_audits_exact",JSON.stringify(lines(before.text))===JSON.stringify(lines(after.text)));
 ck("no_unchecked_escape",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(after.text));
 const whole=new Map(api.whole_sources.map(w=>[w.module,w]));
 for(const w of whole.values())ck("whole_pin:"+w.module,JSON.stringify(H.pin(w.source_text))===JSON.stringify(w.pin));
 for(const row of [...api.own,...api.called]){
  const w=whole.get(row.module),s=row.span,n=row.qualified_name;
  ck("source_pin:"+n,JSON.stringify(row.source)===JSON.stringify(w.pin));
  ck("full_span:"+n,w.source_text.slice(s.char_start,s.char_end)===row.full);
  ck("utf8_start:"+n,H.utf8(w.source_text.slice(0,s.char_start)).length===s.byte_start);
  ck("utf8_end:"+n,H.utf8(w.source_text.slice(0,s.char_end)).length===s.byte_end);
  ck("type_body_join:"+n,row.type+row.separator+row.body===row.full);
  for(const k of ["full","type","body"])ck(k+"_pin:"+n,JSON.stringify(H.pin(row[k]))===JSON.stringify(row[k+"_pin"]));
 }
 ck("called_records_unchanged",JSON.stringify(api.called)===JSON.stringify(priorApi.called));
 ck("audit_records_unchanged",JSON.stringify(api.prints)===JSON.stringify(priorApi.prints));
 ck("actual_records_unchanged",JSON.stringify(api.own.filter(x=>x.module.endsWith("Actual")))===JSON.stringify(priorApi.own.filter(x=>x.module.endsWith("Actual"))));
 const p=kind==="kernel"?evidence:evidence.source_outcomes[0].process;
 const outcome=kind==="kernel"?evidence:evidence.source_outcomes[0];
 ck("unattributed_exit_minus9",p.returncode===-9&&p.termination===null&&outcome.printed_axioms.length===0&&outcome.object===null);
 ck("exact_original_time",p.elapsed_seconds===(kind==="kernel"?669.9182051950047:83.07023277199914));
 ck("same_limits",p.limits.wall_seconds_per_source===1200&&p.limits.address_space_bytes===6442450944&&p.limits.threads===1);
 ck("no_cause_claim",inverse.cause==="UNAVAILABLE"&&inverse.declaration_location==="UNAVAILABLE");
 return {schema:"bounded-proof-workload-successor-comparison-v1",status:out.every(x=>x.pass)?"PASS":"FAIL",pass:out.filter(x=>x.pass).length,fail:out.filter(x=>!x.pass).length,checks:out,no_native_invocation:true,no_predicate_or_query_replay:true,environment:"OFFLINE_NEW_SOURCE_NOT_WRITTEN_LOCALLY"};
}

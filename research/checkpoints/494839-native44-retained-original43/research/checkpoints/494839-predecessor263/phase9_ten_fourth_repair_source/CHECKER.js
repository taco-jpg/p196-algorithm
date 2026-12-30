function checkNineTenWorkload(input,H) {
 const checks=[]; const c=(name,ok,detail)=>checks.push({name,pass:!!ok,detail});
 const {before,after,oldRecords,newRecords,api,inverse,priorApi,result}=input;
 c("before_pin",JSON.stringify(H.pin(before.text))===JSON.stringify(before.pin));
 c("after_pin",JSON.stringify(H.pin(after.text))===JSON.stringify(after.pin));
 let f=before.text; for(const o of inverse.operations) f=o.kind==="insert_before"?f.replace(o.marker,o.text+o.marker):f.replace(o.before,o.after);
 let r=after.text; for(const o of [...inverse.operations].reverse()) r=o.kind==="insert_before"?r.replace(o.text,""):r.replace(o.after,o.before);
 c("whole_forward_inverse",f===after.text);c("whole_reverse_inverse",r===before.text);
 const changed=new Set(["zero_future_upper"]);
 for(const old of oldRecords){
  const now=newRecords.find(x=>x.name===old.name);
  c("existing_declaration:"+old.name,!!now);
  c("public_type_exact:"+old.name,now?.type===old.type);
  c("public_separator_exact:"+old.name,now?.separator===old.separator);
  c("visibility_exact:"+old.name,now?.visibility===old.visibility);
  if(!changed.has(old.name)) c("unchanged_full_body:"+old.name,now?.full===old.full);
  else c("changed_proof_only:"+old.name,now?.body!==old.body&&now?.type===old.type);
 }
 const added=newRecords.filter(r=>!oldRecords.some(o=>o.name===r.name));
 c("two_private_helpers",added.length===2&&added.every(r=>r.visibility==="private"));
 c("exact_helper_names",added.map(r=>r.name).join(",")==="eight_nine_of_zero_sum,zero_one_of_le");
 const lines=t=>t.split("\n").filter(l=>/^import |^set_option |^#print axioms /.test(l));
 c("imports_options_prints_exact",JSON.stringify(lines(before.text))===JSON.stringify(lines(after.text)));
 c("no_new_evaluator_or_axiom",!/(?:\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|\bnative_decide\b|\bby_contra\b)/.test(after.text));
 c("explicit_closed_substitution",newRecords.find(r=>r.name==="zero_future_upper").body.includes("subst w")&&newRecords.find(r=>r.name==="zero_future_upper").body.includes("subst z"));
 c("unchanged_remaining_proofs",oldRecords.filter(r=>r.name!=="zero_future_upper").every(o=>newRecords.find(r=>r.name===o.name).full===o.full));
 c("retained_original_failure",result.termination===null&&result.returncode===-9&&result.printed_axioms.length===0&&result.object===null);
 c("original_duration_preserved",result.elapsed_seconds===208.5708523630019&&result.elapsed_seconds<1200);
 c("original_limits_preserved",result.limits.wall_seconds_per_source===1200&&result.limits.address_space_bytes===6442450944);
 c("no_decl_attribution",inverse.failure_location==="UNAVAILABLE_NO_DECLARATION_ATTRIBUTION");
 const whole=new Map(api.whole_sources.map(w=>[w.module,w]));
 for(const w of api.whole_sources)c("whole_pin:"+w.module,JSON.stringify(H.pin(w.source_text))===JSON.stringify(w.pin));
 for(const row of [...api.own,...api.called]){
  const w=whole.get(row.module); c("record_source_present:"+row.qualified_name,!!w);
  if(!w)continue;
  c("record_source_pin:"+row.qualified_name,JSON.stringify(row.source)===JSON.stringify(w.pin));
  c("record_full_span:"+row.qualified_name,w.source_text.slice(row.span.char_start,row.span.char_end)===row.full);
  c("record_utf8_start:"+row.qualified_name,H.utf8(w.source_text.slice(0,row.span.char_start)).length===row.span.byte_start);
  c("record_utf8_end:"+row.qualified_name,H.utf8(w.source_text.slice(0,row.span.char_end)).length===row.span.byte_end);
  c("record_type_body_join:"+row.qualified_name,row.type+row.separator+row.body===row.full);
  c("record_full_pin:"+row.qualified_name,JSON.stringify(H.pin(row.full))===JSON.stringify(row.full_pin));
  c("record_type_pin:"+row.qualified_name,JSON.stringify(H.pin(row.type))===JSON.stringify(row.type_pin));
  c("record_body_pin:"+row.qualified_name,JSON.stringify(H.pin(row.body))===JSON.stringify(row.body_pin));
 }
 c("all_called_records_exact",JSON.stringify(api.called)===JSON.stringify(priorApi.called));
 c("all_audit_selectors_exact",JSON.stringify(api.prints)===JSON.stringify(priorApi.prints));
 c("unchanged_actual_records",JSON.stringify(api.own.filter(r=>r.module.endsWith("Actual")))===JSON.stringify(priorApi.own.filter(r=>r.module.endsWith("Actual"))));
 c("counts",api.counts.own===52&&api.counts.called===29&&api.counts.whole_sources===17&&api.counts.prints===12);
 return {schema:"phase9-ten-fourth-workload-source-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length,checks,no_native_invocation:true,no_finite_gate_execution:true,no_query_or_predicate_replay:true};
}

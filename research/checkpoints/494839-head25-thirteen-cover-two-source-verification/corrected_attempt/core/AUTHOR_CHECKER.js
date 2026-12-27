function correctedHead13StaticCompare(i,H){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(name,ok)=>checks.push({name,ok:Boolean(ok)});
 function canonical(v){return Array.isArray(v)?v.map(canonical):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v;}
 const sameValue=(a,b)=>eq(canonical(a),canonical(b));
 const b=i.baseRest.value,m=i.rest.value,c=i.contract.value,h=i.history.value;
 let source=i.baseController.raw;
 for(const [n,op] of i.controlInverse.value.operations.entries()){check("controller_forward_"+n,source.split(op.before).length===2);source=source.replace(op.before,op.after);}
 check("complete_controller_forward",source===i.controller.raw);
 for(const [n,op] of i.controlInverse.value.operations.slice().reverse().entries()){check("controller_reverse_"+n,source.split(op.after).length===2);source=source.replace(op.after,op.before);}
 check("complete_controller_inverse",source===i.baseController.raw);
 let back=JSON.parse(JSON.stringify(m));
 for(const op of i.restInverse.value.operations.slice().reverse()){if(op.had_before)back[op.key]=op.before;else delete back[op.key];}
 check("complete_restoration_inverse",JSON.stringify(back,null,2)+"\n"===i.baseRest.raw);
 for(const key of c.invariant_fields)check("unchanged_"+key,eq(m[key],b[key]));
 const oldRows=[...b.foundation_bundle.selected,...b.original_objects],rows=[...m.foundation_bundle.selected,...m.original_objects];
 check("original_partition_50_7",m.foundation_bundle.selected.length===50&&m.original_objects.length===7);
 for(let n=0;n<oldRows.length;n++)check("full_original_"+oldRows[n].module,eq(rows[n],oldRows[n]));
 check("scope_2_57_59_6_37",m.scope.subjects===2&&rows.length===57&&m.dependency_order.length===59&&m.scope.new_source_axiom_commands===6&&m.required_synthetic_cases===37);
 check("one_repair_one_first",m.scope.planned_current_source_first_invocations===1&&m.scope.planned_observed_failure_repair_invocations===1&&m.scope.planned_qualification_gap_reverifications===0);
 check("contract_scope",eq(m.scope,c.scope));check("history_whole_binding",eq(m.subject_history,h));
 for(let n=0;n<2;n++){
  const s=m.subjects[n],old=b.subjects[n],saved=h.subjects[n],changed=n===0;
  check("subject_binding_"+n,eq(s,c.subjects[n])&&eq(saved.current_source,s.source)&&eq(saved.previous_source,old.source));
  check("imports_and_prints_"+n,eq(s.imports,old.imports)&&eq(s.axiom_commands,old.axiom_commands)&&eq(s.printed_declarations,old.printed_declarations));
  check("subject_category_"+n,s.prior_status===(changed?"OFFICIAL_COMPILE_FAILED":"BLOCKED_BY_FAILED_SUBJECT")&&saved.source_changed===changed&&saved.original_subject_invocation_observed===changed&&saved.original_failure_claimed===changed);
  check("not_invoked_"+n,s.status==="NOT_INVOKED"&&s.current_verification_status==="NOT_INVOKED"&&saved.new_source_invoked===false&&saved.successful_original_recompile===false);
 }
 for(const f of i.api.value.functions){
  check("current_function_"+f.name,eq(H.pin(f.after.text),f.after.pin)&&i.controller.raw.includes(f.after.text));
  if(f.status==="UNCHANGED")check("whole_unchanged_"+f.name,eq(f.before,f.after));
  else check("bounded_delta_"+f.name,f.status==="ADDED"?f.name==="authenticate_prior_head13_attempt":["main","validate_scope","authenticate_subject_history"].includes(f.name));
 }
 check("whole_function_counts",eq(i.api.value.counts,{before:41,after:42,unchanged:38,changed:3,added:1}));
 for(const [name,pin] of Object.entries(c.required_original_metadata))check("prior_metadata_pin_"+name,eq(H.pin(i.metadata[name].raw),pin));
 const r=i.metadata["PRIOR_HEAD13_RESULT.json"].value,a=i.metadata["PRIOR_HEAD13_AUTHENTICATION.json"].value,d=i.metadata["PRIOR_HEAD13_DIAGNOSTICS.json"].value,p=i.metadata["PRIOR_HEAD13_PUBLICATION.json"].value;
 check("complete_prior_subject_rows",eq(r.subjects,h.original_head13_subject_records)&&eq(r.subjects,m.prior_head13_verification.original_subject_records));
 check("original_first_attempt_history",eq(m.prior_head13_verification.original_subject_history,b.subject_history)&&sameValue(r.subject_history_authentication.prior_histories,b.subject_history.subjects));
 check("actual_failure_and_blocked",r.native_invocations===1&&r.completed_process_records===1&&r.subjects[0].status==="OFFICIAL_COMPILE_FAILED"&&r.subjects[1].status==="BLOCKED_BY_FAILED_SUBJECT"&&!Object.hasOwn(r.subjects[1],"execution"));
 check("original_authentication_228",a.passed===228&&eq(a.failed,[])&&eq(a.failed_subjects,[r.subjects[0]])&&eq(a.blocked_subjects,[r.subjects[1]])&&eq(a.new_original_objects,[]));
 check("original_diagnostic_and_cost",eq(d.execution,r.subjects[0].execution)&&eq(H.pin(d.diagnostic),d.stdout));
 check("original_custody_publication",p.commit==="ca275f98f3a2e688628a49b8e35f8afe81ca5726"&&p.actual_ref.object.sha===p.commit&&p.status==="EXACT_EVIDENCE_REF_PUBLISHED_AND_READ_BACK");
 const main=i.api.value.functions.find(f=>f.name==="main").after.text;
 const region=main.slice(main.indexOf("prior_head13 = {}")),rx=region.match(/fullmatch\(r"([^"]+)"/);
 check("corrected_basename_literal",rx&&[...rx[1]].filter(x=>x.charCodeAt(0)===92).length===1);
 if(rx){const re=new RegExp("^(?:"+rx[1]+")$");for(const name of Object.keys(c.required_original_metadata))check("accepted_staged_basename_"+name,re.test(name));}
 check("history_before_source_restore",main.indexOf("authenticate_subject_history(")<main.indexOf("source_root, old_library, new_library"));
 check("new_run_process_calls_absent",(i.controller.raw.match(/run_process\(/g)||[]).length===(i.baseController.raw.match(/run_process\(/g)||[]).length);
 const failed=checks.filter(x=>!x.ok);return {schema:"p196-head13-corrected-control-author-comparison-v1",status:failed.length?"FAILED":"PASS_SOURCE_METADATA_ONLY",passed:checks.length-failed.length,failed,checks,
  current_controller:i.controller.pin,restoration:i.rest.pin,contract:i.contract.pin,complete_API:i.api.pin,fixture_invocations:0,controller_invocations:0,native_invocations:0,original_endpoint_requests:0,raw_object_actions:0};
}

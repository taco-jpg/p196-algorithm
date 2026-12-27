function reviewPositiveFourSiteDelta(x) {
 const checks=[];
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const add=(id,pass,detail)=>checks.push({id,status:pass?"PASS":"FAIL",detail});
 const count=(s,t)=>s.split(t).length-1;
 const old=x.before.raw,now=x.after.raw,delta=x.delta.data,api=x.api.data,req=x.request.data,dep=x.dependencies.data,prior=x.priorRoot.data;
 add("delta_before_pin",same(delta.before,x.before.pin),delta.before);
 add("delta_after_pin",same(delta.after,x.after.pin),delta.after);
 add("exactly_four_operations",delta.operation_count===4&&delta.operations.length===4,delta.operations.map(z=>z.id));
 let forward=old;
 for(const op of delta.operations){
  add("old_span_unique_"+op.index,count(old,op.old)===1,{id:op.id,occurrences:count(old,op.old)});
  add("old_span_offset_"+op.index,old.indexOf(op.old)===op.old_utf16_offset&&old.slice(0,op.old_utf16_offset).split("\n").length===op.old_line,{offset:op.old_utf16_offset,line:op.old_line});
  forward=forward.replace(op.old,op.replacement);
 }
 add("complete_forward_delta_exact",forward===now,{bytes:x.after.pin.bytes});
 let inverse=now;
 for(const op of [...delta.operations].reverse()){
  add("replacement_unique_"+op.index,count(inverse,op.replacement)===1,{id:op.id,occurrences:count(inverse,op.replacement)});
  inverse=inverse.replace(op.replacement,op.old);
 }
 add("complete_inverse_delta_exact",inverse===old,{bytes:x.before.pin.bytes});
 function decls(src){
  const m=[...src.matchAll(/^(private\s+)?(def|theorem)\s+([A-Za-z0-9_]+)/gm)];
  return m.map((a,i)=>{
   const chunk=src.slice(a.index,i+1<m.length?m[i+1].index:src.length);
   const assign=chunk.indexOf(":="),where=chunk.indexOf(" where\n");
   const split=where>=0&&(assign<0||where<assign)?where+6:assign+2;
   if(split<2)throw Error("Missing declaration separator "+a[3]);
   return{name:a[3],kind:a[2],private:!!a[1],header:chunk.slice(0,split),body:chunk.slice(split),chunk};
  });
 }
 const od=decls(old),nd=decls(now),oldBy=new Map(od.map(d=>[d.name,d]));
 add("declaration_count_21",od.length===21&&nd.length===21,{before:od.length,after:nd.length});
 add("definition_count_8",od.filter(d=>d.kind==="def").length===8&&nd.filter(d=>d.kind==="def").length===8,{count:8});
 const changed=["trie_edges_checked","child_prefix","project_embed","step_prefix_track"];
 for(const d of nd){
  const o=oldBy.get(d.name);
  add("unchanged_header_"+d.name,!!o&&d.header===o.header,{name:d.name,kind:d.kind});
  if(d.kind==="def")add("unchanged_definition_"+d.name,!!o&&d.chunk===o.chunk,{name:d.name});
  else if(!changed.includes(d.name))add("unchanged_other_proof_"+d.name,!!o&&d.body===o.body,{name:d.name});
 }
 add("changed_proof_names_exact",same(nd.filter(d=>d.kind==="theorem"&&d.body!==oldBy.get(d.name).body).map(d=>d.name),changed),{names:changed});
 const imports=[...now.matchAll(/^import\s+([^\n]+)/gm)].map(m=>m[1]);
 add("sole_Core_import_unchanged",same(imports,["P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"])&&same(imports,[...old.matchAll(/^import\s+([^\n]+)/gm)].map(m=>m[1])),imports);
 const prints=[...now.matchAll(/^#print axioms ([^\n]+)/gm)].map(m=>m[1]);
 add("four_printed_endpoints_unchanged",prints.length===4&&same(prints,[...old.matchAll(/^#print axioms ([^\n]+)/gm)].map(m=>m[1])),prints);
 add("namespace_end_exact",now.includes("namespace "+req.namespace+"\n")&&now.endsWith("end "+req.namespace+"\n"),req.namespace);
 add("qualified_endpoint_list_exact",same(prints.map(n=>req.namespace+"."+n),req.required_review_fields.endpoints),req.required_review_fields.endpoints);
 const match=nd.find(d=>d.name==="trie_edges_checked").body;
 add("local_decider_computability_shape",match.includes("letI : ∀ (i : Fin 26) (a : Fin 19),")&&match.includes("Decidable (match child i a.val with")&&match.includes("fun i a =>\n      match child i a.val with\n      | none => inferInstance\n      | some j => inferInstance")&&count(match,"decide +kernel")===1,{finite_domain:"Fin 26 × Fin 19",evaluated:false});
 add("no_new_classical_or_source_holes",!/^\s*(?:axiom|opaque|unsafe|noncomputable)\b/m.test(now)&&!(/\b(?:sorry|admit|native_decide|Classical|classical)\b/.test(now)),{source_only:true});
 add("impossible_option_equality_eliminated",nd.find(d=>d.name==="child_prefix").body.includes("simp only [child, if_neg ha] at h\n    cases h"),{target_error_line:89});
 add("project_embed_explicit_negative_branch",nd.find(d=>d.name==="project_embed").body.includes("rw [projectState, dif_neg h]\n  apply Fin.ext\n  change a.val + 26 - 26 = a.val\n  omega"),{target_error_line:114});
 add("congrArg_explicit_larger_Fin_domain",nd.find(d=>d.name==="step_prefix_track").body.includes("Fin.ext (congrArg (fun s : Fin (N + 26) => s.val) (hstep.symm.trans he))"),{target_error_line:185});
 add("prior_whole_source_API_adopted",prior.status==="PASS_CERTIFIED_POSITIVE_PREFIX_ISOLATION26_SOURCE_API"&&same(prior.source,x.before.pin)&&prior.accepted_imports===13&&prior.total_closure===14,{commit:req.prior_records.Root_commit,replayed_proofs:0});
 add("accepted_13_module_rows_unchanged",dep.modules.length===13&&same(dep.modules,x.priorInventory.data.modules),{accepted:13,replayed:0});
 add("dependency_projection_current_target_and_closure",same(dep.source,x.after.pin)&&dep.accepted_imports===13&&dep.total_closure===14&&dep.pending_FULL_imports===0&&dep.target_object===null,{target:"UNCOMPILED"});
 add("current_Core_and_DFA_match_accepted_sources",dep.modules.some(m=>m.module==="P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"&&m.source_sha256===prior.Core.sha256&&m.source_git_blob===prior.Core.git_blob)&&dep.modules.some(m=>m.module==="P196.Drafts.Agent1Agent104MonitorVerification.Agent107DFA"&&m.source_sha256===prior.DFA.sha256&&m.source_git_blob===prior.DFA.git_blob),{Core:prior.Core,DFA:prior.DFA});
 add("current_API_source_and_four_sites",same(api.source,x.after.pin)&&same(api.failed_source,x.before.pin)&&api.changed_proof_sites===4&&same(api.changed_theorems,changed),{source:api.source,sites:changed});
 const errorLines=[...x.log.raw.matchAll(/:(\d+):\d+: error:/g)].map(m=>Number(m[1]));
 add("actual_four_diagnostic_sites",same(errorLines,[82,89,114,185]),errorLines);
 add("actual_four_sorry_reports_rejected",(x.log.raw.match(/sorryAx/g)||[]).length===4&&x.custody.data.actual_mathematical_acceptance===false,{printed_error_reports:4,accepted:0});
 add("receipt_binds_failed_source_and_log",x.receipt.data.status==="COMPILER_ERROR"&&x.receipt.data.returncode===1&&x.receipt.data.source_sha256===x.before.pin.sha256&&x.receipt.data.compiler_log_sha256===x.log.pin.sha256,{status:x.receipt.data.status,returncode:x.receipt.data.returncode});
 add("failed_attempt_closed_original_decoder_archive_1_1_0",x.custody.data.original_and_decoder_permanently_closed===true&&x.custody.data.original_requests===1&&x.custody.data.decoder_invocations===1&&x.custody.data.archive_requests===0,{original:1,decoder:1,archive:0});
 add("saved_failure_mapping_exact_current_custody",same(x.failureMapping.data.actual,x.custody.data.actual)&&same(x.failureMapping.data.compiler_log,x.log.pin)&&same(x.failureMapping.data.compiler_receipt,x.receipt.pin)&&same(x.failureMapping.data.current_repaired_source,x.after.pin),{custody_commit:x.failureMapping.data.custody_commit});
 add("new_compile_and_activation_unobserved",api.proof_status==="UNCOMPILED"&&api.actual_compile===null&&api.actual_object===null&&api.actual_kernel===null&&api.full_kernel_acceptance===false&&api.execution_authorized===false&&req.new_actual_tuple===null&&req.execution_authorized===false,{actual:null});
 add("same_resources_without_measurement_claim",same(req.resources,{compile_seconds:120,kernel_seconds:120,fresh_axiom_query_seconds:60,virtual_memory_bytes:8589934592,threads:1,stack:262144,fatal_warnings:true,measured:false})&&same(api.resources,req.resources),req.resources);
 add("conditional_scope_preserved",api.scope.Closed_premise_retained===true&&api.scope.Safe_premise_retained===true&&api.scope.original_seed_acceptance_premise_retained===true&&api.scope.Option_center_unchanged===true&&api.scope.None_and_Some_zero_distinct===true&&api.scope.concrete_invariant_existence_claim===false&&api.scope.P196_verdict===false,api.scope);
 return {checks,passed:checks.filter(x=>x.status==="PASS").length,failed:checks.filter(x=>x.status==="FAIL").length,failures:checks.filter(x=>x.status==="FAIL"),declarations:nd.map(d=>({name:d.name,kind:d.kind,private:d.private,header:d.header})),old_source_proofs_replayed:0,finite_checks_evaluated:0,new_compiler_calls:0};
}
return reviewPositiveFourSiteDelta;

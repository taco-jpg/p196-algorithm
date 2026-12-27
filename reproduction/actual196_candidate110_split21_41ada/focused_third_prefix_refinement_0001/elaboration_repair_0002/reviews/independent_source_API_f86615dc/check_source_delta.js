return function reviewFocused385Repair2(inputs,H){
 const checks=[];
 const add=(id,pass,details={})=>checks.push({id,pass:pass===true,...details});
 const old=inputs.old_source.raw,current=inputs.current_source.raw;
 const req=JSON.parse(inputs.request.raw),edit=JSON.parse(inputs.edit.raw),failure=JSON.parse(inputs.failure.raw),receipt=JSON.parse(inputs.receipt.raw),commit=inputs.commit;
 const exact=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const count=(s,q)=>s.split(q).length-1;
 const pins=[["current_source",req.source],["old_source",req.old_source],["compiler_log",failure.compiler_log]];
 for(const[name,expected]of pins){const actual=H.pinText(inputs[name].raw);for(const field of ["bytes","sha256","git_blob"])add("pin:"+name+":"+field,actual[field]===expected[field],{expected:expected[field],observed:actual[field]});}
 add("request_identity",exact(H.pinText(inputs.request.raw),inputs.request.pin));
 add("source_commit_identity",commit.sha==="f86615dca0df2970065f5899454b723c464c5883");
 add("source_tree_identity",commit.tree.sha==="69c0bef8b70bc2c9f295789b3f40ee1266e02730");
 add("failure_custody_sole_parent",commit.parents.length===1&&commit.parents[0].sha==="71ec7e96712d4c79e738a71dea620289c772d3a5");
 add("request_status",req.required_status==="PASS_ADAPTIVE_THIRD_PREFIX_REGISTER_FIN_NORMALIZATION_REPAIR2_SOURCE_API");
 add("request_uncompiled",req.proof_status==="UNCOMPILED"&&req.full_kernel_acceptance===false);
 add("request_source_call_counters",req.original_requests===0&&req.decoder_invocations===0&&req.compiler_invocations===0);
 add("module",req.module==="P196.FoldedDFAMonitor.NativeRefinements.AdaptiveThirdPrefixRegister0001");
 add("namespace",current.includes("namespace "+req.namespace+"\n")&&current.endsWith("end "+req.namespace+"\n"));
 add("current_delta_matches_request",exact(edit,req.source_proof_changes));
 add("old_pin_matches_edit",exact(edit.old_source,req.old_source));
 add("current_pin_matches_edit",exact(edit.new_source,req.source));
 add("failure_matches_request",exact(failure,req.previous_scope));
 const span=old.slice(edit.original_span.start,edit.original_span.end);
 add("span_start_theorem",span.startsWith("theorem next_projection :\n"));
 add("span_end_next_definition",old.slice(edit.original_span.end).startsWith("\ndef focusedRegister"));
 const header=span.slice(0,span.indexOf(":= by")+5);
 add("theorem_header_unchanged",current.slice(edit.original_span.start,edit.original_span.start+header.length)===header);
 let forward=old,inverse=current;
 for(let i=0;i<edit.changes.length;i++){
  const e=edit.changes[i];
  add("delta:"+i+":old_occurrences",count(old,e.before)===e.count,{expected:e.count,observed:count(old,e.before)});
  add("delta:"+i+":current_occurrences",count(current,e.after)===e.count,{expected:e.count,observed:count(current,e.after)});
  add("delta:"+i+":inside_theorem_only",count(span,e.before)===e.count);
  add("delta:"+i+":only_rfl_suffix",e.after===e.before+" <;> rfl");
  forward=forward.split(e.before).join(e.after);
  inverse=inverse.split(e.after).join(e.before);
 }
 add("whole_forward_exact",forward===current);
 add("whole_inverse_exact",inverse===old);
 add("prefix_unchanged",old.slice(0,edit.original_span.start)===current.slice(0,edit.original_span.start));
 add("suffix_unchanged",old.slice(edit.original_span.end)===current.slice(edit.original_span.end+48));
 add("six_eight_byte_insertions",H.pinText(current).bytes-H.pinText(old).bytes===48&&edit.total_changed_lines===6);
 const a=old.split("\n"),b=current.split("\n"),changed=[];
 add("line_count_unchanged",a.length===b.length,{lines:a.length});
 for(let i=0;i<a.length;i++)if(a[i]!==b[i])changed.push(i+1);
 add("only_six_recorded_lines",exact(changed,[38,39,42,43,49,50]),{changed_lines:changed});
 for(const n of changed)add("line:"+n+":exact_suffix",b[n-1]===a[n-1]+" <;> rfl");
 const importLines=s=>s.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7));
 add("direct_imports_unchanged",exact(importLines(old),importLines(current)));
 add("exact_direct_import",exact(importLines(current),req.direct_imports)&&exact(req.direct_imports,["P196.FoldedDFAMonitor.NativeRefinements.PersistentPrefixRegister0001"]));
 const options=s=>s.split("\n").filter(x=>x.startsWith("set_option "));
 add("options_unchanged",exact(options(old),options(current)));
 const defSpans=s=>[...s.matchAll(/^(?:private )?def [^\n]*(?:\n(?!^(?:private )?(?:def|theorem) |^variable |^#print |^end )[^\n]*)*/gm)].map(x=>x[0]);
 add("all_definition_spans_unchanged",exact(defSpans(old),defSpans(current)),{definition_count:defSpans(old).length});
 const decls=s=>s.split("\n").filter(x=>/^(?:private )?(?:def|theorem) /.test(x));
 add("all_declaration_starts_unchanged",exact(decls(old),decls(current)),{declarations:decls(old).length});
 const printed=current.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>req.namespace+"."+x.slice("#print axioms ".length));
 add("printed_endpoint_order",exact(printed,req.endpoints),{endpoints:printed});
 add("five_endpoints",printed.length===5&&req.endpoint_count===5);
 add("fourteen_imports_fifteen_closure_retained",req.accepted_dependency_modules===14&&req.target_closure===15);
 add("accepted_prefix_FULL_adopted",req.Prefix_FULL_commit==="70c1a8a2d60b203281398e9d9e3a3f910d79872b");
 add("no_added_forbidden_source_construct",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(current.replace(/^#print axioms.*$/gm,"")));
 add("source_mathematical_scope_comment_preserved",current.includes("register transitions only, not reverse-add\ntransitions.")&&current.includes("new safe closed invariant with newly learned finals remains separate."));
 add("arbitrary_DFA_hypotheses_preserved",current.includes("theorem acceptance_iff (M : DFA N) (w : Word)")&&current.includes("theorem original196_invariant_lifts (M : DFA N)"));
 for(const token of ["(hc : Agent104.DFASafety.FinitePrefixCertificate.Closed M)","(hs : Agent104.DFASafety.FinitePrefixCertificate.Safe M)","(hseed : M.accepts ⟨[7], some 18⟩)"])add("invariant_hypothesis:"+token,current.includes(token));
 add("receipt_module",receipt.module===req.module);
 add("receipt_source_pin",receipt.source_sha256===req.old_source.sha256);
 add("receipt_failure",receipt.status==="COMPILER_ERROR"&&receipt.returncode===1);
 add("receipt_log_identity",receipt.compiler_log_sha256===H.pinText(inputs.compiler_log.raw).sha256);
 add("recorded_runtime_same_actual_failure",receipt.wall_seconds===failure.compiler_wall_seconds);
 add("receipt_no_official_or_old_import_build",receipt.official_replay===false&&receipt.old_import_build===false);
 add("failure_helper_counts",failure.compile_helper_invocations===1&&failure.official_helper_invocations===0);
 add("closed_prior_original_decoder_archive",failure.original_requests===1&&failure.decoder_invocations===1&&failure.archive_requests===0&&failure.scope_permanently_closed===true);
 add("no_accepted_old_object_or_FULL",failure.new_object_accepted===false&&failure.full_kernel_acceptance===false);
 const logs=inputs.compiler_log.raw, errors=[...logs.matchAll(/\.lean:(\d+):(\d+): error: unsolved goals/g)].map(m=>Number(m[1]));
 add("actual_six_errors",exact(errors,[38,39,42,43,49,50]));
 const reports=[...logs.matchAll(/'([^']+)' depends on axioms: \[([^\]]+)\]/g)];
 add("five_error_recovery_axiom_reports",reports.length===5);
 for(let i=0;i<reports.length;i++){
  add("rejected_report:"+i+":endpoint",reports[i][1]===req.endpoints[i]);
  add("rejected_report:"+i+":sorryAx_not_acceptance",reports[i][2].split(/[\s,]+/).filter(Boolean).includes("sorryAx"));
 }
 const residuals=logs.split(/(?=\/workspace\/scratch\/41adaf5a294f\/anchored_successor_normalization\/native\/lean\/P196\/FoldedDFAMonitor\/NativeRefinements\/AdaptiveThirdPrefixRegister0001\.lean:\d+:)/).filter(x=>x.includes("error: unsolved goals"));
 const expected=[
  {line:38,left:["↑382 < 381","↑382 < 383"],right:["↑184 = 0","↑184 < 20"],normal_form:"Fin 381 tag 184"},
  {line:39,left:["↑381 < 381","↑381 < 383"],right:["↑184 = 0","↑184 < 20"],normal_form:"Fin 381 tag 184"},
  {line:42,left:["↑384 < 381","↑384 < 383"],right:["↑347 = 0","↑347 < 20"],normal_form:"Fin 381 tag 347"},
  {line:43,left:["↑383 < 381","↑383 < 383"],right:["↑347 = 0","↑347 < 20"],normal_form:"Fin 381 tag 347"},
  {line:49,left:["⊢ 184 ="],right:["↑184 = 0","↑184 < 20"],normal_form:"Fin 381 tag 184"},
  {line:50,left:["⊢ 347 ="],right:["↑347 = 0","↑347 < 20"],normal_form:"Fin 381 tag 347"}
 ];
 for(let i=0;i<expected.length;i++){
  const e=expected[i],r=residuals[i]||"";
  add("residual:"+e.line+":exact_recorded_constants",[...e.left,...e.right].every(x=>r.includes(x)),{line:e.line,normal_form:e.normal_form});
 }
 add("P196_unresolved",req.P196==="UNRESOLVED"&&failure.P196==="UNRESOLVED");
 return {schema:"p196.focused385.repair2.independent_static_source_checks.v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,source_calls:0,compiler_calls:0,proof_calls:0,decoder_calls:0,original_requests:0,old_successful_checks_replayed:0};
};
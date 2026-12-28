function verifyLowerScalarCasesDelta(files,H) {
 const records=[],check=(name,value)=>records.push({name,pass:value===true}),fpEq=(a,b)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===b[k]),norm=t=>t.replace(/\s+/g," ").trim();
 function declarations(t){const ms=[...t.matchAll(/(?:^|\n)((?:private )?theorem ([A-Za-z0-9_]+))/g)],o={};ms.forEach((m,i)=>{const start=m.index+(t[m.index]==="\n"?1:0);let q=t.slice(start,ms[i+1]?.index??t.length);const end=/\n#print |\nend /.exec(q);if(end)q=q.slice(0,end.index);o[m[2]]=q.trim();});return o;}
 function statement(t,n){const m=new RegExp("(?:^|\\n)(?:private )?theorem "+n+"(?=\\s)").exec(t);const a=m.index+m[0].length,b=t.indexOf(":=",a);return t.slice(a,b).trim();}
 const s=files["candidate/LowerNineMatchedExitReturn.lean"],old=files["prior/LowerNineMatchedExitReturn.lean"],a=files["candidate/LowerNineMatchedExitReturnAudit.lean"],d=JSON.parse(files["candidate/SCALAR_CASE_CORRECTION.json"]),meta=JSON.parse(files["candidate/SOURCE_CONSTRUCTION.json"]),b=JSON.parse(files["evidence/IMMUTABLE_BINDINGS.json"]);
 check("current_commit",b.candidate.commit==="c3fdb8cff47b8395f8be0f5af924dfbffb4efb0a");
 check("current_raw_identity",b.raw.sha===b.candidate.commit);
 check("actual_failure_readback_parent",b.raw.parents.length===1&&b.raw.parents[0].sha==="46709f6aae8299e3472007d43b46a07653cf0772");
 check("exact_seven_additions",b.delta.files.length===7&&b.delta.files.every(x=>x.status==="added"&&x.file.startsWith(b.candidate.root+"/")));
 for(const row of b.delta.files){const file=row.file.slice(b.candidate.root.length+1);check("git_current:"+file,H.fingerprint(files["candidate/"+file]).git_blob_sha1===row.sha);}
 check("current_source_meta",fpEq(H.fingerprint(s),meta.source));
 check("current_audit_meta",fpEq(H.fingerprint(a),meta.audit));
 for(const name of ["LowerMatchedExitReturnDraft.lean","LowerNineMatchedExitReturn.lean"]){
   const before=files["prior/"+name],after=files["candidate/"+name],row=d.changed.find(x=>x.path===name);
   check("unique_old_scalar:"+name,before.split(d.old_block).length===2);
   check("unique_new_scalar:"+name,after.split(d.new_block).length===2);
   check("exact_forward:"+name,before.replace(d.old_block,d.new_block)===after);
   check("exact_inverse:"+name,after.replace(d.new_block,d.old_block)===before);
   check("preimage_fingerprint:"+name,fpEq(H.fingerprint(before),row.before));
   check("current_fingerprint:"+name,fpEq(H.fingerprint(after),row.after));
 }
 check("entire_expanded_audit_unchanged",a===files["prior/LowerNineMatchedExitReturnAudit.lean"]&&H.fingerprint(a).bytes===41795);
 check("prior_tactic_correction_retained",files["candidate/TACTIC_CORRECTION.json"]===files["prior/TACTIC_CORRECTION.json"]);
 check("original_generator_retained_unexecuted",files["candidate/BUILD_SOURCE.py"]===files["prior/BUILD_SOURCE.py"]);
 const ds=declarations(s),od=declarations(old),names=Object.keys(ds);
 check("all_seven_declarations_retained",names.length===7&&JSON.stringify(names)===JSON.stringify(Object.keys(od)));
 for(const name of names){
   check("whole_type_unchanged:"+name,statement(s,name)===statement(old,name));
   if(name!=="after_high_growing_output")check("whole_other_declaration:"+name,ds[name]===od[name]);
 }
 check("exact_explicit_small_case",d.new_block.includes("by_cases small : p ≤ 8"));
 check("small_high_zero",d.new_block.includes("have highZero : k = 0 := by omega"));
 check("small_constructor",d.new_block.includes("exact Or.inl ⟨small,highZero,by omega⟩"));
 check("exact_explicit_nine_case",d.new_block.includes("by_cases nine : p = 9"));
 check("nine_constructor",d.new_block.includes("exact Or.inr (Or.inl ⟨nine,by omega⟩)"));
 check("remaining_high_one",d.new_block.includes("have highOne : k = 1 := by omega"));
 check("large_constructor",d.new_block.includes("exact Or.inr (Or.inr ⟨by omega,highOne,by omega⟩)"));
 check("same_scalar_bounds",norm(statement(s,"after_high_growing_output")).includes("(baseBound : base ≤ 8) (pBound : p ≤ 18) (kBit : k ≤ 1) (eBit : e ≤ 1)"));
 check("same_quotient_and_emission",ds.after_high_growing_output.includes("(high : k = (p + e) / 10)")&&ds.after_high_growing_output.includes("(emit : u = (p + 1) % 10 + (base + 10 + k) % 10)"));
 check("no_placeholder_or_new_axiom",!/\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(s));
 check("public_arity_metadata_exact",JSON.stringify(meta.public_argument_counts)==="[25,51]");
 check("source_only_no_current_execution",meta.status==="SOURCE_ONLY_UNCOMPILED"&&meta.native_executions===0&&d.native_executions===0);
 check("same_witness_and_guard_scope",meta.same_parent_j_base_and_run_used===true&&meta.old_eight_returned_guards_retained===true&&meta.new_actual_premises===0);
 check("same_base_zero_limitations",meta.base_zero_retained===true&&meta.next_matched_base_zero_retained===true&&meta.matched_or_upper_alternatives_both_retained===true);
 check("previous_genuine_review_bound",d.genuine_previous_source_review==="cca3d5c1b00ace4093b8ebaf1b679555530c024c");
 const prior=JSON.parse(files["prior/INDEPENDENT_SOURCE_REVIEW.json"]);
 check("previous152_retained_without_rerun",prior.independent_current_checks.checks===152&&prior.status==="PASS_UNCOMPILED"&&prior.candidate.commit==="2bc1562c226bd472a621f85cf8fa8d625d440e66");
 check("previous_source_type_body",fpEq(prior.source,H.fingerprint(old)));
 check("previous_literal_body",fpEq(prior.audit,H.fingerprint(a)));
 check("complete_type_binding_file",fpEq(H.fingerprint(files["prior/PUBLIC_TYPE_BINDINGS.json"]),prior.complete_types_fingerprint));
 const log=files["failure/01_compile.log"],report=JSON.parse(files["failure/LEAN_VERIFICATION.json"]),failure=JSON.parse(files["failure/ROOT_FAILURE_REVIEW.json"]);
 check("actual_one_scalar_error",(log.match(/: error:/g)||[]).length===1&&log.startsWith("LowerNineMatchedExitReturn.lean:78:2: error: omega could not prove the goal:"));
 check("actual_failed_axioms_rejected",log.includes("sorryAx")&&failure.failed_sorryAx_rejected===true);
 check("actual_saved_source_identity",report.source_commit==="2bc1562c226bd472a621f85cf8fa8d625d440e66"&&fpEq(report.sources.source.binding,H.fingerprint(old)));
 check("actual_saved_audit_identity",fpEq(report.sources.audit.binding,H.fingerprint(a)));
 check("single_compile_only",report.native_processes_started===1&&report.stages.length===1&&report.stages[0].stage==="compile");
 check("actual_compile_return1_no_timeout",report.stages[0].returncode===1&&report.stages[0].timed_out===false);
 check("failed_log_exact_binding",fpEq(H.fingerprint(log),report.stages[0].log_binding));
 check("no_object_replay_or_audit",Object.keys(report.generated_objects).length===0&&report.stages[0].object===null&&failure.replay_started===false&&failure.audit_started===false);
 check("actual_failure_source_correction_join",meta.scalar_proof_correction.failure==="3ff186ba57bfda6c39d68cbcbea5233dd0731cff"&&meta.scalar_proof_correction.readback==="46709f6aae8299e3472007d43b46a07653cf0772");
 check("actual_full_wrapper_charge_preserved",failure.current_full_wrapper_seconds==="24.157218316");
 check("actual_cumulative_lower_bound_preserved",failure.full_history_cost_lower_bound_seconds==="254.30843240899588"&&failure.comparable_native_history_seconds==="172.13242035499588");
 check("unknown_old_wrapper_preserved",failure.historical_first_wrapper_overhead==="UNKNOWN");
 check("original17_composition_still_absent",meta.original17_composition===false);
 check("undecided",meta.P196==="UNDECIDED"&&failure.P196==="UNDECIDED");
 return {schema:1,status:records.every(x=>x.pass)?"PASS":"FAIL",checks:records.length,passed:records.filter(x=>x.pass).length,failed:records.filter(x=>!x.pass).length,records,prior152_rerun:false,native_runs:0,finite_enumerations:0};
}
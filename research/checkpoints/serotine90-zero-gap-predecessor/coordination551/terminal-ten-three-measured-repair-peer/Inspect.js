function(original,selected,audit,delta,failure,log,E,B,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass});
 const names=["ten_three_sixth_terminal_ports","physical_ten_three_sixth_terminal_ports","physical_ten_three_small_seventh_impossible"];
 const counts=[17,11,13];
 let f=original,inv=selected;
 add("exact_two_measured_patches",delta.patches.length===2);
 for(let i=0;i<delta.patches.length;i++){const p=delta.patches[i];add("forward_unique_site_"+i,f.split(p.before).length===2);f=f.replace(p.before,p.after);}
 for(let i=delta.patches.length-1;i>=0;i--){const p=delta.patches[i];add("inverse_unique_site_"+i,inv.split(p.after).length===2);inv=inv.replace(p.after,p.before);}
 add("exact_forward_bytes",f===selected);add("exact_inverse_bytes",inv===original);
 const transformed=audit.replace(/^example\b/gm,(()=>{let i=0;return()=>`theorem auditCase${i++}`;})());
 add("exact_three_public_declarations",JSON.stringify([...selected.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]))===JSON.stringify(names));
 add("exact_three_audit_examples",(audit.match(/^example\b/gm)||[]).length===3);
 names.forEach((n,i)=>{const o=E(original,n),s=E(selected,n),a=E(transformed,"auditCase"+i);add("full_public_header_"+n,o.header===s.header&&B(s.header).length===counts[i]);add("full_public_result_"+n,o.result===s.result);add("full_audit_contract_"+n,a.header===s.header&&a.result===s.result);});
 add("private_bound_retained_with_underscore",selected.includes("(_ha : a ≤ 18) (hA : A ≤ 1)")&&delta.patches[0].after===delta.patches[0].before.replace("(ha :","(_ha :"));
 add("same_existing_reverse_carry_named",selected.includes("have hEB6Named : carry e ((N + 1) - 6) = 1 := hEB6")&&E(selected,names[1]).result.includes("carry e ((N + 1) - 6) = 1"));
 add("same_e_definitional_alias",E(selected,names[2]).proof.includes("let e := nextColumns g N")&&E(selected,names[1]).result.startsWith("let e := nextColumns g N"));
 const pre=s=>s.split("\n").filter(x=>/^(import |open |set_option )/.test(x)).join("\n");
 add("imports_opens_options_literal",pre(original)===pre(selected));
 add("axiom_commands_literal",original.split("\n").filter(x=>x.startsWith("#print axioms")).join("\n")===selected.split("\n").filter(x=>x.startsWith("#print axioms")).join("\n"));
 add("whole_audit_exact",H(audit).git_blob==="ea4558c5245a57c2882e1d6a13878d5c81ebd6e1");
 add("no_new_proof_placeholder_or_custom_axiom",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(selected));
 add("original_failure_identity_bound",failure.source.identity.git_blob===H(original).git_blob&&failure.audit.identity.git_blob===H(audit).git_blob&&failure.stages[0].log.identity.git_blob===H(log).git_blob);
 add("original_compile_only_failure_retained",failure.stages.length===1&&failure.stages[0].stage==="compile"&&failure.stages[0].returncode===1);
 add("both_original_measured_diagnostics_present",log.includes("23:25: error: unused variable `ha`")&&log.includes("230:4: error: type mismatch")&&log.includes("carry e (N + 1 - 6)"));
 add("rejected_error_recovery_not_admitted",log.includes("sorryAx")&&failure.status==="FAILED_OR_INTERRUPTED");
 return{schema:"p196.independent-terminal-ten-three-two-edit-first.v1",status:"SOURCE_API_REVIEW_ONLY",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,full_public_inputs:counts,full_audit_examples:3,native_calls:0};
}

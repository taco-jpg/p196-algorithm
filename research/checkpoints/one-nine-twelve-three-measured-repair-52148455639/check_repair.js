function checkMeasuredBinderRepair(I,H) {
  const {old,fixed,audit,prior,delta,pairActual,pairReadbacks,nativeReport}=I;
  const checks=[]; const C=(name,pass)=>checks.push({name,pass:!!pass});
  const endpoint="actual196_one_nine_twelve_three_predecessor_profile";
  const raw=s=>{const tag="theorem "+endpoint,start=s.indexOf(tag)+tag.length;return s.slice(start,s.indexOf(":= by",start));};
  C("measured_single_private_header",old.split(delta.before).length===2);
  C("complete_forward_frame",old.replace(delta.before,delta.after)===fixed);
  C("complete_inverse_frame",fixed.replace(delta.after,delta.before)===old);
  C("exact_one_byte_change",H(fixed).bytes===H(old).bytes+1);
  C("private_binder_still_present",fixed.includes("(_ht : t ≤ 1)"));
  C("private_proof_body_literal",old.slice(old.indexOf(":= by"),old.indexOf("\ntheorem actual"))===fixed.slice(fixed.indexOf(":= by"),fixed.indexOf("\ntheorem actual")));
  C("complete_public_declaration_literal",old.slice(old.indexOf("\ntheorem actual"))===fixed.slice(fixed.indexOf("\ntheorem actual")));
  C("whole_public_type_literal",raw(old)===raw(fixed));
  C("prior_source_type_exact",raw(fixed)===prior.raw_public_types[delta.endpoint]);
  C("expanded_audit_type_exact",raw(fixed)===prior.raw_expanded_types[delta.endpoint]);
  C("audit_whole_pin_preserved",H(audit).sha256===delta.audit.sha256&&H(audit).git_blob===delta.audit.git_blob);
  C("source_old_pin_preserved",H(old).sha256===delta.source_before.sha256);
  C("source_new_pin_exact",H(fixed).sha256===delta.source_after.sha256);
  C("all_imports_literal",JSON.stringify(old.match(/^import .+$/gm))===JSON.stringify(fixed.match(/^import .+$/gm)));
  C("all_options_literal",JSON.stringify(old.match(/^set_option .+$/gm))===JSON.stringify(fixed.match(/^set_option .+$/gm)));
  C("no_forbidden_proof_tokens",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(fixed));
  C("same_axiom_commands",JSON.stringify(old.match(/^#print axioms .+$/gm))===JSON.stringify(fixed.match(/^#print axioms .+$/gm)));
  C("actual_pair_parent",pairActual.parents.length===1&&pairActual.parents[0].sha==="d75d18123be9b20b0295e4a87931797f96d03206");
  C("whole_pair_readbacks",pairReadbacks.length===4&&pairReadbacks[0].key==="commit"&&pairReadbacks.slice(1).every(x=>x.wholeBody));
  C("failed_module_not_accepted",nativeReport.partition.failed.includes(delta.source_module)&&!nativeReport.partition.accepted.includes(delta.source_module));
  return {schema:"p196-measured-binder-repair-author-checks-v1",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,native_execution:false};
}

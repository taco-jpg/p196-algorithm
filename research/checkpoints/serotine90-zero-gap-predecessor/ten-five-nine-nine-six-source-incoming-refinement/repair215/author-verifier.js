function verify215Repair(input,U){
 const checks=[];const ck=(name,pass,detail)=>{checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw new Error(name);};
 const inv=JSON.parse(input.inverse),stage=inv.stages[0];
 ck("Exactly one source stage",inv.stages.length===1);
 ck("Original source identity",U.rawIdentity(U.utf8Encode(inv.before)).computed_git_blob===stage.before_git_blob);
 ck("Selected source identity",U.rawIdentity(U.utf8Encode(inv.after)).computed_git_blob===stage.after_git_blob);
 ck("Exact original unique context",inv.before.indexOf(stage.old)===stage.position&&inv.before.lastIndexOf(stage.old)===stage.position);
 ck("Complete forward",inv.before.replace(stage.old,stage.new)===inv.after);
 ck("Complete inverse",inv.after.replace(stage.new,stage.old)===inv.before);
 const added=stage.new.slice(stage.old.length);
 ck("Exactly two definitional normalization lines",added==="  change 9 = (q 3 + carry q 3) % 10 +\n    (q 2 + carry q (L-3)) % 10 at he3\n");
 const headers=s=>[...s.matchAll(/^(?:private )?theorem [\s\S]*?(?= := by)/gm)].map(m=>m[0]);
 ck("All theorem statements unchanged",JSON.stringify(headers(inv.before))===JSON.stringify(headers(inv.after)),{count:headers(inv.after).length});
 const controls=s=>s.split("\n").filter(l=>/^(?:import |set_option |#print axioms )/.test(l));
 ck("Imports options axiom requests unchanged",JSON.stringify(controls(inv.before))===JSON.stringify(controls(inv.after)));
 ck("All predicate bytes unchanged",inv.before.slice(0,inv.before.indexOf("private theorem "))===inv.after.slice(0,inv.after.indexOf("private theorem ")));
 ck("No proof bypass",!/\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b/.test(inv.after));
 ck("Exact two API pin replacements",input.old_api.split(stage.before_git_blob).length-1===2&&input.old_api.replaceAll(stage.before_git_blob,stage.after_git_blob)===input.new_api&&input.new_api.replaceAll(stage.after_git_blob,stage.before_git_blob)===input.old_api);
 const oa=JSON.parse(input.old_api),na=JSON.parse(input.new_api);
 ck("All full13/10/10 arguments unchanged",JSON.stringify(oa.explicit_argument_counts)===JSON.stringify(na.explicit_argument_counts)&&JSON.stringify(na.explicit_argument_counts)==="[13,10,10]");
 ck("Full imported audits unchanged",JSON.stringify(oa.selected_audits)===JSON.stringify(na.selected_audits)&&JSON.stringify(oa.full_literal_types)===JSON.stringify(na.full_literal_types));
 return{schema:"p196-original215-one-index-normalization-checks-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",checks_passed:checks.length,checks};
}

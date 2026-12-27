function reviewRemainingActual(input,H){
 const checks=[],ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),api=input.api;
 for(const r of [...api.own,...api.called]){const t=input.sources[r.source.git_blob],at=t.indexOf(r.full);ck("full_interval."+r.name,at>=0&&H.utf8(t.slice(0,at)).length===r.start_byte&&H.utf8(t.slice(0,at+r.full.length)).length===r.end_byte);ck("reconstruct."+r.name,r.type+r.separator+r.body===r.full);for(const p of ["full","type","body"])ck(p+"_pin."+r.name,eq(H.pin(r[p]),r[p+"_pin"]));ck("source_pin."+r.name,eq(H.pin(t),r.source));ck("namespace."+r.name,r.qualified_name===t.match(/^namespace (\S+)/m)[1]+"."+r.name);}
 const own=api.own[0],prior=api.called.find(r=>r.name==="caps_residual_actual_restrictions"),suffix=api.called.find(r=>r.name==="caps_phase36_remaining");
 ck("exact_type_strengthening",own.type===prior.type.replace("caps_residual_actual_restrictions","caps_residual_actual_remaining").replace("Terminal22Selected16ResidualThrough36.allTerminalRows","Terminal22Selected16ResidualThrough36ProviderLookup.remainingRows"));
 ck("same_actual_prior_call",own.body.includes("width rows hc b hb hw15 h27 h36 hhead"));
 ck("first_two_conjuncts_retained",own.body.includes("refine ⟨prior.1,prior.2.1,?_⟩"));
 ck("same_actual_suffix_call",own.body.includes("width rows hc b hb hw15 h27 h36 prior.2.1"));
 ck("suffix_entry_premise",suffix.type.includes("(hentry : (rows.getD (b+27) []).take 12=\n      Terminal22Selected16ResidualThrough36.survivingPhase27)"));
 ck("one_declaration",api.own.length===1&&api.called.length===2&&[...input.source.matchAll(/^theorem /gm)].length===1);
 ck("no_escape",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(input.source.replace(/^#print axioms .*$/gm,"")));
 ck("imports",eq([...input.source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),input.index.records[0].imports));
 ck("print",eq([...input.source.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[0]),input.index.records[0].source_print_commands));
 ck("source_index",eq(H.pin(input.source),input.index.records[0].pin));
 for(const r of api.source_map)ck("source_map."+r.module,eq(H.pin(input.sources[r.pin.git_blob]),r.pin));
 ck("no_new_hypothesis",!own.type.includes("ProviderCertificate")&&!own.type.includes("(code :")&&!own.type.includes("(hcode :"));
 ck("exact_original_width",own.type.includes("(hw15 : 15≤width)"));ck("exact_base",own.type.includes("(hb : b=0 ∨ b=80 ∨ b=160)"));
 return{schema:"p196-residual-remaining-actual-independent-comparison-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",counts:{checks:checks.length,own:1,called:2,full_sources:3,prints:1},checks,complete_api:api,whole_sources:input.sources,type_change:{before:prior.type,after:own.type,only_changes:["theorem name","allTerminalRows to remainingRows"]},native_invocations:0};
}
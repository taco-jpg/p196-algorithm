function checkOneNineSeven(I,H,parse){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const source=I.source,audit=I.audit,api=I.api,blocks=parse(source);
 for(const [role,text]of [["source",source],["audit",audit]]){const p=H.pin(text);ck(role+"_pin",p.bytes===api[role].bytes&&p.sha256===api[role].sha256&&p.git_blob_sha1===api[role].git_blob_sha1);}
 ck("paired_origins",api.source.commit===api.audit.commit&&api.source.commit===api.paired_source_commit);
 ck("ten_declarations",blocks.length===10);ck("six_donors",I.reuse.literal_helpers.length===6);
 const donorBlocks=I.donor_sources.flatMap(x=>parse(x.content).map(b=>({...b,origin:x})));
 for(const d of I.reuse.literal_helpers){const b=blocks.find(x=>x.name===d.name),o=donorBlocks.find(x=>x.name===d.name&&x.raw===d.full_declaration);ck("literal_"+d.name,b&&o&&b.raw===d.full_declaration&&H.pin(b.raw).sha256===d.sha256&&o.origin.commit===d.origin.commit&&o.origin.path===d.origin.path);}
 for(const n of I.reuse.new_scalar_proofs)ck("new_scalar_"+n,blocks.some(x=>x.name===n));
 ck("source_assembly",I.assembly.parts.map(x=>x.text).join("")===source&&I.assembly.parts.every(x=>H.pin(x.text).sha256===x.sha256));
 let inverse=source;for(const p of [...I.assembly.parts].reverse()){if(!inverse.endsWith(p.text))throw Error("assembly inverse");inverse=inverse.slice(0,inverse.length-p.text.length);}ck("assembly_inverse",inverse==="");
 const pub=blocks.filter(x=>!x.private);ck("one_public",pub.length===1&&api.module+"."+pub[0].name===api.endpoints[0]);
 const ep=api.endpoints[0],raw=pub[0].header.slice(("theorem "+pub[0].name).length),examples=[...audit.matchAll(/^example\b/gm)];
 ck("one_example",examples.length===1);const at=examples[0].index+examples[0][0].length,araw=audit.slice(at,audit.indexOf(":=",at));
 ck("complete_type_maps",raw===araw&&raw===api.raw_public_types[ep]&&araw===api.raw_expanded_types[ep]&&raw.trim()===api.full_public_types[ep]&&araw.trim()===api.full_expanded_types[ep]);
 ck("nine_callers",audit.includes(ep+" k W d hk hc hW h0 h1 h2")&&api.explicit_argument_counts[ep]===9);
 ck("exact_guards",raw.includes("(hk : 0 < k)")&&raw.includes("(hc : Canonical (orbit 196 k) d W)")&&raw.includes("(hW : 4 ≤ W)"));
 ck("target_prefix",["columnSum d W 0 = 1","columnSum d W 1 = 9","columnSum d W 2 = 7"].every(x=>raw.includes(x)));
 ck("same_canonical_predecessor",raw.includes("Canonical (orbit 196 (k-1)) a (W-1)")&&raw.includes("Admissible (W-1) (columnSum a (W-1))"));
 ck("complete_transition",raw.includes("nextWidth (columnSum a (W-1)) (W-1) = W")&&raw.includes("nextColumns (columnSum a (W-1)) (W-1) i = columnSum d W i"));
 ck("exact_growing_clock",raw.includes("carry (columnSum a (W-1)) (W-1) = 1"));
 ck("prefix_and_both_cuts",raw.includes("= [10,17,9]")&&raw.includes("= [0,1,1,1]")&&raw.includes("= [1,1,0,0]"));
 ck("two_width_four_reflections",pub[0].body.includes("columnSum_symmetric d W 1")&&pub[0].body.includes("columnSum_symmetric a L 1")&&raw.includes("6 ≤ W"));
 ck("one_actual_predecessor_call",pub[0].body.includes("actual_predecessor k W d hk hc hW5"));
 ck("strictly_private_donor_boundary",I.reuse.public_api_boundary.includes("private")&&I.reuse.donor_modules_are_not_recompiled===true);
 ck("foundation_only",eq([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
 ck("audit_import",eq([...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[api.module]));
 ck("single_namespace",eq([...source.matchAll(/^namespace (.+)$/gm)].map(x=>x[1]),[api.module])&&eq([...source.matchAll(/^end (.+)$/gm)].map(x=>x[1]),[api.module]));
 ck("print_inside",source.indexOf("#print axioms "+ep)>source.indexOf("namespace "+api.module)&&source.indexOf("#print axioms "+ep)<source.indexOf("end "+api.module));
 ck("one_axiom_command_each",eq([...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[ep])&&eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[ep]));
 ck("options_exact",eq([...source.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]));
 ck("no_placeholder",!/\b(sorry|admit|native_decide|unsafe)\b|^\s*axiom\b|#eval|#run|run_tac|implemented_by/m.test(source+audit));
 ck("new_only_diagnostic",I.new_scalar_result.assignments===152&&I.new_scalar_result.antecedents===5&&I.new_scalar_result.failures===0);
 ck("all_new_solutions",eq(I.new_scalar_result.records.map(x=>x.solutions),[[[8,0,0],[8,0,1],[17,1,0],[17,1,1]],[[9,0,0]]]));
 ck("no_old_execution",I.reuse.repeated_old_scalar_assignments===0&&I.reuse.native_or_original_actions===0&&I.reuse.no_new_credit_for_literal_helpers===true);
 return{schema:"p196-one-nine-seven-author-check-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,native_acceptance:false,source_review:"AUTHOR_ONLY_INDEPENDENT_REVIEW_PENDING",new_scalar_diagnostic_reexecuted:false};
}


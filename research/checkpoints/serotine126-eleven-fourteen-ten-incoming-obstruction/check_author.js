function checkElevenFourteenTen(I,H,parse){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const source=I.source,audit=I.audit,api=I.api,blocks=parse(source),old=parse(I.donor_source);
 for(const [role,text]of [["source",source],["audit",audit]]){const p=H.pin(text);ck(role+"_pin",p.bytes===api[role].bytes&&p.sha256===api[role].sha256&&p.git_blob_sha1===api[role].git_blob_sha1);}
 ck("paired_origins",api.source.commit===api.audit.commit&&api.source.commit===api.paired_source_commit);
 ck("21_declarations",blocks.length===21);ck("15_donors",I.reuse.literal_helpers.length===15);
 for(const d of I.reuse.literal_helpers){const b=blocks.find(x=>x.name===d.name),o=old.find(x=>x.name===d.name);ck("literal_"+d.name,b&&o&&b.raw===o.raw&&b.raw===d.full_declaration&&H.pin(b.raw).sha256===d.sha256);}
 ck("two_new_scalars",blocks.some(x=>x.name==="ng_ten_after_one_zero")&&blocks.some(x=>x.name==="ng_four_after_ones")&&!blocks.some(x=>x.name==="ng_nine_third"));
 ck("reused_final_third",source.includes("obtain ⟨hp2,_hl3,_hh3⟩ := ng_eleven_head _ _ _"));
 let forward=I.donor_source;for(const p of I.delta.patches){if(forward.slice(p.at,p.at+p.before.length)!==p.before)throw Error("Forward patch");forward=forward.slice(0,p.at)+p.after+forward.slice(p.at+p.before.length);}ck("whole_forward",forward===source);
 let inverse=source;for(const p of [...I.delta.patches].reverse()){if(inverse.slice(p.at,p.at+p.after.length)!==p.after)throw Error("Inverse patch");inverse=inverse.slice(0,p.at)+p.before+inverse.slice(p.at+p.after.length);}ck("whole_inverse",inverse===I.donor_source);
 const pub=blocks.filter(x=>!x.private);ck("one_public",pub.length===1&&api.module+"."+pub[0].name===api.endpoints[0]);
 const ep=api.endpoints[0],raw=pub[0].header.slice(("theorem "+pub[0].name).length),examples=[...audit.matchAll(/^example\b/gm)];
 ck("one_example",examples.length===1);const at=examples[0].index+examples[0][0].length,araw=audit.slice(at,audit.indexOf(":=",at));
 ck("full_type_maps",raw===araw&&raw.trim()===api.full_public_types[ep]&&araw.trim()===api.full_expanded_types[ep]&&raw===api.raw_public_types[ep]&&araw===api.raw_expanded_types[ep]);
 ck("nine_callers",audit.includes(ep+" k W d hk hc hW h0 h1 h2")&&api.explicit_argument_counts[ep]===9);
 ck("same_actual_guards",raw.includes("(hk : 3 ≤ k)")&&raw.includes("(hc : Canonical (orbit 196 k) d W)")&&raw.includes("(hW : 4 ≤ W)"));
 ck("prefix",raw.includes("columnSum d W 0 = 11")&&raw.includes("columnSum d W 1 = 14")&&raw.includes("columnSum d W 2 = 10"));
 ck("three_canonical_calls",pub[0].body.includes("actual_predecessor k W d")&&pub[0].body.includes("actual_predecessor (k-1) L a")&&pub[0].body.includes("actual_predecessor ((k-1)-1) M b"));
 ck("width_transport",pub[0].body.includes("have hLW : L = W")&&pub[0].body.includes("have hML : M = L")&&pub[0].body.includes("have hW5 : 5 ≤ W"));
 ck("same_final_global",pub[0].body.includes("(((k-1)-1)-1) c N hcc hc0")&&pub[0].body.includes("(htail.2.2.2 (by omega)).1"));
 ck("direct_imports",eq([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),I.reuse.direct_imports));
 ck("audit_import",eq([...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[api.module]));
 ck("single_namespace",eq([...source.matchAll(/^namespace (.+)$/gm)].map(x=>x[1]),[api.module])&&eq([...source.matchAll(/^end (.+)$/gm)].map(x=>x[1]),[api.module]));
 ck("print_inside",source.indexOf("#print axioms "+ep)>source.indexOf("namespace "+api.module)&&source.indexOf("#print axioms "+ep)<source.indexOf("end "+api.module));
 ck("ordered_prints",eq([...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[ep])&&eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[ep]));
 ck("options_exact",eq([...source.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),[...I.donor_source.matchAll(/^set_option (.+)$/gm)].map(x=>x[1])));
 ck("no_placeholder",!/\b(sorry|admit|native_decide|unsafe)\b|^\s*axiom\b|#eval|#run|run_tac|implemented_by/m.test(source+audit));
 ck("new_diagnostic_record",I.new_scalar_result.assignments===152&&I.new_scalar_result.antecedents===2&&I.new_scalar_result.failures===0);
 ck("no_old_scalar_or_native",I.reuse.repeated_old_scalar_assignments===0&&I.reuse.no_new_credit_for_literal_helpers===true&&I.reuse.native_or_original_actions===0);
 return {schema:"p196-eleven-fourteen-ten-author-check-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,native_acceptance:false,source_review:"AUTHOR_ONLY_INDEPENDENT_REVIEW_PENDING",new_scalar_diagnostic_reexecuted:false};
}

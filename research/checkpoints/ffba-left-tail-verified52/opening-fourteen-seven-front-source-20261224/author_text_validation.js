function validate(input,H){
 const checks=[],check=(n,p)=>checks.push({name:n,pass:Boolean(p)}),f=input.files,s=f[input.source_name],i=H.inspectLeanSource(s);
 for(const r of input.file_bindings){check("sha:"+r.path,H.sha256(f[r.path])===r.sha256);check("bytes:"+r.path,H.utf8(f[r.path]).length===r.utf8_bytes);}
 const b=JSON.parse(f["dependency_bindings.json"]),api=JSON.parse(f["complete_api_contracts.json"]),w=JSON.parse(f["same_witness_constructor.json"]),reg=JSON.parse(f["axiom_registry.json"]);
 check("single_import",JSON.stringify(i.imports)===JSON.stringify([b.direct_pending_import.module]));
 for(const r of [b.direct_pending_import,b.opening_producer]){check("source:"+r.module,H.sha256(f[r.source_path])===r.source_sha256);check("review:"+r.module,H.sha256(f[r.independent_review_path])===r.independent_review_sha256);}
 const ei=H.inspectLeanSource(f[b.direct_pending_import.source_path]),oi=H.inspectLeanSource(f[b.opening_producer.source_path]);
 check("exact_opening_header",oi.declarations["UniformCapLeftTailDynamics.returning_phase0_seven_thirteen_twelve_fourteen_phase4_peel"].header===api.opening_producer_header);
 check("exact_exclusion_header",ei.declarations["UniformCapLeftTailDynamics.returning_phase10_twelve_one_fourteen_seven_impossible"].header===api.exclusion_consumer_header);
 const old=api.opening_producer_header.slice(api.opening_producer_header.indexOf("    ∃ U")).replace(/\s*:=\s*$/,"");
 const now=api.current_header.slice(api.current_header.indexOf("    ∃ U"));check("literal_complete_opening_conclusion",now.startsWith(old));
 const a=s.indexOf("  obtain ⟨U,"),z=s.indexOf("⟩ :=",a),obtain=s.slice(a+10,z).split(",").map(x=>x.trim()).filter(Boolean);
 const c=s.lastIndexOf("  exact ⟨U,"),d=s.indexOf("⟩",c),ret=s.slice(c+9,d).split(",").map(x=>x.trim()).filter(Boolean);
 check("exact156_obtain",obtain.length===156&&JSON.stringify(obtain)===JSON.stringify(w.prior_fields));
 check("exact157_return",ret.length===157&&JSON.stringify(ret)===JSON.stringify(w.current_fields)&&JSON.stringify(ret.slice(0,156))===JSON.stringify(obtain)&&ret[156]==="hnotseven");
 check("one_existing_opening_call",(s.match(/returning_phase0_seven_thirteen_twelve_fourteen_phase4_peel Q h F7 hrow7/g)||[]).length===1);
 check("existing_conditional_peel",s.includes("hfourteen ht hf14"));
 check("same_early_witnesses",s.includes("⟨C2,D2,k2,E2,hC1word,hD1word,hE1word,hpeel⟩"));
 check("exact19_argument_call",s.includes("Q h R z hz hrow10 V B12 htrace F7 hrow7\n      C2 D2 E2 J K k2 hpeel hf14"));
 check("late_B12_distinct",s.includes("(V B12 : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B12)"));
 check("conditional_only",s.includes("have hnotseven : F7.headD 0=14 → t≠7 := by"));
 check("one_audited_endpoint",i.audits.length===1&&Object.keys(i.declarations).length===1&&JSON.stringify(i.audits)===JSON.stringify(reg.endpoints));
 check("no_new_scalar_proof",!/\b(?:omega|decide|interval_cases|induction|native_decide|run_tac|sorry|admit|axiom)\b/.test(s.replace(/^#print axioms.*$/gm,"")));
 check("Accounting_namespace",s.includes("open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge"));
 check("unchanged_limits",s.includes("set_option maxHeartbeats 4000000")&&s.includes("set_option maxRecDepth 10000"));
 check("outside36_pending",b.scope==="OUTSIDE_FIXED_COMPLETION36"&&reg.status==="ALL_OWN_AND_PENDING_DEPENDENCY_GATES_PENDING");
 return {schema:"p196-composition-data-only-validation/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",check_count:checks.length,checks,compiler_calls:0,proof_calls:0,numeric_queries:0};
}
function validate(input,H){
 const checks=[];const ck=(name,test)=>{checks.push({name,pass:!!test});};
 const s=input.source,b=input.old_source,a=H.inspectLeanSource(s);
 ck("source_sha256",H.sha256(s)===input.expected.source_sha256);
 ck("source_utf8_bytes",H.utf8(s).length===input.expected.utf8_bytes);
 ck("two_direct_import_lines",JSON.stringify(a.imports)===JSON.stringify(input.expected.imports));
 ck("four_exact_endpoint_audits",a.audits.length===4&&JSON.stringify(a.audits)===JSON.stringify(input.expected.audits));
 ck("eleven_total_theorem_headers",Object.keys(a.declarations).length===11);
 const current=a.declarations["UniformCapLeftTailDynamics.returning_phase0_seven_thirteen_twelve_phase4_front"].header;
 const prefix=input.old_header.slice(0,-3).replace("theorem returning_phase0_seven_thirteen_twelve_complete_front","theorem returning_phase0_seven_thirteen_twelve_phase4_front");
 ck("entire_prior_physical_header_is_literal_prefix",current.startsWith(prefix+" ∧"));
 ck("same_prior_constructor_fields",input.old_fields.split(",").length===123&&s.includes("obtain ⟨"+input.old_fields+"⟩ :=")&&s.includes("exact ⟨"+input.old_fields+",hfourOpen"));
 ck("same_original_supplier_once",(s.match(/returning_phase0_seven_thirteen_twelve_complete_front Q h F7 hrow7/g)||[]).length===1);
 ck("no_proof_bypass_tokens",!(/\b(sorry|admit|native_decide|run_tac|evalTactic)\b/.test(s)));
 ck("namespace_accounting_open",s.includes("open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge"));
 ck("resource_options_explicit",s.includes("set_option maxHeartbeats 4000000")&&s.includes("set_option maxRecDepth 10000"));
 for(const row of input.dependencies.accepted_api_tuples){
   const f=row.module.split(".").pop()+".lean";
   ck("accepted_snapshot_"+row.module,H.sha256(input.snapshots[f])===row.source_sha256);
 }
 for(const [name,c] of Object.entries(input.contracts)){
   ck("complete_api_header_"+name,c.header.length>0&&c.header.endsWith(":="));
 }
 ck("original_85_current_bytes",H.sha256(b)===input.dependencies.direct_pending_source.source_sha256);
 ck("phase3_true_reverse_one",s.includes("exitCarry D1.reverse 1")&&s.includes("phase3_opening_next_cell\n      D C1 v t w hD hC1ne hDf hDr hfour h3map"));
 ck("phase2_true_reverse_zero",s.includes("PhaseTwoCellRows x r s (exitCarry E1.reverse 0)"));
 ck("phase4_complete_terminal10",s.includes("phase4Residual C1 w=(p::J)++[10]"));
 ck("phase2_complete_terminal16",s.includes("phase2Residual E1 s=D1++[16]"));
 ck("complete_same_aligned_tail",s.includes("C1=N152CarrySeparation.NeutralRunInverse.aligned D1 1 1"));
 ck("next_coefficient_bounds",s.includes("(t=7 → p≤15) ∧ (t=13 → 6≤p)"));
 ck("phase2_neutral_carry_cases_retained",s.includes("(x=6 ∧ r=16 ∧ s=9 ∧ c=1)")&&s.includes("(x=8 ∧ r=17 ∧ ((s=9 ∧ c=0) ∨ s=18))"));
 ck("all_three_actual_source_words",s.includes("Q 4=v::w::C1 ∧ Q 3=u::r::D1 ∧ Q 2=x::s::E1"));
 ck("nonemptiness_is_explicit",s.includes("bounded C1 ∧ C1≠[] ∧ bounded D1 ∧ D1≠[]")&&s.includes("bounded E1 ∧ E1≠[]"));
 return {schema:"p196-source-text-api-validation/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks,check_count:checks.length,method:"V8 text/hash/header/tuple checks only; no proof, compiler, Python or numeric enumeration."};
}

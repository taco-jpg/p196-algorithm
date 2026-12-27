function checkFresh43Contracts(subjects,own,called){
 const checks=[],ck=(name,ok,detail={})=>{checks.push({name,passed:!!ok,...detail});if(!ok)throw Error(name);};
 const canon=s=>s.replace(/\s+/g," ").trim(),o=n=>own.find(d=>d.name===n),c=n=>called.find(d=>d.name===n);
 const calls=[
 ["caps_earlier_matched_excluded","width rows hc b hb hw15 h27 h36 htree"],
 ["caps_phase45_unmatched_or_phase53","width rows hc b hb hw15 h27 h36 hmem"],
 ["caps_full53_excluded","width rows hc b hb hw6"],
 ["caps_full45_excluded","width rows hc b hb hw15 h27 h36 hentry"],
 ["caps_head27_excluded","width rows hc b hb hw15 hentry"],
 ["caps_pending_third_one_excluded","width rows hc b hb hw15 hcode hmem"],
 ["caps_gate_filtered_code_one_fresh","width rows hc b hb hw15 hcode hcover"],
 ["caps_phase45_unmatched","width rows hc b hb hw15 h27 h36 hentry"],
 ["caps_residual24_unmatched45","width rows hc b hb hw15 h27 h36 code hcode hremaining hsrc"]
 ];
 for(const [n,args] of calls){
  ck("same rows base and argument sequence "+n,canon(o(n).body).includes(args),{complete_type:o(n).type,complete_body:o(n).body});
  ck("actual caps premise "+n,canon(o(n).type).includes("(hc : capsB width rows=true)"));
  ck("actual base premise "+n,canon(o(n).type).includes("(hb : b=0 ∨ b=80 ∨ b=160)"));
 }
 for(const n of ["caps_earlier_matched_excluded","caps_phase45_unmatched_or_phase53","caps_full45_excluded","caps_phase45_unmatched","caps_residual24_unmatched45"]){
  ck("phase27 prefix retained "+n,canon(o(n).type).includes("(h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])"));
  ck("phase36 coefficient retained "+n,canon(o(n).type).includes("(h36 : (rows.getD (b+36) []).getD 4 0=13)"));
 }
 ck("exact residual24 final type delta",canon(c("caps_residual24_endpoint45").type.replace("caps_residual24_endpoint45","caps_residual24_unmatched45").replace(/∈rows45\s*$/,"∈unmatched45"))===canon(o("caps_residual24_unmatched45").type));
 ck("actual Fin8 witness preserved",o("caps_residual24_unmatched45").type.includes("(code : Fin 8)"));
 ck("actual code quotient premise preserved",o("caps_residual24_unmatched45").type.includes("(hremaining : code.val/2=1)"));
 ck("actual packed phases22/23/24 preserved",[22,23,24].every(s=>o("caps_residual24_unmatched45").type.includes("highCarry (b+"+s+") (rows.getD (b+"+s+") []) 12")));
 ck("arbitrary full45 exclusion has no inferred code",!/\bhcode\b|\bcode\s*:/.test(o("caps_full45_excluded").type));
 ck("full53 only width6 lower bound",o("caps_full53_excluded").type.includes("(hw6 : 6≤width)")&&!/\bh27\b|\bh36\b|\bhcode\b/.test(o("caps_full53_excluded").type));
 ck("late supplier returns equality not membership",/\.take 5=live53\s*$/.test(c("caps_phase53_unique").type));
 ck("exact live53 singleton prefix definition",canon(c("live53").full)==="def live53 : List Nat := [12,14,12,6,9]");
 ck("exact singleton-definition rewrite",o("caps_full53_excluded").body.includes("simpa only [Terminal22Selected16CodeOneThirdLateThrough69.live53] using hroot"));
 ck("profile exclusion exact source",(c("caps_root118_excluded").source||c("caps_root118_excluded").source_pin).git_blob==="6cdf6103d80f859e77a1663a9ff27167d67b7108");
 ck("full45 cover phase53 is second conjunct",canon(c("caps_full45_cover").type).includes(".take 7∈live45 ∧ (rows.getD (b+53) []).take 5∈fullAt53"));
 for(const n of ["caps_head27_cover","caps_pending_third_one_cover"]){
  ck("three-conjunct phase53 position "+n,canon(c(n).type).includes(".take 10∈Terminal22Selected16CodeOneThirdThrough45.live36 ∧ (rows.getD (b+45) []).take 7∈live45 ∧ (rows.getD (b+53) []).take 5∈fullAt53"));
 }
 ck("gate filtered fresh alternative retained",o("caps_gate_filtered_code_one_fresh").type.includes("members (Terminal22Selected16Fresh.forcedTree 22 1)"));
 ck("gate filtered contradiction only pending branch",canon(o("caps_gate_filtered_code_one_fresh").body).includes("· exact hFresh · exact False.elim (caps_full53_excluded width rows hc b hb (by omega) hPending.2.2)"));
 for(const n of ["caps_pending_third_one_excluded","caps_gate_filtered_code_one_fresh"]){
  ck("code1 equation explicit "+n,canon(o(n).type).includes("(hcode : 1= highCarry (b+22)"));
 }
 ck("forestBoolean bridge exact called theorem",c("forest_contains_mem").type.includes("forestContains q f = true → q ∈ forestMembers f"));
 ck("first provider uses forestBoolean bridge",o("caps_earlier_matched_excluded").body.includes("forest_contains_mem")&&o("caps_earlier_matched_excluded").body.includes("List.all_eq_true.mp earlier_provider"));
 ck("three-way source partition all branches retained",canon(o("caps_phase45_unmatched_or_phase53").body).includes("rcases hpart with hOld | hPending | hNew"));
 for(const n of ["saved_counts","partition","earlier_provider","pending_provider","unmatched_subset"]){
  ck("ordinary finite decide only "+n,canon(o(n).body)==="by decide");
 }
 return{schema:"p196-fresh43-actual-contract-independent-comparison-v1",status:"PASS_SOURCE_MATHEMATICS_NATIVE_PENDING",counts:{checked_actual_theorems:9,finite_theorems:5,checks:checks.length},checks,qualification:{theorem_elaboration:"NOT_INVOKED",finite_decisions:"NOT_EVALUATED_BY_REVIEWER",late47_peer:"aa9c7b04ecd8c073732205649e63c68ee82eb40e",fresh51_peer:"d7cc380b0e3080c0d69eb7e0ca8044daacfafe68",profile7_independent_peer:"PENDING_FRONTIER_REVIEW"}};
}

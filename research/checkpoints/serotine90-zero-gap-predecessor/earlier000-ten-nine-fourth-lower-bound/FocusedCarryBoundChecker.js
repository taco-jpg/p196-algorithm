function FocusedCarryBoundAPICheck(input,U){
 const body=role=>input.bodies.find(x=>x.role===role).body;
 const norm=s=>s.replace(/\s+/g,"");
 const foundation=body("foundation_provider"),source=body("source");
 const declaration="theorem carry_bounded (q : Nat → Nat) (L : Nat) (hq : ∀ i, i < L → q i ≤ 18) : ∀ i, i ≤ L → carry q i ≤ 1 := by";
 const calls=["carry_bounded v L hv.2.2.1 (L - 4) (Nat.sub_le L 4)","carry_bounded r L hr.2.2.1 (L - 4) (Nat.sub_le L 4)"];
 const identities=["source","audit","foundation_provider"].map(role=>{const row=input.bodies.find(x=>x.role===role),p=U.rawIdentity(U.utf8Encode(row.body));return{role,git:p.computed_git_blob,ok:p.computed_git_blob===(row.record.git_blob||row.record.sha)&&p.sha256===row.record.sha256&&p.bytes===row.record.bytes};});
 const checks=[
 {id:"three_declaration_binders_plus_two_result_arguments",status:norm(foundation).includes(norm(declaration))?"PASS":"FAIL",details:{declaration_binders:3,forall_index_arguments:1,implication_proof_arguments:1,total_application_arguments:5}},
 {id:"both_physical_bound_calls_supply_all_five_arguments",status:calls.every(x=>norm(source).includes(norm(x)))?"PASS":"FAIL",details:calls},
 {id:"frozen_source_audit_provider_unchanged",status:identities.every(x=>x.ok)?"PASS":"FAIL",details:identities}
 ];
 return{schema:"p196-fourth-lower-bound-focused-observer-correction-v1",scope:"ONLY_THE_FAILED_API_ARITY_OBSERVER",first_full_result:"49ee590adfbb3bc1fae0ad1889f9d4f711be22df",checks,pass_count:checks.filter(x=>x.status==="PASS").length,fail_count:checks.filter(x=>x.status==="FAIL").length,source_edits:0,audit_edits:0,native_invocations:0,full_comparison_rerun:false};
}

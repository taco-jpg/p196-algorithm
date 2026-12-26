function reviewMirroredSeventeenNine(X,B,accepted,M,sha,git) {
  const checks=[]; const check=(name,condition,detail)=>{checks.push({name,pass:!!condition,detail});if(!condition)throw Error("Author source check failed: "+name);};
  const bytes=t=>unescape(encodeURIComponent(t)).length;
  check("new_module_name",X.module==="P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming");
  check("one_public_endpoint",(B.source.match(/^theorem /gm)||[]).length===1);
  check("only_foundation_import",(B.source.match(/^import .+$/gm)||[]).join("\n")==="import P196.Foundations.LychrelDigitSums");
  check("no_proof_placeholders",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(B.source+"\n"+B.audit));
  check("complete_thirty_three_argument_call",B.names.length===33&&B.audit.includes(X.name+" "+B.names.join(" ")+")"));
  const oldName="theorem physical_seventeen_nine_incoming";
  const start=accepted.indexOf(oldName);check("accepted_old_declaration_found",start>=0);
  const oldHeader=accepted.slice(start+oldName.length,accepted.indexOf(" :\n",start)).trim();
  const expectedOld=X.args.replace("(hTL : carry (nextColumns u L) (m+1)=1)","(hTL : carry (nextColumns u L) (m+1)=0)").replace("(hTB : carry (nextColumns u L) (L-(m+1))=0)","(hTB : carry (nextColumns u L) (L-(m+1))=1)").replace("(hRL : carry (nextColumns (nextColumns u L) L) (m+1)=0)","(hRL : carry (nextColumns (nextColumns u L) L) (m+1)=1)").trim();
  check("public_arguments_exact_except_three_carry_ports",oldHeader===expectedOld);
  for(const [name,body] of Object.entries(X.copied)) check("accepted_private_body_"+name,accepted.includes(body));
  check("no_extra_nine_or_selected_q_premise",!/\bu k=9|Q k=|\(hAllowed/.test(X.args));
  check("public_proof_has_no_omega",!/\bomega\b/.test(X.proof));
  check("all_seven_rows_expanded_in_audit",!B.audit.includes("MirroredSeventeenRows (")&&(B.expanded.match(/\(u k\)=/g)||[]).length===7);
  check("no_loss_of_four_incoming_profiles",[["9","1","11","0"],["12","4","14","1"],["13","5","15","1"],["14","6","16","1"]].every(([u,e,a,l])=>X.goal.includes("u k="+u+" ∧ e k="+e+" ∧ a k="+a+" ∧ carry u (k+1)="+l)));
  check("q_refinement_is_conclusion_implication",X.goal.includes("((Q k=9 ∨ Q k=10 ∨ Q k=11 ∨ Q k=14) →"));
  check("actual_growth_source_calls",X.proof.includes("growth_identity a A k ha hag hk0 hkA")&&X.proof.includes("growth_identity e E k he heg hk0 hkE"));
  check("actual_reflection_and_nongrowth_emissions",["back_equation u L k hu hk","back_equation T L k hTAdm hk","back_equation R L k hRAdm hk","folded_emission_no_overflow u L k hk hu.2.2.2.1 hU0","folded_emission_no_overflow T L k hk hTAdm.2.2.2.1 hTNG","folded_emission_no_overflow R L k hk hRAdm.2.2.2.1 hRNG"].every(t=>X.pointProof.includes(t)));
  check("recorded_local_model_scope",M.status==="COMPUTATIONAL_LOCAL_IMPLICATION_NOT_ORBIT_MEMBERSHIP"&&M.assignments===84&&M.distinct_rows===21&&M.profiles.length===4&&M.selected_q_rows.length===7);
  const rowNames=["x","t","r","q","eta","theta","phi","ul","tl","rl"];
  for(let i=0;i<M.selected_q_rows.length;i++){const z=M.selected_q_rows[i];const vals=[z.u,z.t,z.r,z.q,z.eta,z.theta,z.phi,z.un,z.tn,z.rn];check("model_row_"+i+"_literal_in_type",X.rows.includes("("+rowNames.map((n,j)=>n+"="+vals[j]).join(" ∧ ")+")"));}
  check("supported_classical_contradiction_api",!B.source.includes("by_contra")&&B.source.includes("apply Classical.byContradiction\n    intro hSmall"));
  check("ordinary_kernel_decide_only",X.scalarRows.includes("all_goals first | decide | omega")&&!B.source.includes("native_decide"));
  check("scope_no_global_resolution_claim",!/\borbit196\b|\bisPalindrome\b|\bFalse\b/.test(B.public_statement));
  check("explicit_source_axiom_command",B.source.endsWith("#print axioms "+X.module+"."+X.name+"\n"));
  check("complete_audit_axiom_command",B.audit.endsWith("#print axioms "+X.module+"."+X.name+"\n"));
  return {schema:"p196-mirrored-seventeen-nine-author-source-review-v1",status:"SOURCE_ONLY_UNCOMPILED",checks,checks_passed:checks.length,module:X.module,endpoint:X.name,public_arguments:B.names,source:{bytes:bytes(B.source),sha256:sha(B.source),git_blob:git(B.source)},audit:{bytes:bytes(B.audit),sha256:sha(B.audit),git_blob:git(B.audit)},native:{compile:false,replay:false,full_type_audit:false},limitations:["Local scalar calculation does not establish actual history realizability or entry from 196.","This author review is not Lean verification.","Four incoming profiles and seven selected-Q rows are retained without a new U=9 premise."]};
}

function checkLowerFourteenReturn(files,H){
 const {declaration}=new Function(files["ASSEMBLY_UTILS.js"])();
 const records=[],check=(name,x)=>records.push({name,pass:!!x});
 const source=files["LowerZeroExitLowerFiniteReturn.lean"],audit=files["LowerZeroExitLowerFiniteReturnAudit.lean"];
 const m=JSON.parse(files["SOURCE_CONSTRUCTION.json"]),pm=JSON.parse(files["reference/PARENT_SOURCE_CONSTRUCTION.json"]);
 const PN="same_u26_nine_one_fourteen_lower_zero_exit_matched_fourteen";
 const AN="same_u26_nine_one_fourteen_lower_zero_exit_lower_finite_return";
 const names=["same_zero_exit_fourteen_lower_successor","same_zero_exit_fourteen_lower_finite_return",AN];
 const parent=declaration(files["reference/PARENT_SOURCE.lean"],PN),parentLiteral=declaration(files["reference/PARENT_LITERAL_AUDIT.lean"],"literal_"+PN);
 const actual=declaration(source,AN),literalActual=declaration(audit,"literal_"+AN);
 check("source_identity",JSON.stringify(H.fingerprint(source))===JSON.stringify(m.source));
 check("audit_identity",JSON.stringify(H.fingerprint(audit))===JSON.stringify(m.audit));
 check("actual_51_arguments",actual.args.length===51&&JSON.stringify(actual.args)===JSON.stringify(parent.args));
 check("actual_telescope_exact",actual.telescope===parent.telescope&&literalActual.telescope===parent.telescope);
 check("complete_parent_source_conclusion",actual.conclusion.startsWith("("+parent.conclusion+") ∧"));
 check("complete_parent_literal_conclusion",literalActual.conclusion.startsWith("("+parentLiteral.conclusion+") ∧"));
 check("whole_existing_witness_extension",m.new_witness_extension.startsWith(pm.new_witness_extension+" ∧"));
 check("unchanged_returned_eight_guards",files["ACTUAL_PROOF.lean.txt"].includes("intro headNotEight pTen qEleven uSixteen qTen zeroAt34 lower36 lower37"));
 check("same_primary_witness",files["ACTUAL_PROOF.lean.txt"].includes("previous.2 headNotEight pTen qEleven uSixteen qTen zeroAt34 lower36 lower37")&&files["ACTUAL_PROOF.lean.txt"].includes("refine ⟨j,base,after,inner,bound,matchAt,pBase,uBase,backAt,lowAfter,word,run,runU,"));
 check("same_secondary_exit",files["ACTUAL_PROOF.lean.txt"].includes("obtain ⟨k,afterK,insideK,runK,stateK,matchedAtK⟩ := matchedExit long four uFour uNine")&&files["ACTUAL_PROOF.lean.txt"].includes("refine ⟨k,afterK,insideK,runK,stateK,matchedAtK,?_⟩"));
 check("matched_zero_parent_result_retained",m.new_guarded_consequence.includes("U k = 14 → Matched A V k 0 →"));
 check("lower_branch_guard_is_conclusion",m.new_guarded_consequence.includes("U k = 14 → LowerMismatch A V k →"));
 check("new_return_index_alpha_renamed",m.new_guarded_consequence.includes("∃ r nextBase, k + 1 < r")&&m.new_guarded_consequence.includes("V - r < V - k"));
 check("free_return_carry_bits_retained",m.free_return_carry_bits_retained===true&&m.new_guarded_consequence.includes("carry (R U L) (L - (r + 1))"));
 check("no_new_actual_premises",m.additional_actual_premises.length===0);
 check("other_exit_branches_retained",m.other_zero_exits_17_and_18_retained===true&&m.all_unselected_lower_mismatches_retained===true);
 for(const [i,n]of names.entries()){
  const d=declaration(source,n),a=declaration(audit,"literal_"+n);
  check("arity_"+n,d.args.length===[26,27,51][i]&&a.args.length===d.args.length);
  check("source_query_"+n,source.includes("#print axioms "+n+"\n"));
  check("literal_query_"+n,audit.includes("#print axioms literal_"+n+"\n"));
  if(i<2){const x=m.generic_interfaces[n];check("literal_complete_"+n,a.telescope===x.literal_telescope&&a.conclusion===x.literal_conclusion);}
 }
 const copy=JSON.parse(files["PRIVATE_COPY_BINDINGS.json"]);
 check("eight_exact_private_declarations",copy.exact_declarations===8);
 for(const span of copy.spans){
  check("exact_copy_"+span.name,source.includes(span.text)&&files[span.source.file].includes(span.text)&&JSON.stringify(H.fingerprint(span.text))===JSON.stringify(span.binding));
 }
 check("finite_exit_public_27_api",declaration(files["reference/CHECKED_FINITE_EXIT_SOURCE.lean"],"same_lower_nine_has_finite_matched_exit").args.length===27);
 check("current_ancestor_public_31_api",declaration(files["reference/CURRENT_ANCESTOR_FILTER_SOURCE.lean"],"same_matched_lower_high_triple_impossible").args.length===31);
 check("exact_finite_exit_invocation",files["GENERIC_PROOFS.lean.txt"].includes("same_lower_nine_has_finite_matched_exit A P U V W L (i + 1)"));
 check("existing_ancestor_exclusion_invoked",files["GENERIC_PROOFS.lean.txt"].includes("same_matched_lower_high_triple_impossible A P U V W L j base"));
 check("terminal_width_derived",files["NEW_PRIVATE_HELPERS.lean.txt"].includes("have atEnd : i + 1 = V")&&files["NEW_PRIVATE_HELPERS.lean.txt"].includes("have firstFive : U 1 = 5")&&files["NEW_PRIVATE_HELPERS.lean.txt"].includes("rw [tailUIndex] at uHigh"));
 check("known_core_induction_api",files["GENERIC_PROOFS.lean.txt"].includes("induction n using Nat.strongRecOn with"));
 check("no_new_future_C_premise",m.low_C_premise_added===false&&!files["GENERIC_PROOFS.lean.txt"].includes("Frame "));
 check("no_sorry_or_axiom_declaration",!/^\s*(?:axiom|opaque)\s/m.test(source)&&! /\b(?:sorry|admit)\b/.test(source));
 const peer=JSON.parse(files["reference/PARENT_GENUINE_SOURCE_REVIEW.json"]);
 check("genuine_current_parent_review",peer.candidate.commit===m.parent_candidate&&peer.status==="PASS_INDEPENDENT_ROOT_MATCHED_FOURTEEN_SOURCE_REVIEW_UNCOMPILED"&&peer.native_runs===0);
 const scalar=JSON.parse(files["CURRENT_SCALAR_DATA.json"]);
 check("new_scalar_records_only",scalar.checks===28&&scalar.failed===0&&scalar.old_scalar_suites_rerun===0);
 check("source_only_scope",m.status==="SOURCE_ONLY_UNCOMPILED"&&m.native_calls===0&&m.global_closure===false&&m.P196==="UNDECIDED");
 return {schema:1,status:records.every(x=>x.pass)?"PASS_CURRENT_SOURCE_DATA":"FAIL",checks:records.length,failed:records.filter(x=>!x.pass).length,records,old_suites_rerun:0,native_calls:0};
}
return {checkLowerFourteenReturn};

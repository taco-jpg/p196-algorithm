
function verifyTenFiveNineEighteen(input){
 const checks=[],ok=(id,pass,detail)=>{checks.push({id,pass,detail});if(!pass)throw Error(id);};
 const source=input.source,api=JSON.parse(input.api);
 ok("six_ordered_public_declarations",JSON.stringify([...source.matchAll(/^theorem (\S+)/gm)].map(x=>x[1]))===JSON.stringify(input.names),input.names);
 ok("two_frozen_growing_imports",JSON.stringify([...source.matchAll(/^import (\S+)/gm)].map(x=>x[1]))===JSON.stringify(["P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes","P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth"]),api.direct_imports);
 for(let i=0;i<input.names.length;i++){
  const name=input.names[i],header=input.headers[i];
  ok("complete_public_header_"+i,source.includes(header+" := "+input.proofs[i])&&api.endpoints[i].full_type===header,{name,arguments:input.counts[i]});
  ok("complete_imported_audit_"+i,input.audit.includes(header.replace("theorem "+name,"example")+" := by\n  exact "+name+" "+input.argument_names[i].join(" ")),input.argument_names[i]);
  ok("argument_count_"+i,input.argument_names[i].length===input.counts[i]&&api.endpoints[i].explicit_arguments===input.counts[i],input.counts[i]);
 }
 ok("full_literal_types_artifact",input.full_types===input.headers.join("\n\n")+"\n",54);
 ok("source_prints_exactly_six",JSON.stringify([...source.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]))===JSON.stringify(input.names),6);
 ok("imported_prints_exactly_six",JSON.stringify([...input.audit.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]))===JSON.stringify(input.names.map(n=>input.module+"."+n)),6);
 ok("only_ordinary_source",!/\b(sorry|admit|axiom|unsafe|native_decide|elab|macro)\b/.test(source)&&!/\b(by_contra|congrArg2)\b/.test(source),"No proof holes, new axioms, meta commands, or known unavailable tactics.");
 ok("NG_checkpoint_bodies_preserved",[0,1].every(i=>input.ng_checkpoint.includes(input.headers[i]+" := "+input.proofs[i])&&source.includes(input.headers[i]+" := "+input.proofs[i])),[9,9]);
 ok("actual_cell_accepted_sources",source.includes("(folded_carry_transition q L i hi hq.2.2.2.1).2.symm")&&source.includes("(folded_emission_no_overflow q L i hi hq.2.2.2.1 hNG).symm"),"Actual SAME q,L,i carry recurrence and emission");
 ok("all_active_four_indices_guarded",input.proofs.slice(0,2).every(p=>[1,2,3].every(i=>p.includes("have hi"+i+" : "+i+" < L := by omega"))),[0,1,2,3]);
 ok("all_reflected_indices_normalized",input.proofs.slice(0,2).every(p=>[1,2,3].every(i=>p.includes("have ix"+i+" : L - 1 - "+i+" = L - "+(i+1)+" := by omega"))),"L-1-i = L-(i+1)");
 ok("first_inverse_nine_or_fourteen_kept",input.proofs[0].includes("q 2 = 9 ∨ q 2 = 14")&&input.proofs[0].includes("rcases hq2 with h29 | h214"),"Both output9 alternatives retained before output18");
 ok("common_scalar_eighteen_contradiction",input.proofs[0].includes("scalar_zero_one_eighteen_impossible")&&input.proofs[1].includes("scalar_zero_one_eighteen_impossible"),"low0/high1 cannot emit18");
 ok("second_inverse_exact_coefficients",input.proofs[1].includes("q 0 = 2")&&input.proofs[1].includes("q 1 = 11")&&input.proofs[1].includes("q 2 = 6"),[2,11,6]);
 ok("growing_five_two_public_reuse",input.proofs[2].includes("growing_five_two_impossible q L hq (by omega) hG h0 h1"),"Frozen25137 full7");
 ok("growing_eight_prefix_public_reuse",input.proofs[3].includes("growing_outer_ten_eight_prefix_restriction")&&input.proofs[3].includes("(Or.inl h1) (Or.inr h2) (Or.inr h3)"),"Frozenf04 full9");
 ok("source_width_three_actual_symmetry",input.proofs[3].includes("have hL3 : L = 3")&&input.proofs[3].includes("columnSum_symmetric (extended q L) (L + 1) 0"),"Target width4, no out-of-range source coefficient");
 ok("both_clock_width_guards_exact",[2,3].every(i=>input.headers[i].includes("(hW : 4 ≤ nextWidth q L)")),"No stronger caller width premise");
 ok("SAME_canonical_transport",source.includes("(ReverseAddInverse.same_width_step_eq_iff_pair_sums\n      (step n) (step n) d e L hd he).mp rfl")&&source.includes("(hsame i hi).trans (hrep i hi)"),"Complete supplied-target pair equality");
 ok("two_actual_numeric_predecessors",input.proofs[4].includes("canonical_step_pair_predecessor (step n) d L hn1 hd")&&input.proofs[4].includes("canonical_step_pair_predecessor n a V hn ha"),"Middle target is exact step n");
 ok("nongrowth_width_transport",input.proofs[4].includes("have hVL : V = L")&&input.proofs[4].includes("simpa [nextWidth, hNG] using hW"),"All four prior coefficients stay active");
 ok("actual_time_threshold_two",input.headers[5].includes("(hk : 2 ≤ k)")&&input.proofs[5].includes("Canonical (step (step (orbit 196 k))) d L"),"Actual two earlier iterates, no caller ancestry premise");
 let forward=input.ng_checkpoint;
 for(const s of input.source_stages){ok("source_forward_stage_"+s.stage,forward.slice(s.character_offset,s.character_offset+s.before.length)===s.before,s.label);forward=forward.slice(0,s.character_offset)+s.after+forward.slice(s.character_offset+s.before.length);}
 ok("whole_source_forward",forward===source,input.source_stages.length);
 let reverse=source;
 for(const s of [...input.source_stages].reverse()){if(reverse.slice(s.character_offset,s.character_offset+s.after.length)!==s.after)throw Error("inverse span");reverse=reverse.slice(0,s.character_offset)+s.before+reverse.slice(s.character_offset+s.after.length);}
 ok("whole_source_inverse",reverse===input.ng_checkpoint,input.source_stages.length);
 return{schema:"p196-ten-five-nine-eighteen-author-source-checks-v1",status:"PASS",check_count:checks.length,checks,full_argument_counts:input.counts,full_argument_total:input.counts.reduce((a,b)=>a+b,0),native_actions:0,census_runs:0,kernel_verification:"PENDING"};
}

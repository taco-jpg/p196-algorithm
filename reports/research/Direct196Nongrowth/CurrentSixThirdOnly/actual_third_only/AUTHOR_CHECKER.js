function runFirstExclusion(I){
 const H=new Function(I.hash_helper)(),P=new Function(I.parser+";return {declaration,firstConj};")();
 const build=new Function(I.parser+"\n"+I.builder+";return I=>buildFirstExclusion(declaration,I);")();
 const out=build(I.build_inputs),checks=[];
 const compact=s=>s.replace(/\s/g,""),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function check(name,pass,details){checks.push({name,pass:!!pass,...(details===undefined?{}:{details})});}
 function splitAnd(s){const out=[];let d=0,last=0;for(let i=0;i<s.length;i++){if("([".includes(s[i]))d++;if(")]".includes(s[i]))d--;if(s[i]==="∧"&&d===0){out.push(s.slice(last,i).trim());last=i+1;}}out.push(s.slice(last).trim());return out;}
 const names=["actual196_first_family_exclusion","actual196_current_six_third_only","actual196_current_six_third_only_direct"];
 const ds=names.map(n=>P.declaration(out.source,"theorem "+n));
 const examples=out.audit.split("\nexample\n").slice(1).map(s=>P.declaration("example\n"+s,"example"));
 const parent=P.declaration(I.build_inputs.parent_source,"theorem actual196_first_older_rank_three");
 const parentAudit=P.declaration(I.build_inputs.parent_audit,"example");
 check("source_reconstructed_exact",out.source===I.snapshot.source);
 check("literal_audit_reconstructed_exact",out.audit===I.snapshot.audit);
 check("full3_endpoint_arities",eq(ds.map(d=>d.args.length),[24,24,6])&&examples.length===3);
 for(let i=0;i<3;i++){
  check("literal_imported_domain_"+names[i],eq(ds[i].groups,examples[i].groups));
  check("literal_imported_application_"+names[i],out.audit.includes("exact P196.Direct196Nongrowth.ActualElevenCurrentSixThirdOnly."+names[i]));
 }
 for(let i=0;i<2;i++)check("unchanged_original24_"+names[i],eq(ds[i].groups,parent.groups));
 check("direct6_no_ancestor_premises",eq(ds[2].args,["t","d","L","hd","hL","hCurrent"]));
 check("whole_rank3_parent_retained",P.firstConj(ds[0].result).first===parent.result);
 check("whole_rank3_literal_audit_retained",P.firstConj(examples[0].result).first===parentAudit.result);
 for(let i=1;i<3;i++)check("complete_result_literal_"+names[i],compact(ds[i].result)===compact(examples[i].result));
 check("first_result_has_only_existing_conclusion_guards",compact(P.firstConj(ds[0].result).tail)===compact("∧ "+out.exclusion));
 check("third_result_exact",compact(ds[1].result)===compact(out.third));
 check("direct_result_exact",compact(ds[2].result)===compact(out.directResult));
 let projected=parent.result;for(let i=0;i<4;i++)projected=P.firstConj(projected).first;
 const original=P.declaration(I.contexts.original_forks.content,"theorem actual196_older_incoming_forks");
 check("exact_four_parent_projections_to_accepted_original",compact(projected)===compact(original.result));
 check("actual_branch_witness_from_original_record",out.source.includes("have hOld := hParent.1.1.1.1")&&out.source.includes("obtain ⟨j,J,hj,hBranches⟩ := hOld.2.2"));
 check("same_j_k_p_selected_once",out.source.includes("obtain ⟨k,K,_hOldK,p,P,hOldP,hFixed⟩ := hParent.2 j J hj hFirst"));
 const oldPF=splitAnd(I.old_p_record),fixed=splitAnd(I.rank3_addition);
 check("oldP_canonical_at_t_minus8",compact(oldPF[0])===compact("Canonical (orbit 196 (t-8)) p P"));
 check("oldP_third_conj_is_width8",compact(oldPF[2])===compact("8≤P"));
 check("rank3_fixed_record_has7_conjuncts",fixed.length===7&&fixed[6].includes("r = 6 → columnSum d L 5 = 14 →"));
 check("sixfold_second_projection_targets_guard",out.source.includes("hFixed.2.2.2.2.2.2 hrSix hD5"));
 check("two_original_P6_words_excluded",I.contexts.six_source.content.includes("wordPrefix (columnSum d L) 6 ≠ [15,7,6,4,9,10] ∧")&&I.contexts.six_source.content.includes("wordPrefix (columnSum d L) 6 ≠ [15,7,6,4,9,11]"));
 const small=P.declaration(I.contexts.six_source.content,"theorem actual196_no_surviving_first_six");
 check("exact_full5_small_supplier",eq(small.args,["t","d","L","hd","hL"]));
 check("small_supplier_applied_to_same_actualP",out.source.includes("FirstOlderSixPrefixObstruction.actual196_no_surviving_first_six\n        (t-8) p P hOldP.1 (by omega)")&&out.source.includes("have hP8 : 8≤P := hOldP.2.2.1"));
 check("both_correlated_rows_rejected",out.source.includes("exact hCuts.1 hSix.2.2.2")&&out.source.includes("exact hCuts.2 hFifteen.2.2.2"));
 check("first_vs_older_branch_collision_is11_vs14",out.source.includes("change columnSum c C 1=11 at hFirstOne")&&(out.source.match(/change columnSum c C 1=14 at hOtherOne/g)||[]).length===2&&11!==14);
 check("third_corollary_uses_exact_existing_split",out.source.includes("ActualElevenCurrentSixMinimumWidth.actual196_current_six_width_and_older_split")&&out.source.includes("rcases hResult.2.1 with hFirst | hThird"));
 check("third_width_from_existing_same_third_case",out.source.includes("exact ⟨hThird,hResult.2.2 hThird⟩"));
 check("first_disjunct_closed_by_new_actual24_result",out.source.includes("False.elim (hExclusion.2 hrSix hD5 hFirst)"));
 const directPrefix=I.prior_direct_proof.replace(/^\s*:= by\n/,"").split("  have hAll :=")[0];
 check("direct_five_row_construction_exact_reuse",I.build_inputs.direct_prefix===directPrefix);
 for(let k=1;k<=5;k++)check("construct_actual_predecessor_t_minus"+k,I.build_inputs.direct_prefix.includes("canonical_exists (orbit 196 (t-"+k+")) (orbit_positive 196 (by decide) _)"));
 for(let k=0;k<6;k++)check("direct_current_literal_projection_"+k,I.build_inputs.direct_prefix.includes("congrArg (fun w : Word => w["+k+"]!) hCurrent"));
 check("direct_same_c_width_and_prefix_returned",out.source.includes("exact ⟨hResult.2,c,C,hc,hLC,hResult.1⟩"));
 check("direct_width_equality_from_accepted_original",out.source.includes("ActualElevenOlderIncomingForks.actual196_older_incoming_forks")&&out.source.includes("hLC,_hClock5,_hQuad⟩ := hOlder.1.1"));
 check("no_new_orbit_census_or_numeric_enumeration",!out.source.includes("rankTree")&&!out.source.includes("native_decide")&&!out.source.includes("orbit 196 100"));
 check("no_unsafe_or_unjustified_placeholders",![out.source,out.audit].some(s=>/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s)));
 check("exact_three_imports",(out.source.match(/^import /gm)||[]).length===3);
 check("three_complete_axiom_audit_targets",names.every(n=>out.source.includes("#print axioms "+n)&&out.audit.includes("#print axioms P196.Direct196Nongrowth.ActualElevenCurrentSixThirdOnly."+n)));
 check("no_duplicate_proof_marker",!/:= by\s*:= by/.test(out.source));
 for(const [name,c]of Object.entries(I.contexts)){const p=H.textPin(c.content);check("exact_context_"+name,["bytes","sha256","git_blob"].every(k=>p[k]===c[k]));}
 for(const [name,pin]of Object.entries(I.current_pins)){const p=H.textPin(I.snapshot[name]);check("frozen_"+name,["bytes","sha256","git_blob"].every(k=>p[k]===pin[k]));}
 const findings=[
 "SOURCE_ONLY_UNCOMPILED; no native admission is claimed.",
 "This module adds three complete endpoints with public arities24,24,6.",
 "The first endpoint preserves the entire rank3 parent and its literal expanded audit.",
 "All original24 input types and guards remain unchanged.",
 "The accepted original fork result is exactly the fourth first-conjunct projection.",
 "The same j/J selects the already retained k/K and p/P; no replacement witness appears.",
 "The full5 small supplier applies to actual p/P at t-8 using only its canonical record and P>=8.",
 "Both correlated P6 alternatives are contradicted independently, retaining both F5 cases through the contradiction.",
 "The competing older branch has second coefficient14, while the hypothesized first prefix has11.",
 "The current-six third-only corollary applies the existing combined split to the same24 inputs.",
 "Its third width17 conclusion is obtained from that same third branch.",
 "The direct6 endpoint copies the previously reviewed five canonical-row construction exactly.",
 "The returned actual c/C is that same constructed t-5 witness; L=C+3 comes from the accepted original fork theorem.",
 "No new finite inverse certificate, numeric census or carry classification is authored in this composition.",
 "Previously completed386+26 and238+22 reviews are reused; the separate six-node supplier awaits its new independent review.",
 "Frozen15/full18, accepted258 and all native/original ownership remain unchanged."
 ];
 const report={schema:"p196-first-family-exclusion-author-report-v1",status:"AUTHOR_SOURCE_COMPOSITION_PASS_NATIVE_PENDING",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,findings_count:findings.length,endpoints:out.endpoints,checks,findings,reused_reviews:I.reused_reviews,source_pins:I.current_pins,scope:{native:0,host:0,provider_original:0,refs:0,fixed_native_closure_unchanged:true}};
 return{source:out.source,audit:out.audit,report:JSON.stringify(report,null,2)+"\n"};
}

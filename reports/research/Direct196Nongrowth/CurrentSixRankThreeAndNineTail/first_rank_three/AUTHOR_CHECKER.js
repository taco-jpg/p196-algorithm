function runFirstRankThree(I){
 const H=new Function(I.hash_helper)();
 const P=new Function(I.parser+";return {declaration,firstConj};")();
 const pred=new Function(I.inverse_program+";return predecessorRows;")();
 const detailed=new Function(I.detailed_inverse_program+";return prefixPaths;")();
 const short5=new Function(I.rank_program+";return short5;")();
 const buildGeneric=new Function(I.generic_builder+";return buildFirstRankThreeGeneric;")();
 const buildActual=new Function(I.parser+"\n"+I.actual_builder+";return J=>buildRankThreeActual(declaration,firstConj,J);")();
 const checks=[];function check(name,condition,details){checks.push({name,pass:!!condition,...(details===undefined?{}:{details})});}
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const key=w=>w.join(",");
 const uniq=ws=>[...new Map(ws.map(w=>[key(w),w])).values()].sort((a,b)=>key(a).localeCompare(key(b)));
 const nodes=I.data.selected_certificate;
 const byKey=new Map(nodes.map(n=>[key(n.word),n]));
 check("exact51_distinct_certificate_nodes",nodes.length===51&&byKey.size===51);
 check("exact18_distinct_input_roots",I.data.original_roots.length===18&&new Set(I.data.original_roots.map(key)).size===18);
 check("exact17_cut_roots_and_one_survivor",I.data.cut_roots.length===17&&I.data.original_roots.filter(w=>!I.data.cut_roots.some(r=>equal(w,r))).length===1&&equal(I.data.remaining_five,[15,7,6,4,9]));
 let edges=0;
 for(const n of nodes){
  const rows=pred(n.word),other=detailed(n.word);
  const actual=uniq(rows.map(x=>x.q)),expected=uniq(n.predecessors.map(s=>s.split(",").map(Number)));
  check("complete_inverse_"+key(n.word),equal(actual,expected),{actual,rank:n.rank});edges+=actual.length;
  check("two_independent_enumerators_"+key(n.word),equal(actual,uniq(other.map(x=>x.word)))&&equal([...new Set(rows.map(x=>x.clock+":"+key(x.q)))].sort(),[...new Set(other.map(x=>x.clock+":"+key(x.word)))].sort()));
  check("strict_rank_descent_"+key(n.word),Number.isInteger(n.rank)&&n.rank>=0&&actual.every(w=>byKey.has(key(w))&&byKey.get(key(w)).rank<n.rank));
  check("actual_short_width_conflict_"+key(n.word),n.word.length===5&&n.word.every(x=>Number.isInteger(x)&&x>=0&&x<=18)&&short5(n.word));
 }
 for(const w of I.data.cut_roots)check("initial_rank_bound_"+key(w),byKey.has(key(w))&&byKey.get(key(w)).rank<=3);
 const rootSurvivors=I.data.original_roots.filter(w=>!byKey.has(key(w)));check("remaining_five_exact",equal(rootSurvivors,[[15,7,6,4,9]]));
 const generic=buildGeneric(nodes,I.data.original_roots);
 const actual=buildActual(I.actual_build_input);
 check("generic_source_reconstruction",generic===I.snapshot.generic_source);
 check("actual_source_reconstruction",actual.source===I.snapshot.actual_source);
 check("actual_audit_reconstruction",actual.audit===I.snapshot.actual_audit);
 const gd=P.declaration(generic,"theorem numeric_after_four_excludes");
 const ga=P.declaration(I.snapshot.generic_audit,"example");
 const ad=P.declaration(actual.source,"theorem actual196_first_older_rank_three");
 const aa=P.declaration(actual.audit,"example");
 const parent=P.declaration(I.actual_build_input.parent_source,"theorem actual196_first_older_rank_two");
 const parentAudit=P.declaration(I.actual_build_input.parent_audit,"example");
 const compact=s=>s.replace(/\s/g,"");
 check("generic_full8_domain",gd.args.length===8&&equal(gd.args,["n","t","hn","ht","d","L","hd","hL"])&&equal(gd.groups,ga.groups));
 check("actual_full24_unchanged_domain",ad.args.length===24&&equal(ad.groups,parent.groups)&&equal(ad.groups,aa.groups));
 const expectedGenericAudit=gd.result.replace(/\bcutRoots\b/g,"("+JSON.stringify(I.data.cut_roots)+" : List Word)");
 check("generic_imported_audit_literal17",compact(ga.result)===compact(expectedGenericAudit));
 check("entire_parent_retained",P.firstConj(ad.result).first===parent.result);
 check("entire_literal_parent_audit_retained",P.firstConj(aa.result).first===parentAudit.result);
 check("source_same_j_k_p_tail_extended_once",ad.result.includes("("+parent.result+")")&&actual.source.includes("obtain ⟨k,K,hOldK,p,P,hOldP⟩ := hParent.2 j J hj hFirst")&&actual.source.includes("⟨k,K,hOldK,p,P,hOldP,hPPrefix"));
 check("same_old_records_preserved",actual.source.includes("have hOldKFields := hOldK")&&actual.source.includes("have hOldPFields := hOldP")&&actual.source.includes("have hFirstFields := hFirst"));
 check("generic_reuses_accepted_rank_theorem",generic.includes("EarlierFiveAncestryCuts.numeric_time_le_rank")&&!generic.includes("theorem numeric_time_le_rank")&&!generic.includes("theorem conflict_width"));
 check("ordinary_decide_only",![generic,actual.source,I.snapshot.generic_audit,actual.audit].some(s=>/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(s)));
 check("exact2_public_endpoints",(generic.match(/^theorem /gm)||[]).length===1&&(actual.source.match(/^theorem /gm)||[]).length===1);
 const treeRows=[...generic.matchAll(/RankTree.node (\d+) (\[[0-9,]+\]) (\d+)/g)].map(m=>({pivot:Number(m[1]),word:JSON.parse(m[2]),rank:Number(m[3])}));
 check("all51_tree_entries_exact",treeRows.length===51&&treeRows.every(n=>byKey.has(key(n.word))&&byKey.get(key(n.word)).rank===n.rank&&n.pivot===n.word.reduce((a,d)=>19*a+d,1)));
 const rowProofs=[...generic.matchAll(/checkRow rankTree SevenColumn.prefixPredecessors (\[[0-9,]+\]) (\d+) = true/g)].map(m=>({word:JSON.parse(m[1]),rank:Number(m[2])}));
 check("all51_individual_complete_row_proofs",rowProofs.length===51&&rowProofs.every(n=>byKey.has(key(n.word))&&byKey.get(key(n.word)).rank===n.rank));
 check("entire_finite_inverse_used",generic.includes("CheckedRows rankTree SevenColumn.prefixPredecessors")&&actual.source.includes("(SevenColumn.prefixPredecessors k).all"));

 const pairs=I.first_pairs,second=I.second_pairs;
 check("12_existing_J_K_pairs",pairs.length===12);
 check("18_existing_K_P_pairs",second.length===18);
 const chosen=second.filter(x=>!I.data.cut_roots.some(w=>equal(w,x.P)));
 check("second_join_unique_K_P",equal(chosen,[{K:[6,13,13,10,14],P:[15,7,6,4,9]}]),chosen);
 const firstChosen=pairs.filter(x=>equal(x.K,[6,13,13,10,14]));
 check("first_join_unique_J_K",equal(firstChosen,[{J:[13,7,8,2,9],K:[6,13,13,10,14]}]),firstChosen);
 const firstLiteral="["+pairs.map(x=>"("+JSON.stringify(x.J)+","+JSON.stringify(x.K)+")").join(",")+"]";
 const secondLiteral="["+second.map(x=>"("+JSON.stringify(x.K)+","+JSON.stringify(x.P)+")").join(",")+"]";
 check("join_inputs_bound_to_frozen_first_table",I.first_generic_source.includes("def firstPredecessorPairs : List (Word × Word) := "+firstLiteral));
 check("join_inputs_bound_to_frozen_second_table",I.rank2_generic_source.includes("def secondPredecessorPairs : List (Word × Word) := "+secondLiteral));
 const carries=[0];for(const v of [6,13,13,10,14])carries.push(Math.floor((v+carries[carries.length-1])/10));
 check("K_low_carry5_equals1",equal(carries,[0,0,1,1,1,1]),carries);
 const balanceRows=[];for(const j of [2,4])for(let x=0;x<=18;x++)for(let b=0;b<=1;b++)if(x+1===j/2+10*b)balanceRows.push({J5:j,K5:x,back5:b});
 check("exact_K_six_candidate_coefficients",equal(balanceRows.map(x=>[x.J5,x.K5]),[[2,0],[2,10],[4,1],[4,11]]),balanceRows);
 const survivors=[];
 for(const row of I.data.complete_six_inverse_rows){
  const all=pred(row.target),other=detailed(row.target);
  check("complete_six_inverse_"+key(row.target),equal(all,row.predecessors)&&equal(uniq(all.map(x=>x.q)),uniq(other.map(x=>x.word))),all);
  const retained=all.filter(x=>equal(x.q.slice(0,5),I.data.remaining_five));
  check("selected_six_fiber_"+key(row.target),equal(retained,row.retained),retained);
  for(const x of retained){const match=other.find(y=>equal(x.q,y.word)&&x.clock===y.clock);survivors.push({K:row.target,P:x.q,clock:x.clock,low:match.low,back:match.back,terminal:match.terminal_inner_choices});}
 }
 check("two_correlated_six_rows",survivors.length===2&&survivors.every(x=>I.data.surviving_six.some(y=>equal(x.K,y.K)&&equal(x.P,y.P)&&x.clock===y.clock&&equal(x.low,y.low)&&equal(x.back,y.back)&&equal(x.terminal,y.terminal))),survivors);
 check("six_correlations_preserve_both_F_cases",equal(I.data.surviving_six.map(x=>[x.F5,x.J[5],x.K[5],x.P[5]]),[[6,2,0,10],[15,4,1,11]]));
 check("P_reflected_carry6_not_assigned",!I.actual_build_input.addition.includes("backCarry"));
 check("P0_forces_growth",I.actual_build_input.addition.includes("carry (columnSum p P) P = 1")&&actual.source.includes("OverflowNormalizationNine.outer_large_overflow")&&I.data.remaining_five[0]===15);
 check("same_clock_width_relations",actual.source.includes("have hKP : K=P+1")&&actual.source.includes("have hLP : L=P+5")&&actual.source.includes("hKJWidth")&&actual.source.includes("hLJ"));
 check("actual_age_derived_internally",actual.source.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&actual.source.includes("canonical_columns_agree")&&actual.source.includes("have ht19 : 19≤t := by omega")&&!ad.groups.some(g=>g.includes("19≤t")||g.includes("4 ≤ t")));
 check("existing_six_guards_conclusion_only",I.actual_build_input.addition.includes("(r = 6 → columnSum d L 5 = 14 →")&&equal(ad.groups,parent.groups));
 check("P_actual_inverse_room_derived",actual.source.includes("have hActualSix := actual_mem_prefixPredecessors\n    (columnSum p P) P 6 hPAdm (by decide) (by omega)")&&actual.source.includes("hP8"));
 check("same_P_to_K_six_transport",actual.source.includes("rw [hPKPrefixSix] at hActualSix")&&[0,1,2,3,4,5].every(i=>actual.source.includes("hPK "+i+" (by omega)")));
 check("two_impossible_K_correlations_refuted",actual.source.includes("(hSix.1 hJTwo).1")&&actual.source.includes("(hSix.2.1 hJFour).1")&&actual.source.includes("change columnSum k K 5=1 at hKOneValue")&&actual.source.includes("change columnSum k K 5=0 at hKZeroValue"));
 const scan=[];
 for(const c of I.accepted_contexts){
  const pin=H.textPin(c.content);check("accepted_source_identity_"+c.module,pin.git_blob===c.git_blob&&pin.bytes===c.bytes&&pin.sha256===c.sha256);
  const words=[...c.content.matchAll(/\[\s*(?:\d+\s*,\s*){4}\d+\s*\]/g)].map(m=>JSON.parse(m[0]));
  const set=new Set(words.map(key)),hits=nodes.filter(n=>set.has(key(n.word))).map(n=>n.word);
  scan.push({module:c.module,git_blob:c.git_blob,certificate_word_hits:hits});
 }
 check("bounded31_source_scan_no_certificate_literal_overlap",scan.length===31&&scan.every(x=>x.certificate_word_hits.length===0),{sources:31,scope:"literal scan only, not global repository absence"});
 for(const [label,pin]of Object.entries(I.source_pins)){const raw=I.snapshot[label];const a=H.textPin(raw);check("current_frozen_"+label,a.git_blob===pin.git_blob&&a.bytes===pin.bytes&&a.sha256===pin.sha256);}
 const findings=[
  "SOURCE_ONLY: no Lean compile, official replay, imported-type execution or axiom audit occurred.",
  "The complete five-prefix inverse is checked at every one of the51 certificate nodes.",
  "All certificate predecessor edges descend strictly; maximal initial rank is3.",
  "Every node satisfies the accepted width5/6 conflict predicate; no width census is introduced.",
  "The accepted numeric_time_le_rank theorem is imported and applied without reproving it.",
  "Only17 of the18 predecessor roots are cut; the retained P5 is exactly[15,7,6,4,9].",
  "The entire original24 parent conclusion is preserved as the first conjunct.",
  "The newly strengthened quantified conclusion uses the SAME j/J,k/K,p/P records.",
  "The complete old K carry and joined sixth profiles are preserved in that same witness.",
  "The original9<=J and L=J+4 combine with the accepted actual width bound to derive t>=19.",
  "Thus the t-8 ancestor has more than the required four inverse steps; no extra age premise is added.",
  "Existing finite tables force K5=[6,13,13,10,14] and J5=[13,7,8,2,9].",
  "P0=15 forces a growing P-to-K step by the accepted outer_large_overflow theorem.",
  "The original K=J and L=J+4 then give K=P+1 and L=P+5.",
  "The existing J4=9 excludes both wrap and large alternatives in the retained J sixth profile.",
  "The retained J5<=5 gives J5=2 or4, correlated with F5=6 or15.",
  "K-low5=1 and the retained even sixth balances give the four exact K6 candidates.",
  "Their complete inverse lists filtered by the SAME P5 leave exactly two P6 rows.",
  "Both F5 alternatives are retained and the newly described prefixes do not assign P-back6.",
  "The imported audits state both complete domains and literal conclusions, expanding fresh and inherited finite tables.",
  "The bounded exact31-source scan found no occurrence of the new certificate words; no global absence assertion is made.",
  "The full4283-node exploratory graph is preserved as computation; the checked proof certificate has51 nodes.",
  "The accepted parent74+7 source review is reused, not rerun.",
  "The frozen15-module/full18 native closure and Root accepted258 remain unchanged."
 ];
 const report={schema:"p196-first-family-rank-three-author-report-v1",status:"AUTHOR_DATA_SOURCE_CHECKS_NATIVE_PENDING",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,findings_count:findings.length,certificate:{nodes:nodes.length,edges,roots:I.data.cut_roots.length,max_rank:Math.max(...nodes.map(n=>n.rank))},public_endpoints:[{module:"P196.Direct196Nongrowth.FirstOlderRankThreeCuts",theorem:"numeric_after_four_excludes",arity:8},{module:"P196.Direct196Nongrowth.ActualElevenFirstOlderRankThree",theorem:"actual196_first_older_rank_three",arity:24}],checks,findings,source_pins:I.source_pins,reused_parent:I.reused_parent,scope:{host:0,native:0,provider_original:0,controller:0,refs:0,source_only:true,fixed_native_closure:{modules:15,endpoints:18}}};
 return{generic_source:generic,generic_audit:I.snapshot.generic_audit,actual_source:actual.source,actual_audit:actual.audit,data:JSON.stringify(I.data,null,2)+"\n",report:JSON.stringify(report,null,2)+"\n"};
}

function review236(files,descriptor,carrier,readback,H){
 const checks=[],typeComparisons=[],definitionBindings=[],reuseBindings=[],apiBindings=[];const ck=(id,pass,detail=null)=>checks.push({id,pass:!!pass,...(detail===null?{}:{detail})});const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const U=new Function(files["tools/TYPE_UTILITIES.js"]+";return {decls,telescope,balanced,compact,leanTypeAST,eraseScopedLiteralLets};")();
 const named=p=>Object.fromEntries(U.decls(files[p]).map(d=>[d.name,d]));
 const src=files["draft/OneEightLow111ThirteenSevenContraction.lean"],audit=files["draft/OneEightLow111ThirteenSevenContractionAudit.lean"];
 const ds=named("draft/OneEightLow111ThirteenSevenContraction.lean"),da=named("draft/OneEightLow111ThirteenSevenContractionAudit.lean"),parent=named("reference/SmallSurvivorSource.lean"),ancestor=named("reference/ActualAncestorPhaseClosure.lean"),ports=named("reference/NineMatchedAncestorPorts.lean");
 const expectedDefs=[["reference/NineMatchedAncestorPorts.lean",["Matched"]],["reference/ActualAncestorPhaseClosure.lean",["LowerMismatch","UpperMismatch"]],["reference/SmallSurvivorSource.lean",["SmallLow110Survivor","SmallLow110SurvivingAt","SmallLow110SurvivingEntry","SmallMatchedNextRange","SmallLow011SelectedRows","SmallLow110NextSupport"]],["draft/OneEightLow111ThirteenSevenContraction.lean",["FiveSevenMatchedNextCase","FiveSevenHighR1Entry","FiveSevenNextPhase","FiveSevenContractionSupport"]]];
 const defs=expectedDefs.flatMap(([p,names])=>names.map(n=>{const d=named(p)[n];if(!d||d.kind!=="def")throw Error("missing actual def "+n);definitionBindings.push({name:n,origin:p,whole_origin:H.fingerprint(files[p]),exact_definition:d.block,definition_pin:H.fingerprint(d.block)});return d;}));
 const S=new Function(files["tools/STRICT_TYPE_UTILITIES.js"]+";return makeStrictReview;")()(U,defs);
 ck("candidate35_whole_members",Object.keys(files).length===35&&carrier.file_count===35);
 for(const r of carrier.manifest)ck("whole_member:"+r.path,eq(H.fingerprint(files[r.path]),{bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1,mode:r.mode}));
 ck("source_exact_pin",eq(H.fingerprint(src),descriptor.source)&&descriptor.source.git_blob_sha1==="5de48c588e2330f21917ca02627d35c732dcf390");
 ck("audit_exact_pin",eq(H.fingerprint(audit),descriptor.full_literal_audit)&&descriptor.full_literal_audit.git_blob_sha1==="813c6a50a9159fb84e5631ce18433019fdfb3aa6");
 ck("sole_admitted_import",eq([...src.matchAll(/^import ([^\n]+)/gm)].map(x=>x[1]),["OneEightLow111SmallSurvivorSuccessor"]));
 ck("audit_only_current_import",eq([...audit.matchAll(/^import ([^\n]+)/gm)].map(x=>x[1]),["OneEightLow111ThirteenSevenContraction"]));
 ck("accepted228_source_exact",H.fingerprint(files["reference/SmallSurvivorSource.lean"]).git_blob_sha1==="1a17abdd414655d401c1c4517140ec49e3f2457f");
 ck("accepted228_admission_exact",H.fingerprint(files["reference/ADMITTED228.json"]).git_blob_sha1==="90c0e2b005f8568e6dbef48e29d0daeea483b4d5");
 ck("ancestor_source_exact",H.fingerprint(files["reference/ActualAncestorPhaseClosure.lean"]).git_blob_sha1==="fdceba699779055a93892e2d2d2a0c128eace654");
 ck("no_uncompiled_reference_import",!/^import .*(?:ThirteenEight|FiveThirteen|SmallSeven)/m.test(src));
 ck("no_postulate_or_skip",!/\b(?:sorry|admit|native_decide|run_tac)\b|^axiom\b|^opaque\b/m.test(src+"\n"+audit));
 ck("source_audit_delimiters",U.balanced(src)&&U.balanced(audit));
 const ldefs=named("LITERAL_DEFINITIONS.lean.txt");
 ck("complete13_definition_closure",Object.keys(ldefs).length===13&&defs.length===13);
 for(const d of defs)ck("literal_definition_actual_body:"+d.name,ldefs[d.name]?.block===d.block);
 const pubs=Object.values(ds).filter(d=>d.kind==="theorem"&&!d.private),lits=Object.values(da).filter(d=>d.kind==="theorem"&&!d.private);
 ck("exact_two_publics_and_literals",pubs.length===2&&lits.length===2);
 const args=["P","U","W","L","i","hP","hU","hT","hR","hLW","hGrowP","hPU","hP0","hcU","hcT","hcR","state"];
 for(const d of pubs){const lit=da["literal_"+d.name],a=S.binders(d.header),b=S.binders(lit.header);ck(d.name+":17_args",eq(a.args,args)&&eq(b.args,args));ck(d.name+":binder_group_count",a.groups.length===b.groups.length);
  for(let k=0;k<a.groups.length;k++){const x=a.groups[k],y=b.groups[k],c=S.compare(x.type,y.type);ck(d.name+":binder"+k,c.pass&&eq(x.names,y.names)&&x.delimiter===y.delimiter);typeComparisons.push({endpoint:d.name,kind:"binder",index:k,names:x.names,source_type:x.type,literal_type:y.type,...c});}
  const c=S.compare(a.result,b.result);ck(d.name+":full_literal_result",c.pass);typeComparisons.push({endpoint:d.name,kind:"whole_result",source_type:a.result,literal_type:b.result,...c});
  ck(d.name+":literal_exact_provider_application",U.compact(lit.body)==="by exact "+d.name+" "+args.join(" "));
  ck(d.name+":no_large_context_omega",!/\bomega\b/.test(d.body));
 }
 const parentD=parent.same_small_low110_surviving_next_support,a=S.binders(pubs[1].header),p=S.binders(parentD.header);
 ck("original17_args_exact",eq(a.args,p.args));
 for(let k=0;k<a.groups.length;k++)ck("original17_binder"+k,S.compare(a.groups[k].type,p.groups[k].type).pass&&eq(a.groups[k].names,p.groups[k].names));
 const ae=S.expanded(a.result),pe=S.expanded(p.result);ck("whole_parent_first_conjunct_exact",ae.ast.op==="∧"&&eq(ae.ast.left,pe.ast));
 ck("exact_conclusion_guards_only",S.compare(a.result,p.result+" ∧ (nextColumns (nextColumns (nextColumns U L) L) L i=13 → U (i+1)=7 → FiveSevenContractionSupport P U W L (i+1))").pass);
 for(const [p0,names]of [["source",pubs.map(d=>d.name)],["audit",lits.map(d=>d.name)]]){const text=p0==="source"?src:audit,got=[...text.matchAll(/^#(?:check|print axioms) .+$/gm)].map(x=>x[0]),want=names.flatMap(n=>["#check "+n,"#print axioms "+n]);ck(p0+":all4_ordered_queries",eq(got,want));}
 const reused=JSON.parse(files["REUSED_HELPERS.json"]);for(const h of reused.helpers){const old=named("reference/SmallSevenLowerFour.lean")[h.name],cur=ds[h.name];ck("exact_reused_helper:"+h.name,old.block===cur.block);reuseBindings.push({name:h.name,source:"reference/SmallSevenLowerFour.lean",pin:H.fingerprint(cur.block),new_mathematical_credit:0});}
 ck("only6_reused_helpers_zero_credit",reuseBindings.length===6&&reused.count===6&&reused.helpers.every(x=>x.new_mathematical_credit===0));
 const ng=[...src.matchAll(/row_ng ([UTR]) L ([ij]) (h[UTR]) ([ij]L) (hc[UTR])/g)];ck("all9_row_ng_applications_seen",ng.length===9);ng.forEach((m,k)=>ck("row_ng_hypothesis_index_pair:"+k,m[3]==="h"+m[1]&&m[4]===m[2]+"L"&&m[5]==="hc"+m[1],m[0]));
 const hi=[...src.matchAll(/row_high ([UTR]) L ([ij]) (h[UTR]) ([ij]L)/g)];ck("all6_row_high_applications_seen",hi.length===6);hi.forEach((m,k)=>ck("row_high_hypothesis_index_pair:"+k,m[3]==="h"+m[1]&&m[4]===m[2]+"L",m[0]));
 const core=ds.same_matched_five_seven_high_r_one_contraction.body,attach=pubs[1].body,compact=U.compact;
 ck("original_state_preserved_before_destructure",core.indexOf("have originalState := state")<core.indexOf("obtain ⟨inside,matched"));
 ck("matched5_internal_room_exact",compact(core).includes("have room : j<W := room_after_nonhead P W i hP inside hP0 notHead"));
 ck("same_ancestor_step_exact_application",compact(core).includes("same_matched_ancestor_phase_step P U W i 5 hP room hGrowP hPU (by decide) matched"));
 ck("actual_incoming_r1_used",core.includes("currentHighR.symm.trans rIncoming"));
 ck("current_rows_correct_T_hypotheses",core.includes("row_ng T L i hT iL hcT")&&core.includes("row_ng T L j hT jL hcT"));
 ck("same_j_typed_and_no_alias_omega",core.includes("let j := i+1")&&attach.includes("change U j=7 at seven")&&attach.includes("change U j=base+nextBase at emission"));
 ck("typed_sum_transitivity_exact",compact(attach).includes("have sumValue : U j=2+nextBase := emission.trans (congrArg (fun z : Nat => z+nextBase) baseTwo)")&&compact(attach).includes("have summed : (2:Nat)+5=2+nextBase := seven.symm.trans sumValue"));
 ck("same_nextBase_cancellation",attach.includes("have nextFive : nextBase=5 := (Nat.add_left_cancel summed).symm"));
 ck("no_consumed_parent_reuse",attach.includes("have retained := previous")&&attach.includes("refine ⟨previous,?_⟩"));
 ck("actual_reflected_R_derived",compact(attach).includes("thirteen_original_reflected_r_one a b c aBit bBit cBit selectedBalance"));
 ck("same_entry_argument_constructed",compact(attach).includes("⟨room,matchedFive,seven,nextULow,nextTLow,nextRLow,cOne⟩"));
 ck("same_generic_application",compact(attach).includes("same_matched_five_seven_high_r_one_contraction P U W L j hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR inlet"));
 ck("range_proof_explicit12_u_and3_bits",ds.five_seven_low011_ranges.body.match(/rcases uu with ([\s\S]*?)<;>/)?.[1].match(/rfl/g)?.length===12&&["dd","ee","ff"].every(x=>ds.five_seven_low011_ranges.body.includes("rcases "+x+" with rfl | rfl")));
 ck("range_proof_substitutes_all_nonlinear_values",ds.five_seven_low011_ranges.body.includes("subst t r a b c")&&ds.five_seven_low011_ranges.body.includes("Nat.reduceDiv"));
 ck("current_scalar_complete_bit_splits",["aa","bb","cc"].every(x=>ds.seven_low011_high_r_one_scalar.body.includes("rcases "+x+" with rfl | rfl"))&&ds.seven_low011_high_r_one_scalar.body.includes("subst t r q"));
 ck("all_three_ancestor_phases_retained",ds.FiveSevenNextPhase.body.includes("∃ nextBase")&&ds.FiveSevenNextPhase.body.includes("LowerMismatch")&&ds.FiveSevenNextPhase.body.includes("UpperMismatch"));
 ck("q0_only_lower_no_extra_endpoint_claim",ds.FiveSevenMatchedNextCase.body.startsWith("\n  (q=1")&&ds.FiveSevenNextPhase.body.includes("(Q i=0 ∨ Q i=1)"));
 ck("original_prefreeze_missing_mismatch_history_retained",files["history/PREFREEZE_AUDIT_SELECTION_OBSERVATION.json"].includes("LowerMismatch")&&files["history/PREFREEZE_AUDIT_SELECTION_OBSERVATION.json"].includes("UpperMismatch"));
 ck("old_author217_not_used_as_independent_proof",descriptor.author_data.current===217&&descriptor.author_data.old_suites_repeated===0);
 apiBindings.push({provider:"same_matched_ancestor_phase_step",origin:"reference/ActualAncestorPhaseClosure.lean",header:ancestor.same_matched_ancestor_phase_step.header,application:"same_matched_ancestor_phase_step P U W i 5 hP room hGrowP hPU (by decide) matched"});
 apiBindings.push({provider:parentD.name,origin:"reference/SmallSurvivorSource.lean",header:parentD.header,application:"same_small_low110_surviving_next_support P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state"});
 return {schema:"p196-source236-independent-current-comparisons-v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,typeComparisons,definitionBindings,reuseBindings,apiBindings,author217_or_old_suite_execution:0,native_provider_environment_ref_actions:0};
}

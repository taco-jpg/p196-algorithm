function reviewSource238(files,index,descriptor,H,U,S,independentDefinitions) {
 const records=[],add=(id,pass,evidence)=>records.push({id,pass:!!pass,evidence});
 for(const row of index.members){
  const raw=files[row.path],pin=H.fingerprint(raw);
  add("custody_bytes:"+row.path,pin.bytes===row.bytes,row.bytes);
  add("custody_sha:"+row.path,pin.sha256===row.sha256,row.sha256);
  add("custody_git:"+row.path,pin.git_blob_sha1===row.git_blob_sha1,row.git_blob_sha1);
 }
 add("member_count",Object.keys(files).length===31&&index.member_count===31&&descriptor.member_count===31,31);
 const sp="draft/OneEightLow111TwelveMiddleSuccessor.lean",ap="draft/OneEightLow111TwelveMiddleSuccessorAudit.lean";
 const source=files[sp],audit=files[ap],ds=U.decls(source),ad=U.decls(audit),by=Object.fromEntries(ds.map(d=>[d.name,d]));
 const names=["same_twelve_middle_low011_support","same_small_low110_twelve_middle_reduction"];
 const pubs=ds.filter(d=>d.kind==="theorem"&&!d.private),lits=ad.filter(d=>d.kind==="theorem");
 add("exact_two_public_names",JSON.stringify(pubs.map(d=>d.name))===JSON.stringify(names),names);
 add("exact_two_literal_names",JSON.stringify(lits.map(d=>d.name))===JSON.stringify(names.map(n=>"literal_"+n)),names);
 add("sole_accepted228_import",JSON.stringify([...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]))===JSON.stringify(["OneEightLow111SmallSurvivorSuccessor"]),"no other import");
 add("sole_audit_import",JSON.stringify([...audit.matchAll(/^import (\S+)$/gm)].map(m=>m[1]))===JSON.stringify(["OneEightLow111TwelveMiddleSuccessor"]),"current target");
 for(const [label,raw] of [["source",source],["audit",audit]]){
  add(label+"_balanced",U.balanced(raw),"complete file");
  add(label+"_no_holes",!/\b(?:sorry|admit|sorryAx)\b/.test(raw),"source spelling");
  add(label+"_no_new_axioms",!/^(?:axiom|unsafe|opaque)\b/m.test(raw),"declarations");
  add(label+"_no_native_commands",!/^#(?:eval|reduce|native_decide)\b/m.test(raw),"query-only source commands");
  add(label+"_autoimplicit",raw.includes("set_option autoImplicit false"),false);
  add(label+"_namespace_closed",raw.trimEnd().endsWith("end P196.Research.OneEightLow111TwelveMiddleSuccessor"+(label==="audit"?"Audit":"")),"exact terminal namespace");
 }
 const queryLines=raw=>[...raw.matchAll(/^#(?:check|print axioms)\s+\S+\s*$/gm)].map(m=>m[0].trim());
 const sq=names.flatMap(n=>["#check "+n,"#print axioms "+n]),aq=names.flatMap(n=>["#check literal_"+n,"#print axioms literal_"+n]);
 add("four_source_queries",JSON.stringify(queryLines(source))===JSON.stringify(sq),sq);
 add("four_audit_queries",JSON.stringify(queryLines(audit))===JSON.stringify(aq),aq);
 const reused=JSON.parse(files["HELPER_REUSE.json"]);
 add("seven_helper_count",reused.helpers.length===7,7);
 for(const row of reused.helpers){
  const origin=U.decls(files[row.origin]).find(d=>d.name===row.name),local=by[row.name];
  add("exact_reuse:"+row.name,!!origin&&!!local&&local.block===origin.block&&row.new_math_credit===0,row.origin);
 }
 const authorDefs=U.decls(files["LITERAL_DEFINITIONS.lean.txt"]);
 for(const d of independentDefinitions){
  const a=authorDefs.find(x=>x.name===d.name);
  add("independent_definition:"+d.name,!!a&&a.block===d.block,H.fingerprint(d.block));
  add("literal_fully_expands:"+d.name,!new RegExp("\\b"+d.name+"\\b").test(audit),"not left as an abbreviated proposition");
 }
 add("exact15_definitions",authorDefs.length===15&&independentDefinitions.length===15,15);
 const parent=U.decls(files["reference/SmallSurvivorSource.lean"]).find(d=>d.name==="same_small_low110_surviving_next_support");
 const parentHeader=S.binders(parent.header),outer=S.binders(pubs[1].header);
 add("same_original17_argument_names",JSON.stringify(parentHeader.args)===JSON.stringify(outer.args),outer.args);
 parentHeader.groups.forEach((g,i)=>add("same_original17_group:"+i,JSON.stringify(g)===JSON.stringify(outer.groups[i]),g));
 const generic=S.binders(pubs[0].header);
 add("generic18_arity",generic.args.length===18,generic.args);
 add("original17_arity",outer.args.length===17,outer.args);
 add("generic_state_only_row",generic.groups[generic.groups.length-1].type==="TwelveMiddleLow011Entry P U W L i base","no incoming reflected bit as caller premise");
 add("generic_entry_base3or4",U.compact(by.TwelveMiddleLow011Entry.body).includes(U.compact("i<W ∧ (base=3 ∨ base=4) ∧ Matched P W i base ∧ U i=base+2")),"SAME inlet");
 add("generic_entry_low011",U.compact(by.TwelveMiddleLow011Entry.body).includes(U.compact("carry U i=0 ∧ carry T i=1 ∧ carry R i=1")),"low011");
 add("whole_parent_conclusion",outer.result.startsWith("SmallLow110NextSupport P U W L i ∧"),outer.result);
 add("q12_and_u5u6_in_conclusion",outer.result.includes("L i=12 →")&&outer.result.includes("(U (i+1)=5 ∨ U (i+1)=6) →"),"guards are conclusions");
 add("parent_call_exact17",U.compact(pubs[1].body).includes(U.compact("same_small_low110_surviving_next_support "+outer.args.join(" "))),"same full argument order");
 add("whole_parent_retained",pubs[1].body.includes("refine ⟨previous,?_⟩"),"full previous result");
 add("same_q12_selected_witness",pubs[1].body.includes(":= q12 qTwelve")&&pubs[1].body.includes("exact ⟨returnedBase,selectedBase,"),"the supplied returnedBase is reused");
 add("same_generic_attachment",U.compact(pubs[1].body).includes(U.compact("same_twelve_middle_low011_support P U W L j returnedBase hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR inlet")),"same P/U/W/L/j");
 add("no_choose_or_added_global_axiom",!/\b(?:Classical|Exists\.choose)\b/.test(source),"constructive source composition");
 const genericBody=pubs[0].body;
 const ng=[...genericBody.matchAll(/row_ng ([UTR]) L [^\n]+/g)].map(m=>m[0]);
 add("seven_ng_calls",ng.length===7,ng);
 for(let i=0;i<ng.length;i++){const X=ng[i].match(/^row_ng ([UTR])/)[1];add("ng_admissibility_and_nongrowth:"+i,new RegExp("\\bh"+X+"\\b").test(ng[i])&&new RegExp("\\bhc"+X+"\\b").test(ng[i]),ng[i]);}
 const highs=[...genericBody.matchAll(/row_high ([UTR]) L [^\n]+/g)].map(m=>m[0]);
 add("eight_high_calls",highs.length===8,highs);
 for(let i=0;i<highs.length;i++){const X=highs[i].match(/^row_high ([UTR])/)[1];add("high_admissibility:"+i,new RegExp("\\bh"+X+"\\b").test(highs[i]),highs[i]);}
 add("derived_room_from_head",genericBody.includes("room_after_nonhead P W i hP inside hP0 notHead"),"no caller room extension");
 add("all_three_phase_alternatives",U.compact(by.TwelveMiddleNextPhase.body)===U.compact("(∃ nextBase,nextBase≤9 ∧ Matched P W j nextBase ∧ U j=base+nextBase) ∨ (LowerMismatch P W j ∧ U j+1=base) ∨ (UpperMismatch P W j ∧ U j=base+10)"),"exact accepted ancestor phase");
 add("actual_reflected_balance",by.TwelveMiddleSupport.body.includes("Q i+21=8*base+4*a+2*b+c"),"all three actual bits");
 add("following_low010",by.TwelveMiddleNextRows.body.includes("carry U j=0 ∧ carry T j=1 ∧ carry R j=0"),"lowR changed by actual row");
 add("next_row_three_bit_bounds",["a≤1","b≤1","c≤1"].every(s=>by.TwelveMiddleNextRows.body.includes(s)),"actual cuts retained");
 add("current_incoming010",by.TwelveMiddleSupport.body.includes("carry U (L-i)=0 ∧ carry T (L-i)=1 ∧ carry R (L-i)=0"),"derived incoming reflected carries");
 add("base3_range",by.TwelveMiddleSupport.body.includes("(base=3 → 3≤Q i ∧ Q i≤9)"),"nextQ10 excluded");
 add("base4_range",by.TwelveMiddleSupport.body.includes("(base=4 → 11≤Q i ∧ Q i≤17)"),"nextQ18 excluded");
 add("exclusion_uses_actual_future_row",genericBody.includes("have notAllOne : ¬(a=1 ∧ b=1 ∧ c=1)")&&genericBody.includes("have lower := range.2 rfl"),"incoming111 would require U-next≥17");
 add("minimum_guard_exact",by.TwelveMiddleSupport.body.includes("(Q i+21=8*base → TwelveMiddleMinimum P U W L i base)"),"base3/Q3 or base4/Q11");
 add("minimum_exact_matched_endpoint",U.compact(by.TwelveMiddleMinimum.body).includes(U.compact("∃ nextBase,nextBase≤1 ∧ base+nextBase=4 ∧ Matched P W j nextBase ∧ U j=4 ∧ T j=9 ∧ R j=9 ∧ Q j=18")),"base1 or0, same j");
 add("minimum_all_actual_next_bits",by.TwelveMiddleMinimum.body.includes("carry U (L-(j+1))=1 ∧ carry T (L-(j+1))=0")&&by.TwelveMiddleMinimum.body.includes("carry R (L-(j+1))=0"),"100 next reflected cuts");
 add("lower_u2_same_step",U.compact(genericBody).includes(U.compact("same_lower_ancestor_phase_step P U W j hP roomAfter hGrowP hPU lowerAt")),"same lower P row j");
 add("lower_u2_room_derived",genericBody.includes("room_after_nonhead P W j hP room hP0 pjNotHead"),"P j=9 differs from head10");
 add("lower_u2_actual_following_zeros",genericBody.includes("rw [naZero] at step")&&genericBody.includes("rw [nbZero] at step"),"actual two reflected zeros");
 add("lower_u2_upper_bound",genericBody.includes("have followingSmall := low00_high00_upper_bound"),"following U≤4");
 add("lower_u2_lower_bound",genericBody.includes("have followingLarge : 9≤U (j+1)"),"lower phase requires U≥9");
 add("strict_room_at_endpoints",genericBody.includes("have roomAfterOne : na=1 → j+1<W")&&by.TwelveMiddleMinimum.body.includes("j+1<W")&&by.TwelveMiddleMaximum.body.includes("j+1<W"),"head10 outgoing carry excludes terminal cut");
 add("maximum_guard_exact",by.TwelveMiddleSupport.body.includes("(Q i+15=8*base → TwelveMiddleMaximum P U W L i base)"),"base3/Q9 or base4/Q17");
 add("maximum_free_reflected_R",by.TwelveMiddleMaximum.body.includes("Q j=carry R (L-(j+1)) ∧ (Q j=0 ∨ Q j=1)"),"actual free bit; no canonical value asserted");
 add("maximum_retains_matched_and_upper",by.TwelveMiddleMaximum.body.includes("base+nextBase=9")&&by.TwelveMiddleMaximum.body.includes("(base=4 ∧ UpperMismatch P W j ∧ U j=14)"),"matched U9 or base4 upperU14");
 add("maximum_derived_T9_R0",by.TwelveMiddleMaximum.body.includes("T j=9 ∧ R j=0"),"physical output");
 add("maximum_actual_low_U",by.TwelveMiddleMaximum.body.includes("carry U (j+1)=U j/10"),"distinguishes U9 from U14");
 add("prefreeze_history_retained",JSON.parse(files["history/PREFREEZE_SOURCE_OBSERVATION.json"]).native===0,"unused local T fact removal is not a native diagnostic");
 const phaseDecls=U.decls(files["reference/ActualAncestorPhaseClosure.lean"]);
 const lower=phaseDecls.find(d=>d.name==="same_lower_ancestor_phase_step");
 add("accepted_lower_contract_correct",lower.header.includes("P (i + 1) = nextBase + 10")&&lower.header.includes("P (i + 1) = 9"),"supports followingU≥9 without extra A assumption");
 return {schema:"p196-source238-independent-comparisons-v1",checks:records.length,passed:records.filter(r=>r.pass).length,failed:records.filter(r=>!r.pass).length,records,source:H.fingerprint(source),audit:H.fingerprint(audit),execution:{author137:0,old_suites:0,scalar_enumerations:0,native:0,provider:0,environment_probe:0,ref_mutation:0}};
}

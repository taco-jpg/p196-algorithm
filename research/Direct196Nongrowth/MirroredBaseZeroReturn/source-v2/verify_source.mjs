function verifyBaseZeroPair(input,pin){
 const out=[],check=(id,ok,evidence=null)=>{out.push({id,pass:!!ok,evidence});if(!ok)throw new Error("Author check failed: "+id);},b=input.built,m=input.metadata;
 function decl(s,n){const all=[...s.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)\b/gm)],j=all.findIndex(x=>x[1]===n);if(j<0)throw new Error("Missing "+n);let e=j+1<all.length?all[j+1].index:s.length;const tail=s.slice(all[j].index,e),z=tail.search(/^(?:#print |end )/m);if(z>=0)e=all[j].index+z;return s.slice(all[j].index,e).trimEnd()+"\n";}
 function binders(h){let depth=0,start=-1;const groups=[];for(let i=0;i<h.length;i++){if(h[i]==="("){if(depth===0)start=i+1;depth++;}else if(h[i]===")"){depth--;if(depth===0)groups.push(h.slice(start,i));if(depth<0)throw new Error("Head mismatch");}}if(depth)throw new Error("Head mismatch");return groups.flatMap(g=>g.slice(0,g.indexOf(":")).trim().split(/\s+/));}
 const current=decl(b.source,b.endpoint),head=current.slice(0,current.indexOf(" :\n    (")+2),point0=decl(input.baseZeroBuilt.source,"physical_base_zero_incoming_rows");
 const pair=decl(input.originSources.guarded,"physical_eight_seventeen_nine_pair");
 const pairType=pair.slice(0,pair.indexOf(" := by"));
 const pairHead=pairType.slice(0,pairType.indexOf("\n    let p :="));
 const pairGoal=pairType.slice(pairType.indexOf("\n    let p :=")+1);
 const zeroGoal=point0.slice(point0.indexOf("\n    let p :=")+1,point0.indexOf(" := by"));
 check("one_new_module",b.source.includes("namespace "+b.module+"\n")&&b.source.includes("\nend "+b.module+"\n"));
 check("exact_two_imports",JSON.stringify(b.source.match(/^import .+$/gm))===JSON.stringify(b.imports.map(x=>"import "+x)));
 check("new_full1",(b.source.match(/^theorem /gm)||[]).length===1&&(b.audit.match(/^example\b/gm)||[]).length===1);
 check("single_source_and_audit_axiom_queries",(b.source.match(/^#print axioms /gm)||[]).length===1&&(b.audit.match(/^#print axioms /gm)||[]).length===1);
 check("no_proof_holes",!/\bsorry\b|\badmit\b|^axiom\b|^unsafe\b|native_decide/m.test(b.source+b.audit));
 check("same_31_arguments",binders(head).length===31&&JSON.stringify(binders(head))===JSON.stringify(b.call.split(" ")),binders(head));
 check("only_base2_to_base0_public_argument",b.argumentsText===input.baseTwoArguments.replace("(hAPrevious : a k=2+9*carry a (A-k))","(hAPrevious : a k=0+9*carry a (A-k))"));
 check("public_argument_inverse_exact",b.argumentsText.replace("(hAPrevious : a k=0+9*carry a (A-k))","(hAPrevious : a k=2+9*carry a (A-k))")===input.baseTwoArguments);
 for(const name of ["ha","he","hu","hEA","hLE","hag","heg","hae","heu","hRoom","hALow","hEPrevious","hELow","hU0","hT0","hR0","hUL","hUB","hTL","hTB","hRL","hRB","hUNine"]){
   const oldGroups=input.baseTwoArguments.match(new RegExp("\\("+name+" : [\\s\\S]*?\\)(?=\\n| \\(|$)"));
   check("retained_public_argument_"+name,!!oldGroups&&b.argumentsText.includes(oldGroups[0]),oldGroups?.[0]||null);
 }
 check("only_original_first_U9",b.argumentsText.includes("(hUNine : u (k+1)=9)")&&!b.argumentsText.includes("u (k+2)=9"));
 check("no_public_current_Q9_added",!b.argumentsText.includes("(hQ9"));
 check("room_remains_two_columns",b.argumentsText.includes("(hRoom : k+2<A)")&&!b.argumentsText.includes("k+3<A"));
 check("complete_base_zero_goal_literal",b.baseZeroGoal===zeroGoal&&b.goal.startsWith("    ("+zeroGoal+") ∧\n"));
 check("complete_guarded_pair_goal_literal",b.pairGoal===pairGoal&&b.goal.includes("    ("+pairGoal+") ∧\n"));
 check("both_whole_results_returned",b.proof.includes("refine ⟨hIncoming,hPair,?_⟩"));
 check("pair_supplier_23_arguments",binders(pairHead).length===23,binders(pairHead));
 check("zero_supplier_31_arguments",binders(point0.slice(0,point0.indexOf("\n    let p :="))).length===31);
 check("actual_pair_call_exact",b.proof.includes("ElevenFiveFourMirroredSevenFiveReturn.physical_eight_seventeen_nine_pair\n      e u E L k he hu hLE heg heu hqE hEPrevious hELow\n      hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUNine"));
 check("actual_zero_call_exact",b.proof.includes("ElevenFiveFourMirroredBaseZeroIncoming.physical_base_zero_incoming_rows\n      a e u A E L k ha he hu hEA hLE hag heg hae heu hpA\n      hAPrevious hALow hEPrevious hELow hU0 hT0 hR0\n      hUL hUB hTL hTB hRL hRB hQFirst"));
 check("first_Q9_is_derived",b.proof.includes("hPair.1.2.2.2.1"));
 check("second_profile_is_same_parent",b.proof.includes("have hSecondCopy := hPair.2.2"));
 check("incoming_cases_projection",zeroGoal.split(" ∧").length===11&&b.proof.includes("hIncoming.2.2.2.2.2.2.2.2.2.2"));
 check("same_actual_room_supplier",b.proof.includes("obtain ⟨hpA,hqA,hqE⟩ := pair_room_a A E k hEA hRoom"));
 check("no_public_omega",!/\bomega\b/.test(b.proof));
 check("public_declaration_body_exact",current===(b.declaration+b.proof).trimEnd()+"\n");
 check("twelve_literal_copies",b.copyNames.length===12&&input.copyManifest.length===12);
 for(const entry of input.copyManifest){
   const a=decl(b.source,entry.name),o=decl(input.originSources[entry.origin_key],entry.name);
   check("literal_copy_"+entry.name,a===o,{current:pin(a),origin:pin(o)});
   check("copy_pin_"+entry.name,pin(a).sha256===entry.sha256&&pin(a).git_blob===entry.git_blob&&pin(a).bytes===entry.bytes);
 }
 check("only_four_new_linear_lemmas",(b.newHelpers.match(/^private theorem /gm)||[]).length===4);
 for(const n of ["pair_e_from_upper","pair_e_from_succ_upper","opposite_nine_column","opposite_nine_offset"]){
   const d=decl(b.source,n);check("new_small_lemma_"+n,d.length<230&&(d.match(/\bomega\b/g)||[]).length===1,pin(d));
 }
 check("first_E1_matched_A_base1_transport",b.proof.includes("regular_incoming_data a e A E p 1 ha hEA hag hae\n      hqA hAPOne hALowOne"));
 check("first_E1_range_at_base1",b.proof.includes("(carry a (A-q)) (carry a (q+1)) (e q) 1\n      hPreviousBound hGamma hActualLow hShifted"));
 check("first_E1_selects_E8",b.proof.includes("pair_e_from_upper (e q) hRange.2 hECover"));
 check("first_E1_offset7_reuse",b.proof.includes("(carry a (q+1)) (e q) 7 hEight hShifted"));
 check("first_E1_actual_A_base7",b.proof.includes("(carry a (A-(q+1))) (carry a (A-q)) (carry a (q+1)) 7"));
 check("first_E10_retains_full_boundary",b.proof.includes("hAPTen,hAPBackOne,\n      hALowTen,hAOldBackZero,hAQBackOne"));
 check("actual_zero_low_typed",b.proof.includes("have hActualLow : carry a (q+1)=(a q+0)/10 := by\n      change (a q+carry a q)/10=(a q+0)/10\n      rw [hALowTen]"));
 check("mismatch_balance_normalized_from_actual_column",b.proof.includes("rw [hALowTen,hAPTen,hAPBackOne] at hMismatch")&&b.proof.includes("(e q) (carry a (q+1)) hMismatch"));
 check("range_argument_is_successor_E",b.proof.includes("(carry a (q+1)) (e q+1) 0\n      (by decide) hGamma hActualLow hShifted"));
 check("second_E8_uses_successor_bound",b.proof.includes("pair_e_from_succ_upper (e q) hRange.2 hECover"));
 check("existing_nine_cases_reused",b.proof.includes("have hNine := nine_base_cases (a q) 0 (carry a (A-(q+1)))"));
 check("only_A9_contradiction_uses_retained_gamma1",b.proof.includes("hNo (hAQBackOne.symm.trans hNineA.2.1)"));
 check("A18_low1_returned",b.proof.includes("hEighteenA.1,hEighteenA.2.2"));
 check("all_non_U9_arms_excluded_by_original_guard",(b.proof.match(/nine_not_other \(u p\) hUNine/g)||[]).length===3);
 check("terminal_two_families",(b.terminalGoal.match(/ ∨/g)||[]).length===1);
 check("terminal_E8_retained_both_arms",(b.terminalGoal.match(/e q=8/g)||[]).length===2);
 check("terminal_E_cuts_zero_both_arms",(b.terminalGoal.match(/carry e \(E-q\)=0 ∧ carry e \(q\+1\)=0/g)||[]).length===2);
 check("terminal_matched_base7",b.terminalGoal.includes("a q=7+9*gamma ∧ low=gamma"));
 check("terminal_A18_inner_history",b.terminalGoal.includes("a p=9 ∧ beta=1 ∧ carry a q=0 ∧ alpha=0 ∧ gamma=1")&&b.terminalGoal.includes("a q=18 ∧ low=1"));
 check("terminal_original_balance_retained",b.terminalGoal.includes("a q+carry a q+a p+gamma=e q+10*beta+10*low"));
 check("terminal_actual_bit_bounds_retained",b.terminalGoal.includes("a q≤18 ∧ beta≤1 ∧ gamma≤1 ∧ delta≤1 ∧ low≤1"));
 check("full_audit_goal_exact",b.fullGoal==="    ("+input.baseZeroBuilt.fullGoal+") ∧\n    ("+pairGoal+") ∧\n"+b.terminalGoal);
 check("audit_all_31_arguments",b.audit.includes("("+b.module+"."+b.endpoint+" "+b.call+")"));
 check("audit_exact_unfolds",b.audit.includes("simpa only [MirroredInletFourRows, P196.Direct196Nongrowth.ElevenFiveFourMirroredBaseZeroIncoming.BaseZeroIncomingCases]"));
 check("metadata_full1",m.endpoints.length===1&&m.type_examples.length===1&&m.endpoints[0]===b.module+"."+b.endpoint);
 check("metadata_native_renderer",m.audit_header+m.type_examples.join("\n")+"\n"+m.endpoints.map(x=>"#print axioms "+x+"\n").join("")===b.audit);
 check("metadata_trim_renderer",m.audit_header+m.type_examples.map(x=>x.trimEnd()).join("\n\n")+"\n\n"+m.endpoints.map(x=>"#print axioms "+x+"\n").join("")===b.audit);
 check("example_single_terminal_LF",m.type_examples[0].endsWith("\n")&&!m.type_examples[0].endsWith("\n\n"));
 check("metadata_source_pin",JSON.stringify(m.source)===JSON.stringify(pin(b.source)));
 check("metadata_audit_pin",JSON.stringify(m.audit)===JSON.stringify(pin(b.audit)));
 check("source_options_unchanged",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>b.source.includes("set_option "+x)&&b.audit.includes("set_option "+x)));
 check("source_generator_exact",input.rebuilt.source===b.source);
 check("audit_generator_exact",input.rebuilt.audit===b.audit);
 check("construction_generator_exact",JSON.stringify(input.rebuilt)===JSON.stringify(b));
 check("two_reused_predicates_only",b.fullGoal.includes(input.baseZeroBuilt.fullCases)&&b.fullGoal.includes(input.baseZeroBuilt.fullGoal));
 check("base7_regular_range",7>=1&&7<=8&&7+1<10&&9+7+1<20);
 check("first_balance_normalization",8-1===7);
 check("second_balance_normalization",10-9===1);
 check("second_E17_excluded_by_range",17+1>10);
 check("second_E8_allowed_by_range",8+1<=10);
 check("second_A18_satisfies_actual_column",18+0+9+1===8+10*1+10*1);
 check("second_A18_low",Math.floor((18+0)/10)===1);
 check("second_A18_back_interval",Math.floor(18/10)===1&&Math.floor(19/10)===1);
 check("second_A18_is_base9",18===9+9*1);
 check("no_execution_or_acceptance",input.provenance.execution.native===0&&input.provenance.canonical_acceptance==="PENDING");
 return {schema:"p196-guarded-base-zero-pair-author-checks-v1",status:"AUTHOR_STATIC_PASS_INDEPENDENT_NATIVE_PENDING",checks:out.length,passed:out.length,failed:0,findings:input.findings.length,mathematical_findings:input.findings,source:pin(b.source),audit:pin(b.audit),full_endpoints:1,public_arguments:31,copied_private_declarations:12,new_private_linear_proofs:4,checks_detail:out,execution:input.provenance.execution,limitations:["No Lean compilation, replay, or canonical acceptance.","No assignment search; arithmetic checks concern only the supplied symbolic consequences and the terminal A18 identity.","Both first-U9 and two-column room remain explicit; no later guard or recurrence is inferred."]};
}

function reviewCurrent247Structure(input,source246){
 const U=new Function(input.type_utilities+";return {decls,telescope};")(),ds=U.decls(input.source),old=U.decls(source246),rows=[];const record=(name,pass,evidence={})=>rows.push({name,pass:!!pass,...evidence}),get=n=>ds.find(x=>x.name===n);
 const imports=s=>[...s.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1].trim());
 record("exact two direct imports",JSON.stringify(imports(input.source))===JSON.stringify(["OneEightLow111FourBaseTwoLowerOne","OneEightLow111LowerReturn"]));
 record("exact full audit import",JSON.stringify(imports(input.audit))==='["OneEightLow111FourBaseTwoMiddleReturn"]');
 for(const [label,s]of [["source",input.source],["full audit",input.audit]]){
  record(label+" explicit safe bounded options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 2048","set_option maxHeartbeats 8000000"].every(x=>s.includes(x))&&!/set_option\s+(?:maxHeartbeats|maxRecDepth)\s+0\b/.test(s));
  record(label+" no proof escape declarations or terms",!/\b(?:sorry|admit|sorryAx|native_decide|ofReduceBool|trustCompiler|unsafe)\b|^\s*axiom\b/m.test(s));
 }
 const copied=["row_bit","row_high","row_low","row_ng","room_after_nonhead","inside_extended","inside_of_room","offset_after_start","previous_before_finish","interval_reconstruction"];
 for(const n of copied)record("exact retained helper "+n,get(n)?.block===old.find(x=>x.name===n)?.block);
 const newNat=["middle_reflected_bits","return_immediate_or_later","successor_is_later","retained_predecessor","small_actual_p_not_head","lower_nine_zerozero_scalar","matched_zerozero_scalar","zero_endpoint_q"];
 for(const n of newNat){const d=get(n);record("closed current Nat arithmetic helper "+n,!!d?.private&&d.kind==="theorem"&&!/Nat\s*→\s*Nat|Admissible|Matched|LowerMismatch|carry|nextColumns/.test(d.header)&&/\bomega\b/.test(d.body));}
 const generic=get("same_base_two_lower_one_sixteen_seventeen_return"),wrapper=get("same_small_low110_four_six_eleven_base_two_middle_refinement");
 record("accepted finite existence called exactly once",(generic.body.match(/\bsame_lower_head_ten_finite_matched_return\b/g)||[]).length===1&&(input.source.match(/\bsame_lower_head_ten_finite_matched_return\b/g)||[]).length===1);
 record("original244 theorem called once",(wrapper.body.match(/\bsame_small_low110_four_six_eleven_base_two_refinement\b/g)||[]).length===1);
 record("no new witness-selection operator",!/\b(?:Classical\.choose|Nat\.find|choose|Classical\.choice)\b/.test(input.source));
 record("same later tuple retained",generic.body.includes("⟨finish,base,after,before,baseBound,matched,emission,run⟩")&&generic.body.includes("exact ⟨finish,base,after,before,baseBound,matched,emission,run,"));
 record("same first tuple retained",wrapper.body.includes("previous.2 qFour uSix qEleven")&&wrapper.body.includes("refine ⟨finish,afterStart,finishRoom,allFrames,laterNines,atExit,?_⟩"));
 record("bounded propagation includes endpoint",generic.body.includes("∀ d,k+1+d≤finish")&&generic.body.includes("∀ s,k<s → s≤finish")&&generic.body.includes("simpa only [Nat.add_zero] using firstFrame"));
 record("strict Lower rows permit empty interval",generic.body.includes("∀ s,k<s → s<finish")&&get("LowerOneMiddleFiniteReturn").body.includes("∀ s,k<s → s<finish"));
 record("Q16 derives immediate same finish",generic.body.includes("have immediate : finish=k+1")&&generic.body.includes("allRows (k+1) (Nat.lt_succ_self k) later")&&generic.body.includes("rHighOne.symm.trans rHighZero"));
 record("Q17 keeps immediate or later actual frame",generic.body.includes("rcases profile with immediate | later")&&generic.body.includes("exact Or.inr later")&&generic.body.includes("cOne qSeventeen"));
 record("actual endpoint predecessor retained",get("retained_lower_endpoint_ports").body.includes("run (finish-1) fromStart previousBefore")&&get("retained_lower_endpoint_ports").body.includes("same_lower_ancestor_phase_step P U W (finish-1)"));
 record("endpoint room derived internally",get("matched_zerozero_endpoint").body.includes("room_after_nonhead P W s hP inside hP0 nonhead"));
 record("actual R carries and modular endpoint equations retained",["let rho := carry R finish","let d := carry R (L-finish)","Q finish=(R finish+rho)%10+(R finish+z)%10","carry R (finish+1)=(R finish+rho)/10"].every(x=>get("MiddleMatchedReturnEndpoint").body.includes(x)));
 const pubs=ds.filter(x=>x.kind==="theorem"&&!x.private);const expected=pubs.flatMap(x=>["#check "+x.name,"#print axioms "+x.name]);record("all4 exact source queries in order",JSON.stringify(input.source.split("\n").filter(x=>/^#(?:check|print axioms) /.test(x)))===JSON.stringify(expected));record("all4 exact literal audit queries in order",JSON.stringify(input.audit.split("\n").filter(x=>/^#(?:check|print axioms) /.test(x)))===JSON.stringify(expected.map(x=>x.replace(/(#check |#print axioms )/,"$1literal_"))));
 record("source-only qualification remains visible",input.source.includes("SOURCE_ONLY_UNCOMPILED")&&input.audit.includes("SOURCE_ONLY_UNCOMPILED"));
 return{schema:"p196-root797-source247-independent-structure-review-v1",rows,total:rows.length,passed:rows.filter(x=>x.pass).length,failures:rows.filter(x=>!x.pass),exact_reused_helpers:10,new_helper_credit:0,author_or_old_suites:0,native:0};
}

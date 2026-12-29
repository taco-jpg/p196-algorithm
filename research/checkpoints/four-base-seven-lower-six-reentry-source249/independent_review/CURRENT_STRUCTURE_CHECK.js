function review249Structure(U,ctx,H){
 const rows=[],add=(name,pass,detail)=>rows.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const ds=U.decls(ctx.source),ad=U.decls(ctx.audit),pd=U.decls(ctx.parent242),phase=U.decls(ctx.phase),ref=U.decls(ctx.acceptedReflected);
 const get=n=>{const d=ds.filter(x=>x.name===n);if(d.length!==1)throw Error("Declaration "+n);return d[0];};
 const compact=U.compact,has=(n,s)=>compact(get(n).body).includes(compact(s)),times=(n,s)=>compact(get(n).body).split(compact(s)).length-1;
 const pub=ds.filter(x=>x.kind==="theorem"&&!x.private).map(x=>x.name);
 const expected=["same_lower_six_zero_controlled_return","same_small_low110_four_six_eleven_base_seven_controlled_reentry"];
 add("exact sole project import248",ctx.source.split("\n").filter(x=>/^import /.test(x)).join("\n")==="import OneEightLow111FourBaseTwoExhaustiveReturn");
 add("audit imports only the current module",ctx.audit.split("\n").filter(x=>/^import /.test(x)).join("\n")==="import OneEightLow111FourBaseSevenLowerSixReentry");
 add("two exact public endpoints",JSON.stringify(pub)===JSON.stringify(expected));
 add("five new definitions and36 declarations",ds.length===36&&ds.filter(x=>x.kind==="def").length===5);
 add("two full literal declarations",ad.length===2&&ad.every((d,i)=>d.name==="literal_"+expected[i]&&d.kind==="theorem"&&!d.private));
 const query=text=>text.split("\n").filter(x=>/^#(?:check|print axioms)/.test(x));
 add("source four ordered check/axiom outputs",JSON.stringify(query(ctx.source))===JSON.stringify(expected.flatMap(n=>["#check "+n,"#print axioms "+n])));
 add("audit four ordered check/axiom outputs",JSON.stringify(query(ctx.audit))===JSON.stringify(expected.flatMap(n=>["#check literal_"+n,"#print axioms literal_"+n])));
 add("strict source options retained",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 2048","set_option maxHeartbeats 8000000"].every(x=>ctx.source.includes(x)&&ctx.audit.includes(x)));
 const clean=t=>t.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 add("no new axiom, sorry, admit, unsafe or opaque command",!/\b(?:axiom|sorry|admit|unsafe|opaque)\b/.test(clean(ctx.source)+"\n"+clean(ctx.audit)));
 add("no new induction or recursive finite-existence proof",!/\b(?:induction|termination_by|decreasing_by)\b/.test(clean(ctx.source)));
 const copied=["row_bit","row_high","row_low","row_ng","room_after_nonhead","low010_high100_cases","lower_base_choices","lower_small_base","lower_base_eq","lower_not_nine","lower_small_not_head","lower_small_row_bounds","lower_exit_u_div"],copyRows=[];
 for(const name of copied){const n=get(name),p=pd.find(x=>x.name===name);add("zero new credit: exact242 helper "+name,!!p&&n.block===p.block);copyRows.push({name,current_fingerprint:H.fingerprint(n.block),supplier_fingerprint:p?H.fingerprint(p.block):null});}
 const scalars=["inside_extended","seven_eighteen_bits","seven_normal_floor","seven_lower_value","six_floor","six_not_seven_normal","seven_nine_base","nine_not_seven_lower","nine_not_seven_upper","q_zero_one","middle_not_eighteen","seven_next_scalar","six_actual_one_rows"];
 for(const name of scalars){const d=get(name);add("private Nat-only helper "+name,d.private&&!/Nat\s*→\s*Nat|\b(?:Admissible|Matched|LowerMismatch|UpperMismatch|carry|nextColumns)\b/.test(d.header));}
 const observations=[
 ["lower6 room derived from lower ancestor/head10","lower_six_zero_raw_step",["have pNotHead : P i≠10 := by rw [lower.1] decide","room_after_nonhead P W i hP inside hP0 pNotHead"]],
 ["same lower phase supplier at i with derived room","lower_six_zero_raw_step",["same_lower_ancestor_phase_step P U W i hP room hGrowP hPU lower"]],
 ["matched exit room uses same pValue and baseBound","lower_six_zero_raw_step",["room_after_nonhead P W j hP room hP0 (lower_small_not_head (P j) base pValue baseBound)"]],
 ["all three physical emissions use matching row premises","lower_six_zero_raw_step",["row_ng U L j hU jL hcU","row_ng T L j hT jL hcT","row_ng R L j hR jL hcR"]],
 ["Lower9 branch explicitly rewrites each contradictory scalar alias","lower_six_zero_raw_step",["simpa only [uNine] using small.1","simpa only [uNine] using twelve.1","simpa only [uNine] using fourteen.1"]],
 ["generic uses exact242 finite consumer at i+1",expected[0],["same_lower_four_low010_has_finite_matched_exit P U W L (i+1) hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR nextEntry"]],
 ["generic retains immediate boundary alternative",expected[0],["exact Or.inl matchedExit"]],
 ["seven endpoint Q18 fixes actual y/z","existing_seven_eighteen_next",["seven_eighteen_bits (Q i) y z yBit zBit qValue qEighteen"]],
 ["seven same matched phase retains numeric base bound","existing_seven_eighteen_next",["same_matched_ancestor_phase_step P U W i 7 hP room hGrowP hPU (by decide) matched"]],
 ["all three seven successor phases retained before elimination","existing_seven_eighteen_next",["change (∃ nextBase,nextBase≤9 ∧ Matched P W j nextBase ∧ U j=7+nextBase) ∨ (LowerMismatch P W j ∧ U j+1=7) ∨ (UpperMismatch P W j ∧ U j=7+10) at phase"]],
 ["actual lower reflected-one supplier at SAME j","existing_seven_eighteen_next",["same_head_ten_lower_reflected_one P U W L j hP hU hLW hGrowP hPU hP0 room nextLower"]],
 ["Lower6 branch passes actual R0 frame","existing_seven_eighteen_next",["⟨room,nextLower,uSix,tFourteenNext,rNine,qNextEighteen,nextULow,nextTLow,nextRLow,xZero,yz.1,yz.2,aOne,bZero,cZero⟩"]],
 ["matched2 escape retains actual free c and Q0/1","existing_seven_eighteen_next",["exact Or.inl ⟨nextMatched,uNine,tNine,rZero,qActual,cBit,q_zero_one (Q j) c qActual cBit,aZero,bOne⟩"]],
 ["later selected finish/base and all old fields preserved","existing_exhaustive_seven_attachment",["obtain ⟨finish,base,after,before,bounded,matched,emission,run,tagged⟩ := state","refine ⟨finish,base,⟨after,before,bounded,matched,emission,run,tagged⟩,?_⟩"]],
 ["middle tag contradicted only under supplied Q18 guard","existing_exhaustive_seven_attachment",["intro initialEighteen baseSeven endpointEighteen","middle_not_eighteen (Q i) middle.1 initialEighteen"]],
 ["Q18 endpoint is supplied later witness/baseSeven","existing_exhaustive_seven_attachment",["have current := eighteen.2.2.2","simpa only [baseSeven] using current"]],
 ["original248 caller receives same17 inputs",expected[1],["same_small_low110_four_six_eleven_base_two_exhaustive_refinement P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state"]],
 ["caller retains whole previous result",expected[1],["refine ⟨previous,?_⟩"]],
 ["first selected finish and all six old return fields preserved",expected[1],["obtain ⟨finish,afterStart,finishRoom,allFrames,laterNines,atExit,atBaseTwo⟩ := previous.2 qFour uSix qEleven","refine ⟨finish,⟨afterStart,finishRoom,allFrames,laterNines,atExit,atBaseTwo⟩,?_⟩"]],
 ["later attachment consumes supplied248 return at exact ((finish+1)+1)",expected[1],["have current := atBaseTwo uTwelve","existing_exhaustive_seven_attachment P U W L ((finish+1)+1) hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR current.2.2.2"]]
 ];
 for(const [label,n,patterns] of observations)add(label,patterns.every(s=>has(n,s)));
 add("generic finite supplier called once",times(expected[0],"same_lower_four_low010_has_finite_matched_exit")===1);
 add("original248 caller called once",times(expected[1],"same_small_low110_four_six_eleven_base_two_exhaustive_refinement")===1);
 const l=phase.find(x=>x.name==="same_lower_ancestor_phase_step"),m=phase.find(x=>x.name==="same_matched_ancestor_phase_step"),r=ref.find(x=>x.name==="same_head_ten_lower_reflected_one");
 add("held lower phase exact small-bound/Lower9 interface",!!l&&compact(l.header).includes("nextBase ≤ 8")&&compact(l.header).includes("P (i + 1) = nextBase + 10")&&compact(l.header).includes("P (i + 1) = 9"));
 add("held matched phase exact normal/lower/upper interface",!!m&&compact(m.header).includes("P (i + 1) = base + nextBase")&&compact(m.header).includes("P (i + 1) + 1 = base")&&compact(m.header).includes("P (i + 1) = base + 10"));
 add("held lower-reflected supplier13 and correct next cut",!!r&&U.telescope(r.header).args.length===13&&compact(U.telescope(r.header).result)==="carry U (L-(i+1))=1");
 return {schema:"p196-source249-current-independent-structure-v1",rows,total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),reused_helper_blocks:copyRows,zero_new_credit_helpers:copied,scalar_helpers:scalars,supplier_headers:{lower_phase:l?.header,matched_phase:m?.header,accepted_lower_reflected_one:r?.header},native_or_old_suite_execution:0};
}
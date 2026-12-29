function review242Structure(source,audit,ancestor,middle,parent,interfaceReport){
 const rows=[],check=(name,pass)=>rows.push({name,pass:!!pass});
 function block(s,name){const re=/^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)\b/gm,m=[...s.matchAll(re)],i=m.findIndex(x=>x[1]===name);if(i<0)throw Error("missing declaration "+name);const end=i+1<m.length?m[i+1].index:(s.indexOf("#check",m[i].index)<0?s.length:s.indexOf("#check",m[i].index));return s.slice(m[i].index,end);}
 const frame=block(source,"LowerFourRunState"),exit=block(source,"LowerFourMatchedExit"),finiteDef=block(source,"LowerFourFirstMatchedExit"),raw=block(source,"lower_four_raw_step"),finite=block(source,"same_lower_four_low010_has_finite_matched_exit"),wrapper=block(source,"same_small_low110_four_six_eleven_lower_finite_exit"),scalar=block(source,"low010_high100_cases");
 const names=["same_lower_four_low010_has_finite_matched_exit","same_small_low110_four_six_eleven_lower_finite_exit"];
 check("sole direct import is exact source240",JSON.stringify([...source.matchAll(/^import (\S+)\s*$/gm)].map(m=>m[1]))===JSON.stringify(["OneEightLow111FourMiddleSuccessor"]));
 check("exact two public endpoints",JSON.stringify([...source.matchAll(/^theorem (\S+)/gm)].map(m=>m[1]))===JSON.stringify(names));
 check("exact two literal declarations",JSON.stringify([...audit.matchAll(/^theorem (\S+)/gm)].map(m=>m[1]))===JSON.stringify(names.map(n=>"literal_"+n)));
 check("exact three new state/result definitions",JSON.stringify([...source.matchAll(/^def (\S+)/gm)].map(m=>m[1]))===JSON.stringify(["LowerFourRunState","LowerFourMatchedExit","LowerFourFirstMatchedExit"]));
 check("frame keeps same lower ancestor plus U4-or9",frame.includes("i<W ∧ LowerMismatch P W i ∧ (U i=4 ∨ U i=9)"));
 check("frame keeps actual T9 R9 Q18",frame.includes("T i=9 ∧ R i=9")&&frame.includes("Q i=18"));
 check("frame actual low010",frame.includes("carry U i=0 ∧ carry T i=1 ∧ carry R i=0"));
 check("frame actual reflected-after100",frame.includes("carry U (L-(i+1))=1 ∧ carry T (L-(i+1))=0")&&frame.includes("carry R (L-(i+1))=0"));
 check("exit is at following index with derived strict room",exit.includes("let j := i+1")&&exit.includes("j+1<W ∧"));
 check("matched bases exactly0/1/2/4",exit.includes("∃ base,(base=0 ∨ base=1 ∨ base=2 ∨ base=4) ∧ Matched P W j base"));
 check("same matched predecessor ports preserved",exit.includes("P j=base ∧ carry P (j+1)=0 ∧ carry P (W-j)=0 ∧ U j=base+10"));
 check("exit current low010 and incoming reflected100 retained",exit.includes("carry U j=0 ∧ carry T j=1 ∧ carry R j=0")&&exit.includes("carry U (L-j)=1 ∧ carry T (L-j)=0 ∧ carry R (L-j)=0"));
 check("exit actual a b c remain explicit bounded bits",exit.includes("let a := carry U (L-(j+1))")&&exit.includes("let b := carry T (L-(j+1))")&&exit.includes("let c := carry R (L-(j+1))")&&exit.includes("a≤1 ∧ b≤1 ∧ c≤1"));
 check("all exit row and high quotient equations retained",exit.includes("T j=U j%10+(U j+a)%10")&&exit.includes("R j=(T j+1)%10+(T j+b)%10 ∧ Q j=R j%10+(R j+c)%10")&&exit.includes("(U j+a)/10=1 ∧ (T j+b)/10=0 ∧ (R j+c)/10=0"));
 check("small exits retain three balances and T outgoing0",exit.includes("((base=0 ∨ base=1) ∧ T j+20=2*U j+a ∧ R j=2*T j+1+b")&&exit.includes("Q j+78=8*U j+4*a+2*b+c ∧ carry T (j+1)=0"));
 check("base2 exact U12 T4 R9 Q18 reflected000",exit.includes("base=2 ∧ U j=12 ∧ T j=4 ∧ R j=9 ∧ Q j=18")&&exit.includes("a=0 ∧ b=0 ∧ c=0 ∧ carry T (j+1)=0"));
 check("base4 exact U14 T9 R9 Q18 reflected100",exit.includes("base=4 ∧ U j=14 ∧ T j=9 ∧ R j=9 ∧ Q j=18")&&exit.includes("a=1 ∧ b=0 ∧ c=0 ∧ carry T (j+1)=1"));
 check("following lowU1/R0 common and base4 T1 distinguish110",exit.includes("carry U (j+1)=1 ∧ carry R (j+1)=0"));
 check("finite result includes actual finish and whole prefix",finiteDef.includes("∃ finish,start≤finish ∧ finish+2<W")&&finiteDef.includes("∀ s,start≤s → s≤finish → LowerFourRunState P U W L s"));
 check("finite result fixes later repeats to U9",finiteDef.includes("∀ s,start<s → s≤finish → U s=9"));
 check("finite result uses same finish matched exit",finiteDef.includes("LowerFourMatchedExit P U W L finish"));
 check("strict room comes from non-head reflection",block(source,"room_after_nonhead").includes("hP.2.2.2.1 i inside")&&block(source,"room_after_nonhead").includes("rw [index,head] at reflection")&&block(source,"room_after_nonhead").includes("other reflection"));
 check("scalar lemma derives bounded U alternatives before closed cases",scalar.includes("have lower : 9≤u")&&scalar.includes("have upper : u≤14")&&scalar.includes("u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 ∨ u=14"));
 check("scalar case proof substitutes t r q before decide",scalar.includes("rcases cc with rfl | rfl <;> subst t r q <;> first | omega | decide"));
 check("no unavailable Nat.reduceEq reference",!source.includes("Nat.reduceEq"));
 check("same actual lower phase supplier applied once",raw.includes("same_lower_ancestor_phase_step P U W i hP room hGrowP hPU lower")&&(raw.match(/\bsame_lower_ancestor_phase_step\b/g)||[]).length===1);
 check("supplier exact matched upper bound8 retained",ancestor.includes("∃ nextBase, nextBase ≤ 8 ∧ Matched A V (i + 1) nextBase ∧ P (i + 1) = nextBase + 10"));
 check("supplier exact lower repeatU9 retained",ancestor.includes("LowerMismatch A V (i + 1) ∧ P (i + 1) = 9 ∧ carry A (V - (i + 2)) = 0"));
 check("raw carry transitions use the corresponding admissible rows",raw.includes("row_high U L j hU jL")&&raw.includes("row_high T L j hT jL")&&raw.includes("row_high R L j hR jL")&&raw.includes("row_ng U L j hU jL hcU")&&raw.includes("row_ng T L j hT jL hcT")&&raw.includes("row_ng R L j hR jL hcR"));
 check("matched room uses actual base<=8 rather than new caller width",raw.includes("room_after_nonhead P W j hP room hP0")&&raw.includes("lower_small_not_head (P j) base pValue baseBound"));
 check("repeat constructs whole next actual state",raw.includes("Or.inl ⟨uNine,room,nextLower,Or.inr uNine,tNineNext,rNineNext,")&&raw.includes("nextULow,nextTLow,nextRLow,aOne,bZero,cZero,qEighteen⟩"));
 check("finite induction measure is W-start bounded by fuel",finite.includes("∀ fuel start,W-start≤fuel → LowerFourRunState P U W L start")&&finite.includes("induction fuel with"));
 check("zero fuel uses strict membership contradiction",finite.includes("have inside := frame.1\n      omega"));
 check("recursive frame call decreases finite width",finite.includes("fuel_decrease W start fuel frame.1 bounded")&&finite.includes("ih (start+1) nextBound nextFrame"));
 check("recursive prefix retains original and next frame indices",finite.includes("Nat.le_trans (Nat.le_succ start) afterNext")&&finite.includes("next_le_of_ne start s afterStart same")&&finite.includes("next_lt_of_ne start s afterStart same"));
 check("immediate finite exit preserves finish=start",finite.includes("⟨start,le_rfl,exit.1,?_,?_,exit⟩"));
 check("public finite proof initializes exact W-i fuel",finite.includes("exact finite (W-i) i (Nat.le_refl _) state"));
 check("wrapper uses exact current240 public result",wrapper.includes("same_small_low110_four_middle_reduction P U W L i")&&middle.includes("theorem same_small_low110_four_middle_reduction"));
 check("wrapper whole original parent is returned directly",wrapper.includes("refine ⟨previous.1,?_⟩"));
 check("wrapper selectors are isolated scalar applications",wrapper.includes("six_selects_five (U (i+1)) base uSix entry.2.2.2.1")&&wrapper.includes("eleven_is_minimum (nextColumns (nextColumns (nextColumns U L) L) L (i+1))"));
 check("wrapper minimum follows retained support projection",wrapper.includes("_fourRange,_fiveRange,minimum,_maximum")&&wrapper.includes("have boundary := minimum"));
 check("wrapper rejects base4 endpoint with exact equality",wrapper.includes("baseFive.symm.trans four"));
 check("wrapper constructs SAME LowerU4 state at i+2",wrapper.includes("LowerFourRunState P U W L ((i+1)+1)")&&wrapper.includes("⟨inside,lower,Or.inl uFour,tNine,rNine,ul,tl,rl,innerU,innerT,innerR,qEighteen⟩"));
 check("wrapper avoids whole-context omega",!/\bomega\b/.test(wrapper));
 for(const [role,s,queryNames]of [["source",source,names],["audit",audit,names.map(n=>"literal_"+n)]]){
  const queries=[...s.matchAll(/^(#check|#print axioms)\s+(\S+)\s*$/gm)].map(m=>[m[1],m[2]]);
  check(role+" exact ordered4 queries",JSON.stringify(queries)===JSON.stringify(queryNames.flatMap(n=>[["#check",n],["#print axioms",n]])));
  check(role+" strict existing options retained",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")&&s.includes("set_option maxHeartbeats 8000000"));
  check(role+" no proof escape",!/\b(?:sorry|admit|sorryAx|native_decide)\b/.test(s)&&!/^axiom\b/m.test(s)&&!/^unsafe\b/m.test(s));
  check(role+" complete LF body",s.endsWith("\n"));
 }
 check("all current full literal interface comparisons pass",interfaceReport.failed.length===0&&interfaceReport.comparisons===79);
 return {rows,comparisons:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass)};
}

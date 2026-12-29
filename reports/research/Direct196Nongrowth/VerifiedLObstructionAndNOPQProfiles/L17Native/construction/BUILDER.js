function build(input,f) {
 const module=input.module;
 function decl(s,name){
  const start=s.indexOf("private theorem "+name);
  if(start<0)throw Error("Missing helper "+name);
  const rest=s.slice(start),m=/\n(?=(?:private )?theorem |#print axioms |end )/.exec(rest);
  return (m?rest.slice(0,m.index):rest).trimEnd()+"\n";
 }
 const helpers=[["L","fringe_carry_equations"],["L","fringe_nongrowing_equation"],["L","canonical_next_map"],["L","bit_one"],["L","one_step_clock"],["L","scalar_four"],["L","scalar_eight"],["L","scalar_growing_four"],["K","growing_balance"],["K","scalar_nongrowing_seventeen"]];
 const reused=helpers.map(([donor,name])=>({donor,name,raw:decl(input.donors[donor].raw,name)}));
 const header="import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction\n\n/-!\nSOURCE_ONLY_UNCOMPILED at construction.\nThe SAME predecessor of the supplied canonical [4,4,8,17,2/3] row is\nnongrowing, of equal width, with prefix [2,2,4,8,11]. The two last reflected\ncarry phases remain correlated with the supplied last coefficient.\nThe growing phase is excluded by symbolic carry equations, without a finite\ninverse search, occurrence premise, extra guard, or changed caller assumption.\n-/\nnamespace "+module+"\nopen DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization\nset_option autoImplicit false\nset_option Elab.async false\n\n";
 let ng=f.nongrowingHeader+f.indexBlock+"  have hLow0 : carry q 0 = 0 := rfl\n  have hBack0 : backCarry q N 0 = 0 := by\n    simpa only [backCarry,Nat.sub_zero] using hZero\n";
 for(let i=0;i<4;i++){
  const out=[4,4,8,17][i],scalar=["scalar_four","scalar_four","scalar_eight","scalar_nongrowing_seventeen"][i];
  ng+=`  have hDiv${i} : carry q ${i+1} = q ${i} / 10 := ${i===0?"rfl":"by\n    rw [carry,hLow"+i+",Nat.add_zero]"}\n`;
  ng+=`  have hStep${i} := (fringe_carry_equations q N ${i} hq (hIndex ${i} (by decide))).2\n  rw [hBack${i}] at hStep${i}\n`;
  ng+=`  have hEq${i} := fringe_nongrowing_equation q N ${i} hq (hIndex ${i} (by decide)) hZero\n  rw [h${i},hBack${i},hLow${i}] at hEq${i}\n`;
  ng+=`  have hEq${i}' : ${out} + 10 * carry q ${i+1} = 2 * q ${i} + backCarry q N ${i+1} := by\n    simpa only [Nat.add_zero,Nat.zero_add] using hEq${i}\n`;
  ng+=`  obtain ⟨hQ${i},hLow${i+1},hBack${i+1}⟩ := ${scalar}\n    (q ${i}) (carry q ${i+1}) (backCarry q N ${i+1})\n    (hBound ${i} (by decide)) (hLowBit ${i+1} (by decide)) (hBit ${i+1})\n    hDiv${i} hStep${i} hEq${i}'\n`;
 }
 ng+=f.nongrowingTail;
 const growing=f.growingHeader+f.indexBlock+f.growingProof;
 const publics=[
 {name:"no_growing_l_44817_two_three",arity:10,args:"q N hq hN hGrow h0 h1 h2 h3 h4",declaration:growing},
 {name:"l_44817_two_three_same_m",arity:12,args:"n t hn ht m l M L hm hl hL hWord",declaration:f.actual}
 ];
 const queries=publics.map(e=>"#print axioms "+e.name+"\n").join("");
 const source=header+reused.map(x=>x.raw).join("\n")+"\n"+f.scalars+growing+ng+f.actual+queries+"end "+module+"\n";
 const audit="import "+module+"\nopen DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization\nopen "+module+"\nset_option autoImplicit false\nset_option Elab.async false\n\n"+publics.map(e=>"example"+e.declaration.slice(("theorem "+e.name).length,e.declaration.indexOf(" := by"))+" :=\n  "+e.name+" "+e.args+"\n\n").join("")+queries;
 return {source,audit,reused,publics:publics.map(({declaration,...x})=>x),build_count:1,finite_enumeration:0,inverse_calls:0,native_calls:0};
}
return build;

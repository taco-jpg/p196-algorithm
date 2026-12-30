function buildEarlierEleven29(input){
 const {H,U,bareDecl}=new Function(input.utilities+"return{H,U,bareDecl};")();
 const module="P196.Direct196Nongrowth.EarlierElevenFollowingFourD",name="earlier_eleven_following_four_D_profiles";
 const parentName="three_growing_following_four_D_profiles",parent=U.signature(input.parent,parentName);
 const shifted=s=>s.replace(/\bN\b/g,"(N+1)");
 const header=input.header+"\n    "+parent.groups.slice(-3).map(shifted).join("\n    ")+" :";
 const parentReturn=shifted(parent.returnType);
 const expressions=["f (i-1)","m i","k i","j i","c i","b i","f i","a i","e i","d i","carry f (i+1)","backCarry f (N+1) i","carry a (i+1)","backCarry a (N+2) i","carry m (i+1)","backCarry m N i","carry k (i+1)","carry j (i+1)","carry c (i+1)","carry b (i+1)","backCarry k (N+1) (i+1)","backCarry j (N+1) (i+1)","backCarry c (N+1) (i+1)","backCarry b (N+1) (i+1)"];
 const rows=input.groups.map(g=>{
  const clauses=expressions.map((e,k)=>e+"="+g.tuple[k]);
  for(const [k,e]of[[0,"backCarry m N (i+1)"],[1,"backCarry f (N+1) (i+1)"]]){
   const values=[...new Set(g.free_ports.map(x=>x[k]))];if(values.length===1)clauses.push(e+"="+values[0]);
  }
  return "("+clauses.join(" ∧ ")+")";
 });
 if(rows.length!==11)throw Error("Expected eleven rows");
 const rowType=rows.join(" ∨\n      ");
 function inject(k){let x="(by omega)";if(k<rows.length-1)x="Or.inl "+x;for(let j=0;j<k;j++)x="Or.inr ("+x+")";return"exact "+x;}
 function phaseBlock(phase,name){
  const lines=["  · rcases "+name+" with ⟨hFPrevious,hKBack,hJBack,hCBack,hBBack⟩",
   "    rw [hKBack] at hKC hKJ","    rw [hJBack] at hJC hJCeq",
   "    rw [hCBack] at hCC hCB","    rw [hBBack] at hBC hBF"];
  if(phase===15){lines.push("    exfalso","    omega");return lines.join("\n");}
  if(phase===6)lines.push("    have hFZero : f i=0 := by","      rcases hRows with "+input.parent_groups.map((_,i)=>"h"+i).join(" | ")+" <;> omega");
  if(phase===5||phase===6){
   lines.push("    have hKOne : k i=1 := by omega","    have hJTwo : j i=2 := by omega","    have hCFour : c i=4 := by omega",
    "    have hMShape : m i=9 ∧ carry m (i+1)=1 ∧ backCarry m N i=0 ∧ backCarry m N (i+1)=0 := by omega");
  }else{
   lines.push("    have hKEleven : k i=11 := by omega",
    "    have hMShape : m i=18 ∧ carry m (i+1)=1 ∧ backCarry m N i=1 := by omega");
  }
  lines.push("    rcases hRows with "+input.parent_groups.map((_,i)=>"h"+i).join(" | "));
  for(let k=0;k<input.parent_groups.length;k++){
   const hits=input.groups.map((g,i)=>({g,i})).filter(({g})=>g.tuple[0]===phase&&g.parent_row===k);
   if(hits.length>1)throw Error("Ambiguous parent row join");
   lines.push("    · "+(hits.length===1?inject(hits[0].i):"exfalso; omega"));
  }
  return lines.join("\n");
 }
 const body=header+"\n    ("+parentReturn+") ∧\n    ("+rowType+") := by\n"+input.prelude+"\n"+[[5,"hFive"],[6,"hSix"],[14,"hFourteen"],[15,"hFifteen"]].map(([p,n])=>phaseBlock(p,n)).join("\n")+"\n";
 const helpers=["back_bit","nongrowing_balance","growing_balance","column_constraints"].map(n=>bareDecl(input.donor,n));
 const source="import P196.Direct196Nongrowth.ThreeGrowingFollowingFourD\n\n/-! SOURCE_ONLY_UNCOMPILED. The SAME earlier M11 chain contracts the complete predecessor result to eleven correlated profiles. -/\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nnamespace "+module+"\n\n"+helpers.join("\n\n")+"\n\n"+body+"\n#print axioms "+module+"."+name+"\nend "+module+"\n";
 const sig=U.signature(source,name);if(sig.names.length!==29)throw Error("Full29 arity");
 const audit="import "+module+"\nset_option autoImplicit false\nset_option Elab.async false\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\ntheorem audit_"+name+"\n    "+sig.source_type+" := by\n  exact "+module+"."+name+" "+sig.names.join(" ")+"\n\n#print axioms "+module+"."+name+"\n";
 const metadata={schema:"p196-earlier-eleven-full29-source-v1",status:"SOURCE_ONLY_UNCOMPILED",module,endpoint:name,full_arity:29,arguments:sig.names,complete_type:sig.source_type,source:H.textPin(source),audit:H.textPin(audit),parent:H.textPin(input.parent),donor:H.textPin(input.donor),parent_full_arity:15,whole_parent_result_retained:true,groups:input.groups,preparation:input.preparation,scope:"Same column, Mprevious11/current lowerM1; four NG predecessors and the exact phase/back correlations. Fprevious15 impossible; Mcurrent9/18, Kcurrent1/11. Following M/F ports retain their exact free correlations. No new forward guard or actual196 occurrence claim.",native:null};
 return{source,audit,metadata:JSON.stringify(metadata,null,2)+"\n",body,rows,parent_return:parentReturn};
}
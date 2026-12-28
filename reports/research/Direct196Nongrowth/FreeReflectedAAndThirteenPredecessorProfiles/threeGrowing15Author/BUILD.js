function buildThreeGrowingFollowing15(input){
 const {H,U,bareDecl}=new Function(input.utilities+"return{H,U,bareDecl};")();
 const module="P196.Direct196Nongrowth.ThreeGrowingFollowingFourD",name="three_growing_following_four_D_profiles";
 const groups=input.groups;
 if(groups.length!==13)throw Error("Expected thirteen retained correlated rows");
 const expressions=["f i","a i","e i","d i","carry f (i+1)","backCarry f N i","carry a (i+1)","backCarry a (N+1) i"];
 const rows=groups.map(g=>{
   const clauses=expressions.map((x,k)=>x+"="+g.tuple[k]);
   clauses.push("("+g.phases.map(x=>"f (i-1)="+x).join(" ∨ ")+")");
   const nextF=[...new Set(g.free_ports.map(x=>x[1]))];
   if(nextF.length===1)clauses.push("backCarry f N (i+1)="+nextF[0]);
   for(const k of [2,3])if(new Set(g.free_ports.map(x=>x[k])).size!==2)throw Error("Unexpected constrained following A/E reflected bit");
   if(g.tuple[8]!==1||g.tuple[9]!==1)throw Error("Common E outputs mismatch");
   return "("+clauses.join(" ∧ ")+")";
 });
 const rowType=rows.join(" ∨\n      ");
 function inject(k){
   let x="(by omega)";
   if(k<groups.length-1)x="Or.inl "+x;
   for(let j=0;j<k;j++)x="Or.inr ("+x+")";
   return "exact "+x;
 }
 function phaseProof(phase,phaseName,family){
   const out=["      · rcases "+phaseName+" with ⟨hFPrev,hFLow,hFBackPrev⟩"];
   if(family===1)out.push("        have hFRel : a i+10*carry f (i+1)=f i+5+backCarry f N i := by omega");
   out.push("        have hFValues : "+Array.from({length:19},(_,n)=>"f i="+n).join(" ∨ ")+" := by omega");
   out.push("        rcases hFValues with "+Array.from({length:19},(_,n)=>"hF"+n).join(" | "));
   for(let n=0;n<=18;n++){
     const matches=groups.map((g,k)=>({g,k})).filter(({g})=>g.tuple[0]===n&&g.phases.includes(phase));
     if(matches.length===0){out.push("        · exfalso; omega");continue;}
     if(matches.length===1){out.push("        · "+inject(matches[0].k));continue;}
     if(matches.length!==2)throw Error("Ambiguous row family");
     out.push("        · have hFNextBack : backCarry f N (i+1)=0 ∨ backCarry f N (i+1)=1 := by omega");
     out.push("          rcases hFNextBack with hFNextBack | hFNextBack");
     for(const bit of [0,1]){
       const selected=matches.filter(({g})=>g.free_ports.some(x=>x[0]===phase&&x[1]===bit));
       if(selected.length!==1)throw Error("No unique correlated branch");
       out.push("          · "+inject(selected[0].k));
     }
   }
   return out.join("\n");
 }
 const body=input.header+"\n    carry e (i+1)=1 ∧ backCarry e (N+2) i=1 ∧\n    ("+rowType+") := by\n"+input.prelude+"\n  have hRows : "+rowType+" := by\n    rcases hPrevious with hFirst | hSecond\n"+input.family1+"\n"+phaseProof(5,"hPhaseFirst",1)+"\n"+phaseProof(14,"hPhaseSecond",1)+"\n"+input.family2+"\n"+phaseProof(6,"hPhaseFirst",2)+"\n"+phaseProof(15,"hPhaseSecond",2)+"\n  have hELower : 11≤e i := by\n    rcases hRows with "+groups.map((_,k)=>"h"+k).join(" | ")+" <;> omega\n  have hELowNext : carry e (i+1)=1 := by omega\n  have hEBack : backCarry e (N+2) i=1 := by omega\n  exact ⟨hELowNext,hEBack,hRows⟩\n";
 const helpers=["back_bit","growing_balance","column_constraints"].map(n=>bareDecl(input.donor,n));
 const source="import P196.Foundations.LychrelDigitSums\n\n/-! SOURCE_ONLY_UNCOMPILED. Exact thirteen correlated predecessor profiles for the four allowed D values. -/\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nnamespace "+module+"\n\n"+helpers.join("\n\n")+"\n\n"+body+"\n#print axioms "+module+"."+name+"\nend "+module+"\n";
 const sig=U.signature(source,name);
 if(sig.names.length!==15)throw Error("Full15 input count mismatch");
 const audit="import "+module+"\nset_option autoImplicit false\nset_option Elab.async false\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\ntheorem audit_"+name+"\n    "+sig.source_type+" := by\n  exact "+module+"."+name+" "+sig.names.join(" ")+"\n\n#print axioms "+module+"."+name+"\n";
 const metadata={schema:"p196-three-growing-following-four-D-full15-source-v1",module,endpoint:name,status:"SOURCE_ONLY_UNCOMPILED",full_arity:15,arguments:sig.names,complete_type:sig.source_type,source:H.textPin(source),audit:H.textPin(audit),donor:H.textPin(input.donor),literal_helpers:["back_bit","growing_balance","column_constraints"],enumeration:input.enumeration,groups,construction_cases:76,following_F_reflected_branches:2,scope:"Exact retained previous F/A/E rows and D4/5/6/9. Previous-F phases remain correlated; following A/E reflected bits stay free. No Qzero, S/V reflected-zero or new future guard premise.",native:null};
 return {source,audit,metadata:JSON.stringify(metadata,null,2)+"\n",rows,body};
}
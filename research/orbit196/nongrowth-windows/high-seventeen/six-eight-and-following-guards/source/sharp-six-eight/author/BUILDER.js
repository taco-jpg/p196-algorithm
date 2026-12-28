function sharpenSixEight(input){
 const {U}=new Function(input.engine+input.parser+"return{U};")(),changes=[];
 function replaceOne(raw,old,value,label,anchor){if(raw.split(old).length!==2)throw Error("nonunique "+label);changes.push({label,old,new:value,anchor});return raw.replace(old,value);}
 const badScalar="     (f=8 ∧ j=17 ∧ c=14 ∧ b=9 ∧ bn=0 ∧ kb=0 ∧ jb=0 ∧ cb=1 ∧ bb=0) ∨\n";
 const badPhysical="     (f i=8 ∧ j i=17 ∧ c i=14 ∧ b i=9 ∧ carry b (i+1)=0 ∧ backCarry k L (i+1)=0 ∧ backCarry j L (i+1)=0 ∧ backCarry c L (i+1)=1 ∧ backCarry b L (i+1)=0) ∨\n";
 const helper="private theorem narrow_high_small_last_carry (b f bn bb : Nat)\n    (_hB : b≤18) (_hBB : bb≤1) (_hLowLower : 10*bn≤b)\n    (_hBackLower : 10≤b+bb) (_hF : f≤8)\n    (_hMap : f+10*(bn+1)=2*b+bb) : bn=1 := by\n  omega\n";
 const oldScalar=U.decl(input.source,"narrow_six_seven_eight_profiles"),cut=oldScalar.indexOf(":= by");
 if(!oldScalar.includes(badScalar))throw Error("scalar row");
 const newScalar=oldScalar.slice(0,cut).replace(badScalar,"")+String.raw`:= by
  have hK : k=8 := by omega
  have hFBound : f≤8 := by
    rcases _hF with hSix | hSeven | hEight <;> omega
  have hBn := narrow_high_small_last_carry b f bn bb
    _hB.1 _hB.2.1 _hB.2.2.1 _hB.2.2.2.2.1 hFBound _hBMap
  rcases _hF with hSix | hSeven | hEight <;> omega
`;
 const oldFirst=U.decl(input.source,"six_seven_eight_profiles"),newFirst=oldFirst.replace(badPhysical,"");if(newFirst===oldFirst)throw Error("physical row");
 const oldMain=U.decl(input.source,"six_seven_eight_older_profiles"),start=oldMain.indexOf("  have hKNext := column_constraints"),end=oldMain.indexOf("  have hKBack :");if(start<0||end<start)throw Error("main block");
 const room="  have hNextL : i+1<N+1 := Nat.lt_trans hRoom (Nat.lt_succ_self N)\n";
 const newMain=(oldMain.slice(0,start)+"  have hRows := hBase.2.2.2.2\n"+oldMain.slice(end)).replace(room,"");
 const oldUnused=U.decl(input.source,"narrow_next_two_zero_back"),anchor=input.source.slice(input.source.indexOf(oldUnused)+oldUnused.length).slice(0,160);
 let source=input.source;
 source=replaceOne(source,oldScalar,helper+"\n"+newScalar,"scalar three-row sharpening");
 source=replaceOne(source,oldFirst,newFirst,"full24 conclusion stronger; inputs literal");
 source=replaceOne(source,oldMain,newMain,"full32 redundant exclusion removed");
 source=replaceOne(source,oldUnused,"","unused private helper removed",anchor);
 const oldDoc=input.source.slice(input.source.indexOf("/-!"),input.source.indexOf("-/")+2);
 const newDoc="/-!\nSOURCE_ONLY_UNCOMPILED. Same full24 inputs now yield three necessary correlated six/seven/eight rows with exact next carries. The formerly listed F8/J17/C14/B9 alternative is already excluded by the local B reflected-carry bound; no realizability is claimed. The same full32 older frame additionally forces M18 和 next K>=8. Strict i+1<N 和 the full32 public type remain literal.\n-/";
 source=replaceOne(source,oldDoc,newDoc,"correct necessary-disjunction description");
 let inverse=source;for(const c of [...changes].reverse()){if(c.new){if(inverse.split(c.new).length!==2)throw Error("inverse "+c.label);inverse=inverse.replace(c.new,c.old);}else{if(inverse.split(c.anchor).length!==2)throw Error("deletion anchor");inverse=inverse.replace(c.anchor,c.old+c.anchor);}}
 if(inverse!==input.source)throw Error("whole source inverse");
 if(input.audit.split(badPhysical).length!==2)throw Error("audit row");const audit=input.audit.replace(badPhysical,"");
 const marker="#print axioms P196.Direct196Nongrowth.OneFiveTwoSixEightRefinement.six_seven_eight_profiles";
 if(audit.slice(audit.indexOf(marker))!==input.audit.slice(input.audit.indexOf(marker)))throw Error("full32 audit suffix");
 if(U.signature(source,"six_seven_eight_older_profiles").header!==U.signature(input.source,"six_seven_eight_older_profiles").header)throw Error("full32 type");
 if(U.signature(source,"six_seven_eight_profiles").binderText!==U.signature(input.source,"six_seven_eight_profiles").binderText)throw Error("full24 inputs");
 const other=["back_bit","nongrowing_balance","column_constraints","growing_balance","growth_identity","narrow_older_eighteen","narrow_eighteen_output_lower"];
 for(const name of other)if(U.decl(source,name)!==U.decl(input.source,name))throw Error("private "+name);
 return{source,audit,helper,scalar:newScalar,delta:{schema:"p196-six-eight-three-row-sharpening-v1",predecessor:input.source_pin,changes,audit_removed_row:badPhysical,whole_source_inverse:true,full32_header_literal:true,full32_audit_suffix_literal:true,full24_arguments_literal:true,full24_conclusion:"Three necessary alternatives, same premises; formerly included impossible local row removed.",other_private_declarations_literal:other,old_review_reused:[754,18],native:0},endpoints:["six_seven_eight_profiles","six_seven_eight_older_profiles"].map(name=>{const s=U.signature(source,name);return{name,arity:s.names.length,arguments:s.names,header:s.header,return_type:s.returnType};})};
}
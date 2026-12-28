return function(I){
 const edits=[
 ["(hAE : E+10*an=A+8+ab)","(hAE : E+10*(an+0)=A+8+0+ab)"],
 ["(hED : D+10*(en+1)=E+12+eb)","(hED : D+10*(en+1)=E+11+1+eb)"],
 ["(hAE : E+10*an=A+10)","(hAE : E+10*(an+0)=A+9+1+0)"],
 ["(hED : D+10*en=E+2+eb)","(hED : D+10*(en+0)=E+2+0+eb)"]];
 let base=I.baseScalars;for(const[a,b]of edits){if(base.split(a).length!==2)throw Error("scalar edit multiplicity");base=base.replace(a,b);}
 const arm=(j,n,t)=>j===n-1?"Or.inr (".repeat(j)+t+")".repeat(j):"Or.inr (".repeat(j)+"Or.inl ("+t+")"+")".repeat(j);
 const rows=I.groups.map((g,j)=>{const t=g.tuple;return {index:j,F:t[0],A:t[1],E:t[2],D:t[3],n:t[4],b:t[5],c:t[7],special:[4,9,10,12].includes(j),l:j===4?0:1,x:g.free_ports[0][1]};});
 const window="(hF : F≤18 ∧ n≤1 ∧ b≤1 ∧ x≤1 ∧ l≤1 ∧\n      10*n≤F+l ∧ F+l≤10*n+9 ∧ 10*b≤F+x ∧ F+x≤10*b+9)";
 function rowType(r,first){const a=["F="+r.F,"A="+r.A,"D="+r.D,"n="+r.n,"b="+r.b];if(first)a.push("c="+r.c);if(r.special)a.push("l="+r.l,"x="+r.x);return "("+a.join(" ∧ ")+")";}
 const cases=[];
 function scalarProof(first){
  const rs=first?rows.slice(0,11):rows.slice(11);
  let s="  have hn : n=0 ∨ n=1 := by omega\n  have hb : b=0 ∨ b=1 := by omega\n";
  if(first)s+="  have hcCases : c=0 ∨ c=1 := by omega\n";
  s+="  rcases hD with rfl | rfl | rfl | rfl\n";
  for(const D of [4,5,6,9]){
   s+="  · ";if(first)s+="rcases hcCases with rfl | rfl\n";
   for(const c of first?[0,1]:[0]){
    const p=first?"    ":"  ",A=first?D+9*c-1:D-3;
    s+=(first?p+"· ":"")+"have hAValue : A="+A+" := by omega\n"+p+"  subst A\n"+p+"  rcases hn with rfl | rfl\n";
    for(const n of [0,1]){
     s+=p+"  · rcases hb with rfl | rfl\n";
     for(const b of [0,1]){
      const r=rs.find(q=>q.A===A&&q.D===D&&q.n===n&&q.b===b&&(!first||q.c===c));
      cases.push({lemma:first?"first":"second",D,c:first?c:null,A,n,b,row:r?.index??null});
      const ind=p+"    ";if(!r){s+=ind+"· omega\n";continue;}
      s+=ind+"· have hFValue : F="+r.F+" := by omega\n"+ind+"  subst F\n";
      if(r.special)s+=ind+"  have hlValue : l="+r.l+" := by omega\n"+ind+"  have hxValue : x="+r.x+" := by omega\n";
      const tuple="⟨"+Array(first?6:5).fill("rfl").concat(r.special?["hlValue","hxValue"]:[]).join(",")+"⟩";
      s+=ind+"  exact "+arm(rs.indexOf(r),rs.length,tuple)+"\n";
     }
    }
   }
  }
  return s;
 }
 const first="private theorem repair_first_f_rows\n    (F A D n b x l c : Nat)\n    "+window+"\n    (hc : c≤1) (hD : D=4 ∨ D=5 ∨ D=6 ∨ D=9)\n    (hA : A+1=D+9*c) (hEq : A+10*n=F+5+b) :\n    "+rows.slice(0,11).map(r=>rowType(r,true)).join(" ∨\n    ")+" := by\n"+scalarProof(true);
 const second="private theorem repair_second_f_rows\n    (F A D n b x l : Nat)\n    "+window+"\n    (hD : D=4 ∨ D=5 ∨ D=6 ∨ D=9)\n    (hA : A+3=D) (hEq : A+10*n=F+6+b) :\n    "+rows.slice(11).map(r=>rowType(r,false)).join(" ∨\n    ")+" := by\n"+scalarProof(false);
 const pr=(name,j)=>name+".2".repeat(j)+(j===8?"":".1");
 const tup=(name,ids)=>"⟨"+ids.map(j=>pr(name,j)).join(",")+"⟩";
 const fWindow=tup("hFC",[0,2,3,4,1,5,6,7,8]);

 let proof=String.raw`  have hRoomA : i<N+1 := Nat.lt_trans hRoom.2 (Nat.lt_succ_self N)
  have hRoomE : i<N+2 := Nat.lt_trans hRoomA (Nat.lt_succ_self (N+1))
  have hFC := column_constraints f N i hf hRoom.2
  have hAC := column_constraints a (N+1) i ha hRoomA
  have hEC := column_constraints e (N+2) i he hRoomE
  have hFA := growing_balance f N i hf hRoom.1 hRoom.2 hGrowth.1
  have hAE := growing_balance a (N+1) i ha hRoom.1 hRoomA hGrowth.2.1
  have hED := growing_balance e (N+2) i he hRoom.1 hRoomE hGrowth.2.2
  rw [hMaps.1] at hFA
  rw [hMaps.2.1,hPreviousBackA] at hAE
  rw [hMaps.2.2] at hED
  have hDInterval : 4≤d i ∧ d i≤9 := by
    rcases hDOptions with h | h | h | h
    · rw [h]; exact ⟨by decide,by decide⟩
    · rw [h]; exact ⟨by decide,by decide⟩
    · rw [h]; exact ⟨by decide,by decide⟩
    · rw [h]; exact ⟨by decide,by decide⟩
  rcases hPrevious with hFirst | hSecond
`;
 function publicRows(first){
  const rs=first?rows.slice(0,11):rows.slice(11),kind=first?"first":"second";
  let s="  · rcases "+(first?"hFirst":"hSecond")+" with ⟨hFPhase,hPrevA,hPrevE,hLowA,hLowE,hBackE"+(first?"":",hBackA")+"⟩\n";
  s+="    rw [hLowA"+(first?"":",hBackA")+"] at hAC\n    rw [hLowE] at hEC\n    rw [hPrevA,hLowA"+(first?"":",hBackA")+"] at hAE\n    rw [hPrevE,hLowE,hBackE] at hED\n";
  s+="    have hAEProfile := repair_"+kind+"_ae\n      (a i) (e i) (d i) (carry a (i+1)) "+(first?"(backCarry a (N+1) i) ":"")+"(backCarry a (N+1) (i+1))\n      (carry e (i+1)) (backCarry e (N+2) i) (backCarry e (N+2) (i+1))\n      "+tup("hAC",first?[0,2,3,4,5,6,7,8]:[0,2,4,5,6,8])+"\n      "+tup("hEC",[0,2,3,4,5,6,7,8])+"\n      hDInterval hAE hED\n";
  s+="    rcases hAEProfile with "+(first?"⟨hENext,hEBack,hERel,hANeq,hARel⟩":"⟨hANeq,hENext,hEBack,hERel,hARel⟩")+"\n";
  s+="    have hFBalance := repair_"+kind+"_f_balance\n      (f i) (f (i-1)) (carry f i) (backCarry f N (i-1))\n      (backCarry f N i) (a i) (carry f (i+1)) hFPhase hFA\n";
  s+="    have hRows := repair_"+kind+"_f_rows\n      (f i) (a i) (d i) (carry f (i+1)) (backCarry f N i)\n      (backCarry f N (i+1)) (carry f i)"+(first?" (backCarry a (N+1) i)":"")+"\n      "+fWindow+(first?" "+pr("hAC",3):"")+" hDOptions hARel hFBalance\n";
  s+="    have hParent : f (i-1)="+(first?5:6)+" ∨ f (i-1)="+(first?14:15)+" :=\n      hFPhase.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)\n";
  if(first)s+="    have hPhaseZero : carry f i=0 → f (i-1)=5 := by\n      intro hZero\n      rcases hFPhase with h | h\n      · exact h.1\n      · cases (h.2.1.symm.trans hZero)\n";
  s+="    have hPhaseOne : carry f i=1 → f (i-1)="+(first?14:15)+" := by\n      intro hOne\n      rcases hFPhase with h | h\n      · cases (h.2.1.symm.trans hOne)\n      · exact h.1\n    refine ⟨hENext,hEBack,?_⟩\n    rcases hRows with "+rs.map((r,j)=>"h"+j).join(" | ")+"\n";
  for(let j=0;j<rs.length;j++){
   const r=rs[j];s+="    · rcases h"+j+" with ⟨hFValue,hAValue,hDValue,hNextValue,hBackValue"+(first?",hABValue":"")+(r.special?",hLowValue,hNextBackValue":"")+"⟩\n";
   s+="      have hEValue : e i="+r.E+" := hERel.trans (congrArg (fun t : Nat => t+7) hDValue)\n";
   const tail=r.special?(r.l===0?"hPhaseZero hLowValue":"hPhaseOne hLowValue")+",hNextBackValue":"hParent";
   const fields=["hFValue","hAValue","hEValue","hDValue","hNextValue","hBackValue",first?"hANeq.trans hABValue":"hANeq",first?"hABValue":"hBackA",tail];
   s+="      exact "+arm(r.index,13,"⟨"+fields.join(",")+"⟩")+"\n";
  }
  return s;
 }
 proof+=publicRows(true)+publicRows(false);
 const helpers=base+"\n\n"+first+"\n"+second+"\n",newDecl=I.originalHeader+":= by\n"+proof;
 if(I.originalSource.split(I.originalDeclaration).length!==2)throw Error("original declaration multiplicity");
 return {source:I.originalSource.replace(I.originalDeclaration,helpers+newDecl),audit:I.audit,helpers,publicProof:proof,scalarCasePlan:cases,normalizationEdits:edits,inverse:{insertedHelpers:helpers,beforeDeclaration:I.originalDeclaration,afterDeclaration:newDecl},status:"SOURCE_ONLY_UNCOMPILED_NATIVE_CONTINUATION_NOT_REQUESTED"};
};
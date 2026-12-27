function buildReflected101(input){
 const {H,U}=new Function(input.engine+input.parser+"return {H,U};")();
 for(const d of input.dependencies)U.exactPin(d.raw,d.pin,d.role);
 const scalar=[];
 scalar.push("private theorem narrow_previous_three (b bn : Nat)\n    (_hbn : bn≤1) (_hLo : 10*b≤3+bn) : b=0 := by\n  omega");
 scalar.push("private theorem narrow_previous_twelve (b bn : Nat)\n    (_hb : b≤1) (_hHi : 12+bn≤10*b+9) : b=1 := by\n  omega");
 scalar.push("private theorem narrow_twelve_map (s q n b : Nat)\n    (_hMap : s+10*(n+1)=q+12+1+b) : s+10*n=q+3+b := by\n  omega");
 scalar.push("private theorem narrow_distinct_modes (x : Nat)\n    (_hThree : x=3) (_hTwelve : x=12) : False := by\n  omega");
 scalar.push(`private theorem narrow_four_q_profiles (s q n b bn : Nat)
    (_hn : n≤1) (_hb : b≤1) (_hbn : bn≤1)
    (_hLo : 10*n≤q+1) (_hBackLo : 10*b≤q+bn)
    (_hBackHi : q+bn≤10*b+9) (_hS : s≤4 ∨ s=9)
    (_hResidue : s%5≠2 ∧ s%5≠3)
    (_hMap : s+10*n=q+3+b) :
    (q=1 ∧ b=0 ∧ n=0 ∧ s=4) ∨
    (q=6 ∧ b=0 ∧ n=0 ∧ s=9) ∨
    (q=10 ∧ b=1 ∧ n=1 ∧ s=4) ∨
    (q=15 ∧ b=1 ∧ n=1 ∧ s=9) := by
  have hNCases : n=0 ∨ n=1 := by omega
  rcases hNCases with hZero | hOne <;> omega`);
 for(const s of [4,9])scalar.push(`private theorem narrow_sv_${s} (v sn vn sbn vbn : Nat)
    (_hSB : ${s}+sbn≤9) (_hVB : v+vbn≤9)
    (_hSLo : 10*sn≤${s+1}) (_hSHi : ${s+1}≤10*sn+9)
    (_hVLo : 10*vn≤v+1) (_hVHi : v+1≤10*vn+9)
    (_hMap : v+10*sn=2*${s}+1+sbn) :
    v=9 ∧ sbn=0 ∧ vbn=0 ∧ sn=${s===4?0:1} ∧ vn=1 := by
  omega`);
 for(const row of input.rows){
   const back=row.mode===3?[0,1,1]:[1,0,0],low=[1,0,1],targets=[row.u,row.r,row.q],values=[row.d,row.u,row.r];
   for(let k=0;k<3;k++){
     const name="narrow_"+["d","u","r"][k]+"_"+row.mode+"_"+row.q;
     scalar.push(`private theorem ${name} (x n bn : Nat)
    (_hn : n≤1) (_hbn : bn≤1)
    (_hLo : 10*n≤x+${low[k]}) (_hHi : x+${low[k]}≤10*n+9)
    (_hBackLo : 10*${back[k]}≤x+bn) (_hBackHi : x+bn≤10*${back[k]}+9)
    (_hMap : ${targets[k]}+10*(n+${back[k]})=2*x+${low[k]}+bn) :
    x=${values[k]} ∧ n=${row.l[k]} ∧ bn=${row.b[k]} := by
  omega`);
   }
 }
 function rowType(r){return `(d i=${r.d} ∧ u i=${r.u} ∧ r i=${r.r} ∧ q i=${r.q} ∧ s i=${r.s} ∧ backCarry d N (i+1)=${r.b[0]} ∧ backCarry u N (i+1)=${r.b[1]} ∧ backCarry r N (i+1)=${r.b[2]} ∧ backCarry q N i=${r.qb} ∧ carry d (i+1)=${r.l[0]} ∧ carry u (i+1)=${r.l[1]} ∧ carry r (i+1)=${r.l[2]} ∧ carry q (i+1)=${r.ql} ∧ carry s (i+1)=${r.sl})`;}
 const returnType=`v i=9 ∧ (s i=4 ∨ s i=9) ∧
    backCarry s (N+1) (i+1)=0 ∧ backCarry v (N+1) (i+1)=0 ∧
    carry v (i+1)=1 ∧
    (q (i-1)=3 → 7≤d i ∧ d i≤8 ∧
      (${input.rows.filter(r=>r.mode===3).map(rowType).join(" ∨\n       ")})) ∧
    (q (i-1)=12 → 9≤d i ∧ d i≤11 ∧
      (${input.rows.filter(r=>r.mode===12).map(rowType).join(" ∨\n       ")}))`;
 let proof=`  have hiN : i<N := by omega
  have hiS : i<N+1 := by omega
  have hiPrev : i-1<N := by omega
  have hPred : i-1+1=i := by omega
  have hDI := column_constraints d N i hd hiN
  have hUI := column_constraints u N i hu hiN
  have hRI := column_constraints r N i hr hiN
  have hQI := column_constraints q N i hq hiN
  have hSI := column_constraints s (N+1) i hs hiS
  have hVI := column_constraints v (N+1) i hv hiS
  have hQPreviousBounds := column_constraints q N (i-1) hq hiPrev
  rw [hPred] at hQPreviousBounds
  have hDMap := nongrowing_balance d N i hd hiN hDNG
  rw [hDU i hiN] at hDMap
  have hUMap := nongrowing_balance u N i hu hiN hUNG
  rw [hUR i hiN] at hUMap
  have hRMap := nongrowing_balance r N i hr hiN hRNG
  rw [hRQ i hiN] at hRMap
  have hQMap := growing_balance q N i hq hi hiN hQG
  rw [hQS i hiN] at hQMap
  have hSMap := nongrowing_balance s (N+1) i hs hiS hSNG
  rw [hSV i hiS] at hSMap
  rcases hLow with ⟨hLD,hLU,hLR,hLS,hLV⟩
  rcases hBack with ⟨hBS,hBV⟩
  have hSBackUpper := narrow_zero_back_upper (s i) (backCarry s (N+1) i)
    (backCarry s (N+1) (i+1)) hBS hSI.2.2.2.2.2.2.2.2
  have hVBackUpper := narrow_zero_back_upper (v i) (backCarry v (N+1) i)
    (backCarry v (N+1) (i+1)) hBV hVI.2.2.2.2.2.2.2.2
  have hSLo : 10*carry s (i+1)≤s i+1 := by
    simpa only [hLS] using hSI.2.2.2.2.2.1
  have hSHi : s i+1≤10*carry s (i+1)+9 := by
    simpa only [hLS] using hSI.2.2.2.2.2.2.1
  have hVLo : 10*carry v (i+1)≤v i+1 := by
    simpa only [hLV] using hVI.2.2.2.2.2.1
  have hVHi : v i+1≤10*carry v (i+1)+9 := by
    simpa only [hLV] using hVI.2.2.2.2.2.2.1
  have hSMapSmall : v i+10*carry s (i+1)=2*s i+1+backCarry s (N+1) (i+1) := by
    simpa only [hBS,hLS,Nat.add_zero] using hSMap
  have hSLocal := narrow_sv_cases (s i) (v i) (carry s (i+1))
    (backCarry s (N+1) (i+1)) (backCarry v (N+1) (i+1))
    hSI.2.2.1 hSBackUpper hVBackUpper hSLo hSHi hSMapSmall
  rcases hMode with hThree | hTwelve
`;
 const orProof=(index,body)=>index===0?"Or.inl ("+body+")":"Or.inr ("+orProof(index-1,body)+")";
 for(const mode of [3,12]){
   proof+="  · rcases "+(mode===3?"hThree":"hTwelve")+" with ⟨hQPrev,hLQ,hBD,hBU,hBR⟩\n";
   if(mode===3)proof+=`    have hQPreviousBack := narrow_previous_three (backCarry q N (i-1))
      (backCarry q N i) hQI.2.2.2.1
      (by simpa only [hQPrev] using hQPreviousBounds.2.2.2.2.2.2.2.1)
    have hQMapSmall : s i+10*carry q (i+1)=q i+3+backCarry q N i := by
      simpa only [hQPrev,hLQ,hQPreviousBack,Nat.add_zero] using hQMap
    have hQLo0 : 10*carry q (i+1)≤q i := by
      simpa only [hLQ,Nat.add_zero] using hQI.2.2.2.2.2.1
    have hQLo : 10*carry q (i+1)≤q i+1 :=
      Nat.le_trans hQLo0 (Nat.le_succ (q i))
`;
   else proof+=`    have hQPreviousBack := narrow_previous_twelve (backCarry q N (i-1))
      (backCarry q N i) hQPreviousBounds.2.2.2.1
      (by simpa only [hQPrev] using hQPreviousBounds.2.2.2.2.2.2.2.2)
    have hQMapMode : s i+10*(carry q (i+1)+1)=q i+12+1+backCarry q N i := by
      simpa only [hQPrev,hLQ,hQPreviousBack] using hQMap
    have hQMapSmall := narrow_twelve_map (s i) (q i) (carry q (i+1))
      (backCarry q N i) hQMapMode
    have hQLo : 10*carry q (i+1)≤q i+1 := by
      simpa only [hLQ] using hQI.2.2.2.2.2.1
`;
   proof+=`    have hQCases := narrow_four_q_profiles (s i) (q i) (carry q (i+1))
      (backCarry q N i) (backCarry q N (i+1))
      hQI.2.2.1 hQI.2.2.2.1 hQI.2.2.2.2.1 hQLo
      hQI.2.2.2.2.2.2.2.1 hQI.2.2.2.2.2.2.2.2 hSLocal hResidue hQMapSmall
    rcases hQCases with hOne | hSix | hTen | hFifteen
`;
   input.rows.filter(r=>r.mode===mode).forEach((row,idx)=>{
     const qcase=["hOne","hSix","hTen","hFifteen"][idx];
     proof+="    · rcases "+qcase+" with ⟨hQVal,hQBack,hQLow,hSVal⟩\n";
     proof+=`      have hSV := narrow_sv_${row.s} (v i) (carry s (i+1)) (carry v (i+1))
        (backCarry s (N+1) (i+1)) (backCarry v (N+1) (i+1))
        (by simpa only [hSVal] using hSBackUpper) hVBackUpper
        (by simpa only [hSVal] using hSLo)
        (by simpa only [hSVal] using hSHi) hVLo hVHi
        (by simpa only [hSVal] using hSMapSmall)
`;
     for(const ch of ["R","U","D"]){
       const x=ch.toLowerCase(),target=ch==="R"?"hQVal":ch==="U"?"hR.1":"hU.1";
       proof+=`      have h${ch} := narrow_${x}_${mode}_${row.q} (${x} i) (carry ${x} (i+1))
        (backCarry ${x} N (i+1)) h${ch}I.2.2.1 h${ch}I.2.2.2.2.1
        (by simpa only [hL${ch}] using h${ch}I.2.2.2.2.2.1)
        (by simpa only [hL${ch}] using h${ch}I.2.2.2.2.2.2.1)
        (by simpa only [hB${ch}] using h${ch}I.2.2.2.2.2.2.2.1)
        (by simpa only [hB${ch}] using h${ch}I.2.2.2.2.2.2.2.2)
        (by simpa only [${target},hL${ch},hB${ch}] using h${ch}Map)
`;
     }
     const tuple="⟨hD.1,hU.1,hR.1,hQVal,hSVal,hD.2.2,hU.2.2,hR.2.2,hQBack,hD.2.1,hU.2.1,hR.2.1,hQLow,hSV.2.2.2.1⟩";
     const ors=idx===3?"Or.inr (Or.inr (Or.inr ("+tuple+")))":orProof(idx,tuple);
     const lo=mode===3?7:9,hi=mode===3?8:11;
     const branch=`(fun _ => ⟨(by simpa only [hD.1] using (show ${lo}≤${row.d} from by decide)),
          (by simpa only [hD.1] using (show ${row.d}≤${hi} from by decide)),
          ${ors}⟩)`;
     const contradiction="(fun hOther => False.elim (narrow_distinct_modes (q (i-1)) "+(mode===3?"hQPrev hOther":"hOther hQPrev")+"))";
     proof+=`      exact ⟨hSV.1,${row.s===4?"Or.inl":"Or.inr"} hSVal,hSV.2.1,hSV.2.2.1,hSV.2.2.2.2,
        ${mode===3?branch+",\n        "+contradiction:contradiction+",\n        "+branch}⟩
`;
   });
 }
 const declaration="theorem after_twelve_thirteen_guarded_profiles"+input.binders+" :\n    "+returnType+" := by\n"+proof;
 const whole=input.helpers.map(h=>h.body).join("\n\n")+"\n\n"+scalar.join("\n\n")+"\n\n"+declaration;
 const bi={engine:input.engine,parser:input.parser,module:input.module,imports:["P196.Foundations.LychrelDigitSums"],opens:"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization",note:"SOURCE_ONLY_UNCOMPILED. Shared SAME future15 reflected101 classification. Full original30 interface, exact eight correlated rows and guard retained. Six primitive helpers reused literally; new narrow universal arithmetic proofs avoid a large global omega context. No DATA or orbit witness is assumed.",endpoints:[{name:"after_twelve_thirteen_guarded_profiles",arity:30,declaration:whole}],dependencies:input.dependencies};
 const build=new Function(input.moduleBuilder+"return buildActualPortModule;")();
 return{...build(bi),declaration,scalar_helpers:scalar,build_input:bi};
}

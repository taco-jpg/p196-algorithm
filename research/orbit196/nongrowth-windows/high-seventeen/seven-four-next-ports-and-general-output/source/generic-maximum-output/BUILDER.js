
const {H,U,bareDecl}=new Function(input.utilities+"return{H,U,bareDecl};")();
if(H.textPin(input.original).git_blob!=="862c1afd36919ff90206ee891d097c1ffd8fae9d")throw Error("exact original raw module required");
const module="P196.Direct196Nongrowth.GrowingNineMaximumOutputObstruction",endpoint="nongrowing_maximum_one_back_nine_impossible";
const copied=["back_bit","nongrowing_balance"].map(n=>bareDecl(input.original,n));
const scalar=String.raw`private theorem maximum_output_ports_one
    (x y w a c : Nat) (ha : a≤1) (hc : c≤1)
    (hEdge : y+10*w=2*x+a+c) (hMaximum : y+18=2*x) :
    a=1 ∧ c=1 := by
  have hw : w=2 := by omega
  constructor <;> omega`;
const publicDecl=String.raw`theorem nongrowing_maximum_one_back_nine_impossible
    (q s v : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hs : Admissible (N+1) s)
    (hNext : i+1<N) (hQGrow : carry q N=1)
    (hQS : ∀ r, r<N → nextColumns q N r=s r)
    (hQNine : q i=9) (hQBack : backCarry q N i=1)
    (hQLowNext : carry q (i+1)=0)
    (hSNG : carry s (N+1)=0)
    (hSV : nextColumns s (N+1) i=v i)
    (hMaximum : v i+18=2*s i) :
    False := by
  have hiN : i<N := Nat.lt_trans (Nat.lt_succ_self i) hNext
  have hiS : i<N+1 := Nat.lt_trans hiN (Nat.lt_succ_self N)
  have hEquation := nongrowing_balance s (N+1) i hs hiS hSNG
  have hCurrentLow : carry s i≤1 :=
    carry_bounded s (N+1) hs.2.2.1 i (Nat.le_of_lt hiS)
  have hNextBack := back_bit s (N+1) (i+1) hs
  have hGeneralEquation :
      v i+10*(carry s (i+1)+backCarry s (N+1) i)=
        2*s i+carry s i+backCarry s (N+1) (i+1) := by
    simpa only [hSV] using hEquation
  have hPorts : carry s i=1 ∧ backCarry s (N+1) (i+1)=1 :=
    maximum_output_ports_one
      (s i) (v i) (carry s (i+1)+backCarry s (N+1) i)
      (carry s i) (backCarry s (N+1) (i+1))
      hCurrentLow hNextBack hGeneralEquation hMaximum
  have hPrevious : q ((i+1)-1)=9 := by
    simpa only [Nat.add_sub_cancel] using hQNine
  have hBackPrevious : backCarry q N ((i+1)-1)=1 := by
    simpa only [Nat.add_sub_cancel] using hQBack
  exact P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet.previous_nine_zero_low_one_back_impossible
    q s N (i+1) hq hs (Nat.zero_lt_succ i) hNext hQGrow hQS
    hPrevious hBackPrevious hQLowNext hPorts.2`;
const source="import P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet\n\n/-! SOURCE_ONLY_UNCOMPILED. General SAME nongrowing output obstruction after a growing coefficient nine. Original whole map and room are retained; no new ray induction or future guard. -/\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nnamespace "+module+"\n\n"+copied.join("\n\n")+"\n\n"+scalar+"\n\n"+publicDecl+"\n\n#print axioms "+module+"."+endpoint+"\nend "+module+"\n";
const sig=U.signature(source,endpoint);
if(sig.names.length!==16)throw Error("full16 expected");
const audit="import "+module+"\nset_option autoImplicit false\nset_option Elab.async false\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n"+sig.header.replace("theorem "+endpoint,"theorem audit_"+endpoint)+" := by\n  exact "+module+"."+endpoint+" "+sig.names.join(" ")+"\n\n#print axioms "+module+"."+endpoint+"\n";
return{source,audit,metadata:{schema:"p196-growing-nine-maximum-output-source-v1",status:"SOURCE_ONLY_UNCOMPILED",module,endpoint,full_arity:16,arguments:sig.names,complete_type:sig.source_type,source:H.textPin(source),audit:H.textPin(audit),copied_helpers:copied.map((s,i)=>({name:["back_bit","nongrowing_balance"][i],pin:H.textPin(s),parent:"862c1afd36919ff90206ee891d097c1ffd8fae9d"})),stronger14_source:"a75a1351381186626dc2e147648edfba9d6a1e42",dependency_status:"Stronger14 source-reviewed258/16; native50 queue pending; Foundation accepted.",generalization:"v_i+18=2*s_i replaces fixed s_i16/v_i14. Same whole q->s mapr<N, exact room, carries and other hypotheses.",new_scalar:"10*w=18+a+c with a,c bits forces w2,a1,c1 for unbounded Nat variables.",no_future_guard:true,native:0,old_proof_replays:0}};

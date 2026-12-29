import OneEightLow111SmallSurvivorSuccessor

namespace P196.Research.OneEightLow111MatchedEightSecondSuccessor
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111SmallSurvivorSuccessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED. Follow the actual matched8/U9/T9/R0 low011
   state reached by Q8. No new room premise or canonical boundary reset. -/

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem head_ten_next_low_zero
    (P U : Nat → Nat) (W : Nat) (hP : Admissible W P)
    (hGrowP : carry P W=1)
    (hPU : ∀ s, s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10) :
    carry U 1=0 := by
  have pOne : carry P 1=1 := by
    change (P 0+0)/10=1
    simp only [hP0,Nat.reduceAdd,Nat.reduceDiv]
  have emitted := next_column_overflow_outer P W hP.1 hGrowP
  have actual := hPU 0 (by omega)
  rw [actual,pOne,hP0] at emitted
  have uOne : U 0=1 := by omega
  change (U 0+0)/10=0
  simp only [uOne,Nat.reduceAdd,Nat.reduceDiv]

private theorem reflected_eleven_low01_range
    (u t r q a b c oldC : Nat)
    (uBound : u≤18) (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (uh : (u+a)/10=1) (th : (t+b)/10=1)
    (rh : (r+c)/10=oldC) (qEq : q=1+oldC)
    (et : t=u%10+(u+a)%10)
    (er : r=(t+1)%10+(t+b)%10) :
    ((u=9 ∧ t=9 ∧ r=0) ∨ (14≤u ∧ u≤18)) ∧
      (q=2 → 17≤u) := by
  have uLower : 9≤u := by omega
  by_cases nine : u=9
  · have aOne : a=1 := by omega
    have tNine : t=9 := by
      simpa only [nine,aOne,Nat.reduceAdd,Nat.reduceMod] using et
    have bOne : b=1 := by omega
    have rZero : r=0 := by
      simpa only [tNine,bOne,Nat.reduceAdd,Nat.reduceMod] using er
    refine ⟨Or.inl ⟨nine,tNine,rZero⟩,?_⟩
    intro qTwo
    omega
  · have uDiv : u/10=1 := by omega
    have ul := Nat.mod_add_div u 10
    have ur := Nat.mod_add_div (u+a) 10
    rw [uDiv] at ul
    rw [uh] at ur
    have tBalance : t+20=2*u+a := by omega
    have tRange : 9≤t ∧ t≤17 := by omega
    have tlDiv : (t+1)/10=1 := by omega
    have tl := Nat.mod_add_div (t+1) 10
    have tr := Nat.mod_add_div (t+b) 10
    rw [tlDiv] at tl
    rw [th] at tr
    have rBalance : r+20=2*t+b+1 := by omega
    refine ⟨Or.inr ⟨by omega,uBound⟩,?_⟩
    intro qTwo
    omega

def MatchedEightNineLow011Entry
    (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  i<W ∧ Matched P W i 8 ∧ U i=9 ∧ T i=9 ∧ R i=0 ∧
    carry U i=0 ∧ carry T i=1 ∧ carry R i=1

def MatchedEightNextRows (U : Nat → Nat) (L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  carry U j=0 ∧ carry T j=1 ∧ carry R j=0 ∧
    a≤1 ∧ b≤1 ∧ c≤1 ∧
    T j=U j%10+(U j+a)%10 ∧
    R j=(T j+1)%10+(T j+b)%10 ∧
    Q j=R j%10+(R j+c)%10 ∧
    (U j+a)/10=1 ∧ (T j+b)/10=1 ∧
    Q i=1+(R j+c)/10

def MatchedEightSecondSupport
    (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  MatchedEightNineLow011Entry P U W L i ∧ j<W ∧
    (Q i=1 ∨ Q i=2) ∧ MatchedEightNextRows U L i ∧
    ((Matched P W j 1 ∧ U j=9 ∧ T j=9 ∧ R j=0) ∨
     (∃ base,6≤base ∧ base≤9 ∧ Matched P W j base ∧ U j=8+base) ∨
     (UpperMismatch P W j ∧ U j=18)) ∧
    (Q i=2 →
      ((Matched P W j 9 ∧ U j=17) ∨
       (UpperMismatch P W j ∧ U j=18)))

theorem same_matched_eight_nine_low011_second_support
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : MatchedEightNineLow011Entry P U W L i) :
    MatchedEightSecondSupport P U W L i := by
  have originalState := state
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  let oldA := carry U (L-(i+1))
  let oldB := carry T (L-(i+1))
  let oldC := carry R (L-(i+1))
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  obtain ⟨inside,matched,uNine,tNine,rZero,lowU,lowT,lowR⟩ := state
  change T i=9 at tNine
  change R i=0 at rZero
  change carry T i=1 at lowT
  change carry R i=1 at lowR
  have iL : i<L := by omega
  have oldABit : oldA≤1 := row_bit U L (L-(i+1)) hU (Nat.sub_le _ _)
  have oldBBit : oldB≤1 := row_bit T L (L-(i+1)) hT (Nat.sub_le _ _)
  have oldCBit : oldC≤1 := row_bit R L (L-(i+1)) hR (Nat.sub_le _ _)
  have currentT : T i=U i%10+(U i+oldA)%10 := by
    have step := row_ng U L i hU iL hcU
    simpa only [lowU,Nat.add_zero] using step
  have oldAOne : oldA=1 := by omega
  have currentR : R i=(T i+1)%10+(T i+oldB)%10 := by
    have step := row_ng T L i hT iL hcT
    simpa only [lowT] using step
  have oldBOne : oldB=1 := by omega
  have currentQ : Q i=1+oldC := by
    have step := row_ng R L i hR iL hcR
    change Q i=(R i+carry R i)%10+(R i+oldC)%10 at step
    have small : oldC<10 := by omega
    simpa only [rZero,lowR,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add,
      Nat.mod_eq_of_lt small] using step
  have choices : Q i=1 ∨ Q i=2 := by omega
  have room : j<W := by
    by_cases more : j<W
    · exact more
    · have terminal : W=i+1 := by dsimp [j] at more; omega
      have index : L-(i+1)=1 := by omega
      have first := head_ten_next_low_zero P U W hP hGrowP hPU hP0
      have oldAZero : oldA=0 := by
        change carry U (L-(i+1))=0
        rw [index]
        exact first
      omega
  have jL : j<L := by omega
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  have aBit : a≤1 := row_bit U L (L-(j+1)) hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L (L-(j+1)) hT (Nat.sub_le _ _)
  have cBit : c≤1 := row_bit R L (L-(j+1)) hR (Nat.sub_le _ _)
  have nextLowU : carry U j=0 := by
    have step := row_low U i
    simpa only [uNine,lowU,Nat.add_zero,Nat.reduceDiv] using step
  have nextLowT : carry T j=1 := by
    have step := row_low T i
    simpa only [tNine,lowT,Nat.reduceAdd,Nat.reduceDiv] using step
  have nextLowR : carry R j=0 := by
    have step := row_low R i
    simpa only [rZero,lowR,Nat.reduceAdd,Nat.reduceDiv] using step
  have nextT : T j=U j%10+(U j+a)%10 := by
    have step := row_ng U L j hU jL hcU
    simpa only [nextLowU,Nat.add_zero] using step
  have nextR : R j=(T j+1)%10+(T j+b)%10 := by
    have step := row_ng T L j hT jL hcT
    simpa only [nextLowT] using step
  have nextQ : Q j=R j%10+(R j+c)%10 := by
    have step := row_ng R L j hR jL hcR
    simpa only [nextLowR,Nat.add_zero] using step
  have highU : (U j+a)/10=1 := by
    have step := row_high U L j hU jL
    change oldA=(U j+a)/10 at step
    rw [oldAOne] at step
    exact step.symm
  have highT : (T j+b)/10=1 := by
    have step := row_high T L j hT jL
    change oldB=(T j+b)/10 at step
    rw [oldBOne] at step
    exact step.symm
  have highR : (R j+c)/10=oldC := by
    have step := row_high R L j hR jL
    change oldC=(R j+c)/10 at step
    exact step.symm
  have phase := (same_matched_ancestor_phase_step P U W i 8
    hP room hGrowP hPU (by omega) matched).2
  change ((∃ base,base≤9 ∧ Matched P W j base ∧ U j=8+base) ∨
    (LowerMismatch P W j ∧ U j+1=8) ∨
    (UpperMismatch P W j ∧ U j=18)) at phase
  have upper : U j≤18 := by
    rcases phase with ⟨base,bound,_matched,emission⟩ |
      ⟨_lower,emission⟩ | ⟨_upper,emission⟩ <;> omega
  have ranges := reflected_eleven_low01_range
    (U j) (T j) (R j) (Q i) a b c oldC upper aBit bBit cBit
    highU highT highR currentQ nextT nextR
  change MatchedEightNineLow011Entry P U W L i ∧ j<W ∧
    (Q i=1 ∨ Q i=2) ∧ MatchedEightNextRows U L i ∧
    ((Matched P W j 1 ∧ U j=9 ∧ T j=9 ∧ R j=0) ∨
     (∃ base,6≤base ∧ base≤9 ∧ Matched P W j base ∧ U j=8+base) ∨
     (UpperMismatch P W j ∧ U j=18)) ∧
    (Q i=2 → ((Matched P W j 9 ∧ U j=17) ∨
      (UpperMismatch P W j ∧ U j=18)))
  refine ⟨originalState,room,choices,?_,?_,?_⟩
  · exact ⟨nextLowU,nextLowT,nextLowR,aBit,bBit,cBit,nextT,nextR,nextQ,
      highU,highT,by
        change Q i=1+(R j+c)/10
        rw [highR]
        exact currentQ⟩
  · rcases phase with ⟨base,bound,nextMatched,emission⟩ |
      ⟨_lower,emission⟩ | upperCase
    · rcases ranges.1 with ⟨uN,tN,rZ⟩ | ⟨lo,_hi⟩
      · have baseOne : base=1 := by omega
        refine Or.inl ⟨?_,uN,tN,rZ⟩
        simpa only [baseOne] using nextMatched
      · exact Or.inr (Or.inl ⟨base,by omega,bound,nextMatched,emission⟩)
    · rcases ranges.1 with h | h <;> omega
    · exact Or.inr (Or.inr upperCase)
  · intro qTwo
    have large := ranges.2 qTwo
    rcases phase with ⟨base,bound,nextMatched,emission⟩ |
      ⟨_lower,emission⟩ | upperCase
    · have baseNine : base=9 := by omega
      refine Or.inl ⟨?_,by omega⟩
      simpa only [baseNine] using nextMatched
    · omega
    · exact Or.inr upperCase

theorem same_small_low110_q8_two_successor_support
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : SmallLow110SurvivingEntry P U W L i)
    (qEight : nextColumns (nextColumns (nextColumns U L) L) L i=8) :
    SmallLow110NextSupport P U W L i ∧
      MatchedEightSecondSupport P U W L (i+1) := by
  have previous := same_small_low110_surviving_next_support
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state
  have retained := previous
  obtain ⟨_base,_entry,room,rows,_q3,_q4,_q5,q8,_q12,_q13,_q14⟩ := retained
  obtain ⟨matched,uNine,tNine,rZero,_qChoices⟩ := q8 qEight
  obtain ⟨lowU,lowT,lowR,_remainingRows⟩ := rows
  have inlet : MatchedEightNineLow011Entry P U W L (i+1) :=
    ⟨room,matched,uNine,tNine,rZero,lowU,lowT,lowR⟩
  exact ⟨previous,same_matched_eight_nine_low011_second_support
    P U W L (i+1) hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR inlet⟩

#check same_matched_eight_nine_low011_second_support
#print axioms same_matched_eight_nine_low011_second_support
#check same_small_low110_q8_two_successor_support
#print axioms same_small_low110_q8_two_successor_support

end P196.Research.OneEightLow111MatchedEightSecondSuccessor

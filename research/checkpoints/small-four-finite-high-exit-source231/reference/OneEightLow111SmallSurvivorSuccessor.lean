import OneEightLow111FifteenSixReduction

namespace P196.Research.OneEightLow111SmallSurvivorSuccessor
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED.
   Same selected successor support for the seven surviving positive-base
   cases after current Q6. No canonical reset or global196 claim. -/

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

private theorem head_ten_next_three_low_zero
    (P U : Nat → Nat) (W L : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0) :
    carry U 1=0 ∧ carry (nextColumns U L) 1=0 ∧
      carry (nextColumns (nextColumns U L) L) 1=0 := by
  let T := nextColumns U L
  let R := nextColumns T L
  change Admissible L T at hT
  change carry T L=0 at hcT
  have pOne : carry P 1=1 := by
    change (P 0+0)/10=1
    simp only [hP0,Nat.reduceAdd,Nat.reduceDiv]
  have emitted := next_column_overflow_outer P W hP.1 hGrowP
  have actual := hPU 0 (by omega)
  rw [actual,pOne,hP0] at emitted
  have uOne : U 0=1 := by omega
  have tHead := row_ng U L 0 hU (by omega) hcU
  change T 0=(U 0+0)%10+(U 0+carry U (L-1))%10 at tHead
  have aBit := row_bit U L (L-1) hU (Nat.sub_le _ _)
  have tSmall : T 0≤3 := by omega
  have rHead := row_ng T L 0 hT (by omega) hcT
  change R 0=(T 0+0)%10+(T 0+carry T (L-1))%10 at rHead
  have bBit := row_bit T L (L-1) hT (Nat.sub_le _ _)
  have rSmall : R 0≤7 := by omega
  change (U 0+0)/10=0 ∧ (T 0+0)/10=0 ∧ (R 0+0)/10=0
  omega

private theorem current_small_low110_scalar
    (u t r q a b c : Nat)
    (uChoices : u=7 ∨ u=8) (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (et : t=(u+1)%10+(u+a)%10)
    (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) :
    15≤t ∧ t≤18 ∧ 11≤r ∧ r≤18 ∧
    (u+1)/10=0 ∧ (t+1)/10=1 ∧ r/10=1 ∧
    q+54=8*u+4*a+2*b+c := by
  have aa : a=0 ∨ a=1 := by omega
  have bb : b=0 ∨ b=1 := by omega
  have cc : c=0 ∨ c=1 := by omega
  rcases uChoices with rfl | rfl <;>
    rcases aa with rfl | rfl <;> rcases bb with rfl | rfl <;>
    rcases cc with rfl | rfl <;> subst t r q <;> decide

private theorem next_low011_ranges
    (u t r a b c x y z : Nat)
    (uBound : u≤12) (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (uh : (u+a)/10=x) (th : (t+b)/10=y) (rh : (r+c)/10=z)
    (et : t=u%10+(u+a)%10)
    (er : r=(t+1)%10+(t+b)%10) :
    (x=0 ∧ y=0 ∧ z=1 → 2≤u ∧ u≤4) ∧
    (x=0 ∧ y=1 ∧ z=0 → 4≤u ∧ u≤7) ∧
    (x=0 ∧ y=1 ∧ z=1 → 7≤u ∧ u≤9) ∧
    (x=1 ∧ y=1 ∧ z=0 → u=9 ∧ t=9 ∧ r=0 ∧ a=1 ∧ b=1) ∧
    (x=1 ∧ y=0 ∧ z=0 → 9≤u ∧ u≤12) := by
  have uu : u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 ∨ u=7 ∨ u=8 ∨ u=9 ∨ u=10 ∨ u=11 ∨ u=12 := by omega
  have aa : a=0 ∨ a=1 := by omega
  have bb : b=0 ∨ b=1 := by omega
  have cc : c=0 ∨ c=1 := by omega
  rcases uu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases aa with rfl | rfl <;> rcases bb with rfl | rfl <;>
    rcases cc with rfl | rfl <;> subst t r x y z <;> decide

def SmallLow110Survivor (base q : Nat) : Prop :=
  (base=1 ∧ (q=3 ∨ q=4 ∨ q=5 ∨ q=8)) ∨
  (base=2 ∧ (q=12 ∨ q=13 ∨ q=14))

def SmallLow110SurvivingAt
    (P U : Nat → Nat) (W L i base : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  i<W ∧ (base=1 ∨ base=2) ∧ Matched P W i base ∧ U i=6+base ∧
    carry U i=1 ∧ carry T i=1 ∧ carry R i=0 ∧
    SmallLow110Survivor base (Q i)

def SmallLow110SurvivingEntry
    (P U : Nat → Nat) (W L i : Nat) : Prop :=
  ∃ base,SmallLow110SurvivingAt P U W L i base

def SmallMatchedNextRange
    (P U : Nat → Nat) (W j base lower upper : Nat) : Prop :=
  ∃ returnedBase,lower≤returnedBase ∧ returnedBase≤upper ∧
    Matched P W j returnedBase ∧ U j=base+returnedBase

def SmallLow011SelectedRows (U : Nat → Nat) (L j : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  carry U j=0 ∧ carry T j=1 ∧ carry R j=1 ∧
    a≤1 ∧ b≤1 ∧ c≤1 ∧
    T j=U j%10+(U j+a)%10 ∧
    R j=(T j+1)%10+(T j+b)%10 ∧
    Q j=(R j+1)%10+(R j+c)%10 ∧
    carry U (L-j)=(U j+a)/10 ∧
    carry T (L-j)=(T j+b)/10 ∧
    carry R (L-j)=(R j+c)/10

def SmallLow110NextSupport
    (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  ∃ base,SmallLow110SurvivingAt P U W L i base ∧ j<W ∧
    SmallLow011SelectedRows U L j ∧
    (Q i=3 → SmallMatchedNextRange P U W j base 1 3) ∧
    (Q i=4 → SmallMatchedNextRange P U W j base 3 6) ∧
    (Q i=5 → SmallMatchedNextRange P U W j base 6 8) ∧
    (Q i=8 → Matched P W j 8 ∧ U j=9 ∧ T j=9 ∧ R j=0 ∧
      (Q j=1 ∨ Q j=2)) ∧
    (Q i=12 → SmallMatchedNextRange P U W j base 2 5) ∧
    (Q i=13 → SmallMatchedNextRange P U W j base 5 7) ∧
    (Q i=14 →
      ((∃ returnedBase,7≤returnedBase ∧ returnedBase≤9 ∧
        Matched P W j returnedBase ∧ U j=2+returnedBase) ∨
       (UpperMismatch P W j ∧ U j=12)))

theorem same_small_low110_surviving_next_support
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : SmallLow110SurvivingEntry P U W L i) :
    SmallLow110NextSupport P U W L i := by
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  let ca := carry U (L-(i+1))
  let cb := carry T (L-(i+1))
  let cc := carry R (L-(i+1))
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  obtain ⟨base,data⟩ := state
  have originalData := data
  obtain ⟨inside,bases,matched,uCurrent,lowU,lowT,lowR,survivors⟩ := data
  change carry T i=1 at lowT
  change carry R i=0 at lowR
  change SmallLow110Survivor base (Q i) at survivors
  have uChoices : U i=7 ∨ U i=8 := by omega
  have iL : i<L := by omega
  have caBit : ca≤1 := row_bit U L (L-(i+1)) hU (Nat.sub_le _ _)
  have cbBit : cb≤1 := row_bit T L (L-(i+1)) hT (Nat.sub_le _ _)
  have ccBit : cc≤1 := row_bit R L (L-(i+1)) hR (Nat.sub_le _ _)
  have currentT : T i=(U i+1)%10+(U i+ca)%10 := by
    have step := row_ng U L i hU iL hcU
    simpa only [lowU] using step
  have currentR : R i=(T i+1)%10+(T i+cb)%10 := by
    have step := row_ng T L i hT iL hcT
    simpa only [lowT] using step
  have currentQ : Q i=R i%10+(R i+cc)%10 := by
    have step := row_ng R L i hR iL hcR
    simpa only [lowR,Nat.add_zero] using step
  obtain ⟨_tLower,_tUpper,_rLower,_rUpper,uDiv,tDiv,rDiv,balance⟩ :=
    current_small_low110_scalar (U i) (T i) (R i) (Q i) ca cb cc
      uChoices caBit cbBit ccBit currentT currentR currentQ
  have room : j<W := by
    by_cases room : j<W
    · exact room
    · have terminal : W=i+1 := by dsimp [j] at room; omega
      have index : L-(i+1)=1 := by omega
      have headLows := head_ten_next_three_low_zero
        P U W L hP hU hT hLW hGrowP hPU hP0 hcU hcT
      have aZero : ca=0 := by simpa only [ca,index] using headLows.1
      have bZero : cb=0 := by simpa only [cb,index] using headLows.2.1
      have cZero : cc=0 := by simpa only [cc,index] using headLows.2.2
      dsimp only [SmallLow110Survivor] at survivors
      omega
  have jL : j<L := by omega
  have nextLowU : carry U j=0 := by
    have step := row_low U i
    change carry U j=(U i+carry U i)/10 at step
    simpa only [lowU,uDiv] using step
  have nextLowT : carry T j=1 := by
    have step := row_low T i
    change carry T j=(T i+carry T i)/10 at step
    simpa only [lowT,tDiv] using step
  have nextLowR : carry R j=1 := by
    have step := row_low R i
    change carry R j=(R i+carry R i)/10 at step
    simpa only [lowR,Nat.add_zero,rDiv] using step
  have phase := (same_matched_ancestor_phase_step P U W i base
    hP room hGrowP hPU (by omega) matched).2
  change ((∃ returnedBase,returnedBase≤9 ∧ Matched P W j returnedBase ∧
    U j=base+returnedBase) ∨
    (LowerMismatch P W j ∧ U j+1=base) ∨
    (UpperMismatch P W j ∧ U j=base+10)) at phase
  have nextUBound : U j≤12 := by
    rcases phase with ⟨returnedBase,upper,_match,value⟩ |
      ⟨_lower,value⟩ | ⟨_upper,value⟩ <;> omega
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  have aBit : a≤1 := row_bit U L (L-(j+1)) hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L (L-(j+1)) hT (Nat.sub_le _ _)
  have cBit : c≤1 := row_bit R L (L-(j+1)) hR (Nat.sub_le _ _)
  have uh : (U j+a)/10=ca := (row_high U L j hU jL).symm
  have th : (T j+b)/10=cb := (row_high T L j hT jL).symm
  have rh : (R j+c)/10=cc := (row_high R L j hR jL).symm
  have et : T j=U j%10+(U j+a)%10 := by
    have step := row_ng U L j hU jL hcU
    simpa only [nextLowU,Nat.add_zero] using step
  have er : R j=(T j+1)%10+(T j+b)%10 := by
    have step := row_ng T L j hT jL hcT
    simpa only [nextLowT] using step
  have eq : Q j=(R j+1)%10+(R j+c)%10 := by
    have step := row_ng R L j hR jL hcR
    simpa only [nextLowR] using step
  have ranges := next_low011_ranges (U j) (T j) (R j) a b c ca cb cc
    nextUBound aBit bBit cBit uh th rh et er
  have physical : SmallLow011SelectedRows U L j :=
    ⟨nextLowU,nextLowT,nextLowR,aBit,bBit,cBit,et,er,eq,uh.symm,th.symm,rh.symm⟩
  have q3 : Q i=3 → SmallMatchedNextRange P U W j base 1 3 := by
    intro valueQ
    have pattern : ca=0 ∧ cb=0 ∧ cc=1 := by omega
    have bounds := ranges.1 pattern
    have selectedBase : base=1 := by omega
    rcases phase with ⟨returnedBase,_upper,nextMatched,value⟩ |
      ⟨_lower,value⟩ | ⟨_upper,value⟩
    · exact ⟨returnedBase,by omega,by omega,nextMatched,value⟩
    · omega
    · omega
  have q4 : Q i=4 → SmallMatchedNextRange P U W j base 3 6 := by
    intro valueQ
    have pattern : ca=0 ∧ cb=1 ∧ cc=0 := by omega
    have bounds := ranges.2.1 pattern
    have selectedBase : base=1 := by omega
    rcases phase with ⟨returnedBase,_upper,nextMatched,value⟩ |
      ⟨_lower,value⟩ | ⟨_upper,value⟩
    · exact ⟨returnedBase,by omega,by omega,nextMatched,value⟩
    · omega
    · omega
  have q5 : Q i=5 → SmallMatchedNextRange P U W j base 6 8 := by
    intro valueQ
    have pattern : ca=0 ∧ cb=1 ∧ cc=1 := by omega
    have bounds := ranges.2.2.1 pattern
    have selectedBase : base=1 := by omega
    rcases phase with ⟨returnedBase,_upper,nextMatched,value⟩ |
      ⟨_lower,value⟩ | ⟨_upper,value⟩
    · exact ⟨returnedBase,by omega,by omega,nextMatched,value⟩
    · omega
    · omega
  have q12 : Q i=12 → SmallMatchedNextRange P U W j base 2 5 := by
    intro valueQ
    have pattern : ca=0 ∧ cb=1 ∧ cc=0 := by omega
    have bounds := ranges.2.1 pattern
    have selectedBase : base=2 := by omega
    rcases phase with ⟨returnedBase,_upper,nextMatched,value⟩ |
      ⟨_lower,value⟩ | ⟨_upper,value⟩
    · exact ⟨returnedBase,by omega,by omega,nextMatched,value⟩
    · omega
    · omega
  have q13 : Q i=13 → SmallMatchedNextRange P U W j base 5 7 := by
    intro valueQ
    have pattern : ca=0 ∧ cb=1 ∧ cc=1 := by omega
    have bounds := ranges.2.2.1 pattern
    have selectedBase : base=2 := by omega
    rcases phase with ⟨returnedBase,_upper,nextMatched,value⟩ |
      ⟨_lower,value⟩ | ⟨_upper,value⟩
    · exact ⟨returnedBase,by omega,by omega,nextMatched,value⟩
    · omega
    · omega
  have q8 : Q i=8 → Matched P W j 8 ∧ U j=9 ∧ T j=9 ∧ R j=0 ∧
      (Q j=1 ∨ Q j=2) := by
    intro valueQ
    have pattern : ca=1 ∧ cb=1 ∧ cc=0 := by omega
    obtain ⟨uNine,tNine,rZero,_aOne,_bOne⟩ := ranges.2.2.2.1 pattern
    have selectedBase : base=1 := by omega
    have nextQ : Q j=1 ∨ Q j=2 := by omega
    have nextMatched : Matched P W j 8 := by
      rcases phase with ⟨returnedBase,_upper,matchedNext,value⟩ |
        ⟨_lower,value⟩ | ⟨_upper,value⟩
      · have eight : returnedBase=8 := by omega
        simpa only [eight] using matchedNext
      · omega
      · omega
    exact ⟨nextMatched,uNine,tNine,rZero,nextQ⟩
  have q14 : Q i=14 →
      ((∃ returnedBase,7≤returnedBase ∧ returnedBase≤9 ∧
        Matched P W j returnedBase ∧ U j=2+returnedBase) ∨
       (UpperMismatch P W j ∧ U j=12)) := by
    intro valueQ
    have pattern : ca=1 ∧ cb=0 ∧ cc=0 := by omega
    have bounds := ranges.2.2.2.2 pattern
    have selectedBase : base=2 := by omega
    rcases phase with ⟨returnedBase,upper,nextMatched,value⟩ |
      ⟨_lower,value⟩ | ⟨upper,value⟩
    · exact Or.inl ⟨returnedBase,by omega,upper,nextMatched,by omega⟩
    · omega
    · exact Or.inr ⟨upper,by omega⟩
  exact ⟨base,originalData,room,physical,q3,q4,q5,q8,q12,q13,q14⟩

#check same_small_low110_surviving_next_support
#print axioms same_small_low110_surviving_next_support

end P196.Research.OneEightLow111SmallSurvivorSuccessor

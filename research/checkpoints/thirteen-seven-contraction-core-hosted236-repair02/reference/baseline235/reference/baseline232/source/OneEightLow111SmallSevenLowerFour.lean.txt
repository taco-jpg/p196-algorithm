import OneEightLow111SmallSurvivorSuccessor

namespace P196.Research.OneEightLow111SmallSevenLowerFour
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111SmallSurvivorSuccessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED.
   The SAME Q4/Q12 following-U7 route: matched6 is excluded, while
   matched5 gives an exact Lower/U4 row. No future or width premise,
   canonical reset, or independently selected finite-return witness. -/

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

private theorem room_after_nonhead (P : Nat → Nat) (W j : Nat)
    (hP : Admissible W P) (hj : j<W) (hhead : P 0=10) (hne : P j≠10) :
    j+1<W := by
  by_cases room : j+1<W
  · exact room
  · have terminal : W=j+1 := by omega
    have reflection := hP.2.2.2.1 j hj
    have index : W-1-j=0 := by omega
    rw [index,hhead] at reflection
    exact False.elim (hne reflection)

private theorem seven_low011_high_r_zero
    (t r q a b c : Nat) (aBit : a≤1) (bBit : b≤1)
    (et : t=7%10+(7+a)%10)
    (er : r=(t+1)%10+(t+b)%10)
    (eq : q=(r+1)%10+(r+c)%10)
    (rh : (r+c)/10=0) :
    t=14 ∧ r=9 ∧ q=9 ∧ a=0 ∧ b=0 ∧ c=0 := by
  have aSmall : 7+a<10 := by omega
  have tBalance : t=14+a := by
    rw [Nat.mod_eq_of_lt aSmall] at et
    simp only [Nat.reduceMod] at et
    omega
  have firstDiv : (t+1)/10=1 := by omega
  have secondDiv : (t+b)/10=1 := by omega
  have firstBalance := Nat.mod_add_div (t+1) 10
  have secondBalance := Nat.mod_add_div (t+b) 10
  rw [firstDiv] at firstBalance
  rw [secondDiv] at secondBalance
  have rBalance : r+20=2*t+1+b := by omega
  have aZero : a=0 := by omega
  have bZero : b=0 := by omega
  have cZero : c=0 := by omega
  have tFourteen : t=14 := by omega
  have rNine : r=9 := by omega
  have qNine : q=9 := by
    simpa only [rNine,cZero,Nat.reduceAdd,Nat.reduceMod] using eq
  exact ⟨tFourteen,rNine,qNine,aZero,bZero,cZero⟩

private theorem low011_high_zero_small
    (u t r q a b c : Nat)
    (uh : (u+a)/10=0) (th : (t+b)/10=0) (rh : (r+c)/10=0)
    (et : t=u%10+(u+a)%10)
    (er : r=(t+1)%10+(t+b)%10)
    (eq : q=(r+1)%10+(r+c)%10) :
    u≤4 ∧ (u=4 → t=9 ∧ r=9 ∧ q=9 ∧ a=1 ∧ b=0 ∧ c=0) := by
  have uSmall : u<10 := by omega
  have uaSmall : u+a<10 := by omega
  have tBalance : t=2*u+a := by
    rw [Nat.mod_eq_of_lt uSmall,Nat.mod_eq_of_lt uaSmall] at et
    omega
  have tSmall : t<10 := by omega
  have upper : u≤4 := by omega
  refine ⟨upper,?_⟩
  intro uFour
  have alternatives : t=8 ∨ t=9 := by omega
  have tNine : t=9 := by
    rcases alternatives with tEight | tNine
    · have smallB : 8+b<10 := by omega
      have rLarge : r=17+b := by
        have row := er
        rw [tEight] at row
        simp only [Nat.reduceAdd,Nat.reduceMod,
          Nat.mod_eq_of_lt smallB] at row
        omega
      omega
    · exact tNine
  have aOne : a=1 := by omega
  have bZero : b=0 := by omega
  have rNine : r=9 := by
    simpa only [tNine,bZero,Nat.reduceAdd,Nat.reduceMod] using er
  have cZero : c=0 := by omega
  have qNine : q=9 := by
    simpa only [rNine,cZero,Nat.reduceAdd,Nat.reduceMod] using eq
  exact ⟨tNine,rNine,qNine,aOne,bZero,cZero⟩

def SevenLow011Entry
    (P U : Nat → Nat) (W L i base : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  i<W ∧ (base=5 ∨ base=6) ∧ Matched P W i base ∧ U i=7 ∧
    carry U i=0 ∧ carry T i=1 ∧ carry R i=1 ∧ carry R (L-i)=0

def SevenLowerFourSupport
    (P U : Nat → Nat) (W L i base : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  SevenLow011Entry P U W L i base ∧ base=5 ∧ j+1<W ∧
    T i=14 ∧ R i=9 ∧ Q i=9 ∧
    carry U (L-j)=0 ∧ carry T (L-j)=0 ∧ carry R (L-j)=0 ∧
    LowerMismatch P W j ∧ U j=4 ∧ T j=9 ∧ R j=9 ∧ Q j=9 ∧
    carry U j=0 ∧ carry T j=1 ∧ carry R j=1 ∧
    carry U (L-(j+1))=1 ∧ carry T (L-(j+1))=0 ∧
    carry R (L-(j+1))=0 ∧
    carry U (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=1

theorem same_small_seven_low011_lower_four
    (P U : Nat → Nat) (W L i base : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : SevenLow011Entry P U W L i base) :
    SevenLowerFourSupport P U W L i base := by
  have originalState := state
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  let a := carry U (L-j)
  let b := carry T (L-j)
  let c := carry R (L-j)
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  obtain ⟨inside,baseChoices,matched,uSeven,ul,tl,rl,rIncoming⟩ := state
  change carry T i=1 at tl
  change carry R i=1 at rl
  change carry R (L-i)=0 at rIncoming
  have iL : i<L := by omega
  have aBit : a≤1 := row_bit U L (L-j) hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L (L-j) hT (Nat.sub_le _ _)
  have currentT : T i=7%10+(7+a)%10 := by
    have step := row_ng U L i hU iL hcU
    change T i=(U i+carry U i)%10+(U i+a)%10 at step
    simpa only [uSeven,ul,Nat.add_zero] using step
  have currentR : R i=(T i+1)%10+(T i+b)%10 := by
    have step := row_ng T L i hT iL hcT
    change R i=(T i+carry T i)%10+(T i+b)%10 at step
    simpa only [tl] using step
  have currentQ : Q i=(R i+1)%10+(R i+c)%10 := by
    have step := row_ng R L i hR iL hcR
    change Q i=(R i+carry R i)%10+(R i+c)%10 at step
    simpa only [rl] using step
  have currentHighR : (R i+c)/10=0 := by
    have step := row_high R L i hR iL
    change carry R (L-i)=(R i+c)/10 at step
    rw [rIncoming] at step
    exact step.symm
  obtain ⟨tFourteen,rNine,qNine,aZero,bZero,cZero⟩ :=
    seven_low011_high_r_zero (T i) (R i) (Q i) a b c aBit bBit
      currentT currentR currentQ currentHighR
  have pBit := row_bit P W (W-i) hP (Nat.sub_le _ _)
  have pValue := matched.1
  have notHead : P i≠10 := by omega
  have room : j<W := room_after_nonhead P W i hP inside hP0 notHead
  have jL : j<L := by omega
  have nextULow : carry U j=0 := by
    simpa only [uSeven,ul,Nat.reduceAdd,Nat.reduceDiv] using row_low U i
  have nextTLow : carry T j=1 := by
    simpa only [tFourteen,tl,Nat.reduceAdd,Nat.reduceDiv] using row_low T i
  have nextRLow : carry R j=1 := by
    simpa only [rNine,rl,Nat.reduceAdd,Nat.reduceDiv] using row_low R i
  let na := carry U (L-(j+1))
  let nb := carry T (L-(j+1))
  let nc := carry R (L-(j+1))
  have highU : (U j+na)/10=0 := by
    have step := row_high U L j hU jL
    change a=(U j+na)/10 at step
    rw [aZero] at step
    exact step.symm
  have highT : (T j+nb)/10=0 := by
    have step := row_high T L j hT jL
    change b=(T j+nb)/10 at step
    rw [bZero] at step
    exact step.symm
  have highR : (R j+nc)/10=0 := by
    have step := row_high R L j hR jL
    change c=(R j+nc)/10 at step
    rw [cZero] at step
    exact step.symm
  have nextT : T j=U j%10+(U j+na)%10 := by
    have step := row_ng U L j hU jL hcU
    change T j=(U j+carry U j)%10+(U j+na)%10 at step
    simpa only [nextULow,Nat.add_zero] using step
  have nextR : R j=(T j+1)%10+(T j+nb)%10 := by
    have step := row_ng T L j hT jL hcT
    change R j=(T j+carry T j)%10+(T j+nb)%10 at step
    simpa only [nextTLow] using step
  have nextQ : Q j=(R j+1)%10+(R j+nc)%10 := by
    have step := row_ng R L j hR jL hcR
    change Q j=(R j+carry R j)%10+(R j+nc)%10 at step
    simpa only [nextRLow] using step
  have smallRows := low011_high_zero_small
    (U j) (T j) (R j) (Q j) na nb nc highU highT highR nextT nextR nextQ
  have uUpper : U j≤4 := smallRows.1
  have phase := (same_matched_ancestor_phase_step P U W i base
    hP room hGrowP hPU (by omega) matched).2
  change ((∃ nextBase,nextBase≤9 ∧ Matched P W j nextBase ∧ U j=base+nextBase) ∨
    (LowerMismatch P W j ∧ U j+1=base) ∨
    (UpperMismatch P W j ∧ U j=base+10)) at phase
  have lowerRow : LowerMismatch P W j ∧ U j+1=base := by
    rcases phase with ⟨_nextBase,_bound,_matched,emission⟩ | lower |
      ⟨_upper,emission⟩
    · omega
    · exact lower
    · omega
  have lowerEmission : U j+1=base := lowerRow.2
  have baseFive : base=5 := by omega
  have uFour : U j=4 := by omega
  obtain ⟨nextTNine,nextRNine,nextQNine,naOne,nbZero,ncZero⟩ := smallRows.2 uFour
  have nextPValue := lowerRow.1.1
  have nextNotHead : P j≠10 := by omega
  have nextRoom : j+1<W := room_after_nonhead P W j hP room hP0 nextNotHead
  have followingULow : carry U (j+1)=0 := by
    simpa only [uFour,nextULow,Nat.reduceAdd,Nat.reduceDiv] using row_low U j
  have followingTLow : carry T (j+1)=1 := by
    simpa only [nextTNine,nextTLow,Nat.reduceAdd,Nat.reduceDiv] using row_low T j
  have followingRLow : carry R (j+1)=1 := by
    simpa only [nextRNine,nextRLow,Nat.reduceAdd,Nat.reduceDiv] using row_low R j
  exact ⟨originalState,baseFive,nextRoom,tFourteen,rNine,qNine,
    aZero,bZero,cZero,lowerRow.1,uFour,nextTNine,nextRNine,nextQNine,
    nextULow,nextTLow,nextRLow,naOne,nbZero,ncZero,
    followingULow,followingTLow,followingRLow⟩

theorem same_small_low110_seven_reduction
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : SmallLow110SurvivingEntry P U W L i) :
    SmallLow110NextSupport P U W L i ∧
      (nextColumns (nextColumns (nextColumns U L) L) L i=4 →
        SmallMatchedNextRange P U W (i+1) 1 3 5) ∧
      (nextColumns (nextColumns (nextColumns U L) L) L i=12 →
        U (i+1)=7 → SevenLowerFourSupport P U W L (i+1) 5) := by
  have previous := same_small_low110_surviving_next_support
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  let a := carry U (L-j)
  let b := carry T (L-j)
  let c := carry R (L-j)
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  have retained := previous
  obtain ⟨base,data,room,rows,_q3,q4,_q5,_q8,q12,_q13,_q14⟩ := retained
  obtain ⟨inside,bases,_matched,uEmission,ul,tl,rl,survivors⟩ := data
  change carry T i=1 at tl
  change carry R i=0 at rl
  change SmallLow110Survivor base (Q i) at survivors
  have uChoices : U i=7 ∨ U i=8 := by omega
  have iL : i<L := by omega
  have aBit : a≤1 := row_bit U L (L-j) hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L (L-j) hT (Nat.sub_le _ _)
  have cBit : c≤1 := row_bit R L (L-j) hR (Nat.sub_le _ _)
  have currentT : T i=(U i+1)%10+(U i+a)%10 := by
    have step := row_ng U L i hU iL hcU
    change T i=(U i+carry U i)%10+(U i+a)%10 at step
    simpa only [ul] using step
  have currentR : R i=(T i+1)%10+(T i+b)%10 := by
    have step := row_ng T L i hT iL hcT
    change R i=(T i+carry T i)%10+(T i+b)%10 at step
    simpa only [tl] using step
  have currentQ : Q i=R i%10+(R i+c)%10 := by
    have step := row_ng R L i hR iL hcR
    change Q i=(R i+carry R i)%10+(R i+c)%10 at step
    simpa only [rl,Nat.add_zero] using step
  obtain ⟨_tLower,_tUpper,_rLower,_rUpper,_uDiv,_tDiv,_rDiv,balance⟩ :=
    current_small_low110_scalar (U i) (T i) (R i) (Q i) a b c
      uChoices aBit bBit cBit currentT currentR currentQ
  have rZeroForRoutes : Q i=4 ∨ Q i=12 → c=0 := by
    intro selected
    omega
  obtain ⟨nextLowU,nextLowT,nextLowR,_otherRows⟩ := rows
  refine ⟨previous,?_,?_⟩
  · intro qFour
    change Q i=4 at qFour
    have baseOne : base=1 := by
      dsimp only [SmallLow110Survivor] at survivors
      omega
    have cZero := rZeroForRoutes (Or.inl qFour)
    obtain ⟨nextBase,lower,upper,nextMatched,emission⟩ := q4 qFour
    change U j=base+nextBase at emission
    have narrowed : nextBase≤5 := by
      by_cases six : nextBase=6
      · have uSeven : U j=7 := by omega
        have matchedSix : Matched P W j 6 := by
          simpa only [six] using nextMatched
        have inlet : SevenLow011Entry P U W L j 6 :=
          ⟨room,Or.inr rfl,matchedSix,uSeven,
            nextLowU,nextLowT,nextLowR,cZero⟩
        have impossible := same_small_seven_low011_lower_four P U W L j 6
          hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR inlet
        have contradiction : (6:Nat)=5 := impossible.2.1
        omega
      · omega
    refine ⟨nextBase,lower,narrowed,nextMatched,?_⟩
    simpa only [baseOne] using emission
  · intro qTwelve seven
    change Q i=12 at qTwelve
    change U j=7 at seven
    have baseTwo : base=2 := by
      dsimp only [SmallLow110Survivor] at survivors
      omega
    have cZero := rZeroForRoutes (Or.inr qTwelve)
    obtain ⟨nextBase,_lower,_upper,nextMatched,emission⟩ := q12 qTwelve
    change U j=base+nextBase at emission
    have five : nextBase=5 := by omega
    have matchedFive : Matched P W j 5 := by
      simpa only [five] using nextMatched
    have inlet : SevenLow011Entry P U W L j 5 :=
      ⟨room,Or.inl rfl,matchedFive,seven,
        nextLowU,nextLowT,nextLowR,cZero⟩
    exact same_small_seven_low011_lower_four P U W L j 5
      hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR inlet

#check same_small_seven_low011_lower_four
#print axioms same_small_seven_low011_lower_four
#check same_small_low110_seven_reduction
#print axioms same_small_low110_seven_reduction

end P196.Research.OneEightLow111SmallSevenLowerFour

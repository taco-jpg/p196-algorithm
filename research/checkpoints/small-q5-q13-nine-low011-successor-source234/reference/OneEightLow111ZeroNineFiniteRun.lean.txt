import ActualAncestorPhaseClosure

namespace P196.Research.OneEightLow111ZeroNineFiniteRun
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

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

def MatchedZeroNineEntry (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  i<W ∧ Matched P W i 0 ∧ U i=9 ∧ T i=9 ∧ R i=0 ∧
  carry U i=0 ∧ carry T i=1 ∧ carry R i=1 ∧
  carry U (L-(i+1))=1 ∧ carry T (L-(i+1))=1

def ZeroNineAlternatingFrame (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  i<W ∧ (Matched P W i 0 ∨ Matched P W i 9) ∧
  U i=9 ∧ T i=9 ∧ R i=0 ∧
  carry U i=0 ∧ carry T i=1 ∧ carry R i=0 ∧
  carry U (L-(i+1))=1 ∧ carry T (L-(i+1))=1 ∧
  Q i=carry R (L-(i+1)) ∧ carry R (L-(i+1))≤1

def ZeroNineAlternatingEdge (P : Nat → Nat) (W i : Nat) : Prop :=
  (Matched P W i 0 ∧ Matched P W (i+1) 9) ∨
  (Matched P W i 9 ∧ Matched P W (i+1) 0)

def ZeroNineHighExit (P U : Nat → Nat) (W L j : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  j+1<W ∧
  ∃ exitBase, 5≤exitBase ∧ exitBase≤9 ∧ Matched P W j exitBase ∧
    U j=9+exitBase ∧
    carry U j=0 ∧ carry T j=1 ∧ carry R j=0 ∧
    carry U (L-j)=1 ∧ carry T (L-j)=1 ∧
    a≤1 ∧ b≤1 ∧ c≤1 ∧
    T j+20=2*U j+a ∧
    R j=(T j+1)%10+(T j+b)%10 ∧
    Q j=R j%10+(R j+c)%10 ∧
    (U j+a)/10=1 ∧ (T j+b)/10=1

def ZeroNineFirstExit (P U : Nat → Nat) (W L start : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  ∃ finish, start≤finish ∧ finish+2<W ∧
    (∀ s, start≤s → s≤finish → ZeroNineAlternatingFrame P U W L s) ∧
    (∀ s, start≤s → s<finish → ZeroNineAlternatingEdge P W s ∧ Q s=0) ∧
    Matched P W finish 9 ∧ ZeroNineHighExit P U W L (finish+1) ∧
    Q finish=(R (finish+1)+carry R (L-((finish+1)+1)))/10


private theorem zero_nine_raw_step
    (P U : Nat → Nat) (W L i base low : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hi : i<W) (bases : base=0 ∨ base=9) (lowBit : low≤1)
    (matched : Matched P W i base)
    (uNine : U i=9) (tNine : nextColumns U L i=9)
    (rZero : nextColumns (nextColumns U L) L i=0)
    (uLow : carry U i=0) (tLow : carry (nextColumns U L) i=1)
    (rLow : carry (nextColumns (nextColumns U L) L) i=low)
    (uHigh : carry U (L-(i+1))=1)
    (tHigh : carry (nextColumns U L) (L-(i+1))=1) :
    (nextColumns (nextColumns (nextColumns U L) L) L i=low ∧
      ZeroNineAlternatingFrame P U W L (i+1) ∧
      ZeroNineAlternatingEdge P W i) ∨
    (Matched P W i 9 ∧ ZeroNineHighExit P U W L (i+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L i=
        low+(nextColumns (nextColumns U L) L (i+1)+
          carry (nextColumns (nextColumns U L) L) (L-((i+1)+1)))/10) := by
  let j := i+1
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  change T i=9 at tNine
  change R i=0 at rZero
  change carry T i=1 at tLow
  change carry R i=low at rLow
  change carry T (L-j)=1 at tHigh
  have pBit := row_bit P W (W-i) hP (Nat.sub_le _ _)
  have pValue := matched.1
  have notHead : P i≠10 := by omega
  have nextInside : j<W := room_after_nonhead P W i hP hi hP0 notHead
  have jL : j<L := by omega
  have aBit : a≤1 := row_bit U L (L-(j+1)) hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L (L-(j+1)) hT (Nat.sub_le _ _)
  have cBit : c≤1 := row_bit R L (L-(j+1)) hR (Nat.sub_le _ _)
  have nextULow : carry U j=0 := by
    simpa only [uNine,uLow,Nat.add_zero,Nat.reduceDiv] using row_low U i
  have nextTLow : carry T j=1 := by
    simpa only [tNine,tLow,Nat.reduceAdd,Nat.reduceDiv] using row_low T i
  have nextRLow : carry R j=0 := by
    have step := row_low R i
    rw [rZero,rLow,Nat.zero_add] at step
    change carry R j = low / 10 at step
    omega
  have uIncoming : carry U (L-j)=1 := uHigh
  have tIncoming : carry T (L-j)=1 := tHigh
  have uEquation : (U j+a)/10=1 := by
    have step := row_high U L j hU jL
    rw [uIncoming] at step
    exact step.symm
  have tEquation : (T j+b)/10=1 := by
    have step := row_high T L j hT jL
    rw [tIncoming] at step
    exact step.symm
  have uLower : 9≤U j := by omega
  have uUpper := hU.2.2.1 j jL
  have tEmission : T j=U j%10+(U j+a)%10 := by
    have step := row_ng U L j hU jL hcU
    simpa only [nextULow,Nat.add_zero] using step
  have rEmission : R j=(T j+1)%10+(T j+b)%10 := by
    have step := row_ng T L j hT jL hcT
    simpa only [nextTLow] using step
  have qEmission : Q j=R j%10+(R j+c)%10 := by
    have step := row_ng R L j hR jL hcR
    simpa only [nextRLow,Nat.add_zero] using step
  have notTen : U j≠10 := by
    intro ten
    have emitted := tEmission
    simp only [ten,Nat.reduceMod,Nat.zero_add] at emitted
    have div : (10+a)/10=1 := by simpa only [ten] using uEquation
    have balance := Nat.mod_add_div (10+a) 10
    rw [div] at balance
    omega
  have phase := (same_matched_ancestor_phase_step P U W i base hP nextInside
    hGrowP hPU (by omega) matched).2
  have normal : ∃ nextBase, nextBase≤9 ∧ Matched P W j nextBase ∧
      U j=base+nextBase := by
    rcases phase with normal | ⟨_lower,emitted⟩ | ⟨_upper,emitted⟩
    · exact normal
    · change U j + 1 = base at emitted
      omega
    · change U j = base + 10 at emitted
      rcases bases with zero | nine
      · have ten : U j=10 := by omega
        exact False.elim (notTen ten)
      · omega
  obtain ⟨nextBase,nextBound,nextMatch,nextEmit⟩ := normal
  have rIncomingBit := row_bit R L (L-j) hR (Nat.sub_le _ _)
  have rIncomingEquation : carry R (L-j)=(R j+c)/10 :=
    row_high R L j hR jL
  have qCurrent : Q i=low+carry R (L-j) := by
    have emitted := row_ng R L i hR (by omega) hcR
    change Q i = (R i + carry R i) % 10 +
      (R i + carry R (L-j)) % 10 at emitted
    have lowSmall : low<10 := by omega
    have incomingSmall : carry R (L-j)<10 := by omega
    simpa only [rZero,rLow,Nat.zero_add,Nat.mod_eq_of_lt lowSmall,
      Nat.mod_eq_of_lt incomingSmall] using emitted
  by_cases nine : U j=9
  · have aOne : a=1 := by omega
    have nextTNine : T j=9 := by
      simpa only [nine,aOne,Nat.reduceAdd,Nat.reduceMod] using tEmission
    have bOne : b=1 := by omega
    have nextRZero : R j=0 := by
      simpa only [nextTNine,bOne,Nat.reduceAdd,Nat.reduceMod] using rEmission
    have incomingZero : carry R (L-j)=0 := by omega
    have qCurrentLow : Q i=low := by omega
    have qNext : Q j=c := by
      have small : c<10 := by omega
      simpa only [nextRZero,Nat.zero_add,Nat.reduceMod,Nat.mod_eq_of_lt small]
        using qEmission
    have alternating : ZeroNineAlternatingEdge P W i := by
      rcases bases with zero | nineBase
      · have nextNine : nextBase=9 := by omega
        exact Or.inl ⟨by simpa only [zero] using matched,
          by simpa only [nextNine] using nextMatch⟩
      · have nextZero : nextBase=0 := by omega
        exact Or.inr ⟨by simpa only [nineBase] using matched,
          by simpa only [nextZero] using nextMatch⟩
    have nextAlternatives : Matched P W j 0 ∨ Matched P W j 9 := by
      rcases alternating with ⟨_here,next⟩ | ⟨_here,next⟩
      · exact Or.inr next
      · exact Or.inl next
    exact Or.inl ⟨qCurrentLow,
      ⟨nextInside,nextAlternatives,nine,nextTNine,nextRZero,nextULow,nextTLow,
        nextRLow,aOne,bOne,qNext,cBit⟩,alternating⟩
  · have baseNine : base=9 := by
      rcases bases with zero | nineBase
      · have forced : U j=9 := by omega
        exact False.elim (nine forced)
      · exact nineBase
    have currentNine : Matched P W i 9 := by simpa only [baseNine] using matched
    have uDiv : U j/10=1 := by omega
    have firstBalance := Nat.mod_add_div (U j) 10
    rw [uDiv] at firstBalance
    have secondBalance := Nat.mod_add_div (U j+a) 10
    rw [uEquation] at secondBalance
    have tBalance : T j+20=2*U j+a := by omega
    have tLower : 9≤T j := by omega
    have uFourteen : 14≤U j := by omega
    have nextFive : 5≤nextBase := by omega
    have nextPBit := row_bit P W (W-j) hP (Nat.sub_le _ _)
    have nextPValue := nextMatch.1
    have nextNotHead : P j≠10 := by omega
    have nextRoom : j+1<W := room_after_nonhead P W j hP nextInside hP0 nextNotHead
    have emitted : U j=9+nextBase := by simpa only [baseNine] using nextEmit
    have qFormula : Q i=low+(R j+c)/10 := by
      rw [rIncomingEquation] at qCurrent
      exact qCurrent
    exact Or.inr ⟨currentNine,
      ⟨nextRoom,nextBase,nextFive,nextBound,nextMatch,emitted,nextULow,nextTLow,
        nextRLow,uIncoming,tIncoming,aBit,bBit,cBit,tBalance,rEmission,qEmission,
        uEquation,tEquation⟩,qFormula⟩


theorem same_zero_nine_low011_enters_alternating_run
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : MatchedZeroNineEntry P U W L i) :
    nextColumns (nextColumns (nextColumns U L) L) L i=1 ∧
    ZeroNineAlternatingFrame P U W L (i+1) ∧ Matched P W (i+1) 9 := by
  obtain ⟨inside,matched,uNine,tNine,rZero,ul,tl,rl,uh,th⟩ := state
  have step := zero_nine_raw_step P U W L i 0 1 hP hU hT hR hLW hGrowP hPU hP0
    hcU hcT hcR inside (Or.inl rfl) (by decide) matched uNine tNine rZero ul tl rl uh th
  rcases step with ⟨qOne,next,alternating⟩ | ⟨wrong,_exit,_q⟩
  · have nextNine : Matched P W (i+1) 9 := by
      rcases alternating with ⟨_here,result⟩ | ⟨wrong,_result⟩
      · exact result
      · have zeroValue := matched.1
        have nineValue := wrong.1
        omega
    exact ⟨qOne,next,nextNine⟩
  · have zeroValue := matched.1
    have nineValue := wrong.1
    omega

theorem same_zero_nine_low010_has_finite_first_exit
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : ZeroNineAlternatingFrame P U W L i) :
    ZeroNineFirstExit P U W L i := by
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  have descend : ∀ fuel k, W-k=fuel →
      ZeroNineAlternatingFrame P U W L k → ZeroNineFirstExit P U W L k := by
    intro fuel
    induction fuel using Nat.strongRecOn with
    | ind fuel ih =>
      intro k measured current
      have retainedCurrent := current
      obtain ⟨inside,alternatives,uNine,tNine,rZero,ul,tl,rl,uh,th,_q,_bit⟩ := current
      have selected : ∃ base, (base=0 ∨ base=9) ∧ Matched P W k base := by
        rcases alternatives with zero | nine
        · exact ⟨0,Or.inl rfl,zero⟩
        · exact ⟨9,Or.inr rfl,nine⟩
      obtain ⟨base,bases,matched⟩ := selected
      have step := zero_nine_raw_step P U W L k base 0 hP hU hT hR hLW hGrowP hPU hP0
        hcU hcT hcR inside bases (by decide) matched uNine tNine rZero ul tl rl uh th
      rcases step with ⟨qZero,next,edge⟩ | ⟨currentNine,exit,qExit⟩
      · have nextInside : k+1<W := next.1
        have smaller : W-(k+1)<fuel := by omega
        obtain ⟨finish,after,room,states,edges,atNine,finalPorts,finalQ⟩ :=
          ih (W-(k+1)) smaller (k+1) rfl next
        refine ⟨finish,by omega,room,?_,?_,atNine,finalPorts,finalQ⟩
        · intro s startBound endBound
          by_cases first : s=k
          · simpa only [first] using retainedCurrent
          · exact states s (by omega) endBound
        · intro s startBound endBound
          by_cases first : s=k
          · simpa only [first] using And.intro edge qZero
          · exact edges s (by omega) endBound
      · have room : k+2<W := by
          have saved := exit.1
          omega
        have finalQ : Q k=(R (k+1)+carry R (L-((k+1)+1)))/10 := by
          simpa only [Nat.zero_add] using qExit
        refine ⟨k,Nat.le_refl k,room,?_,?_,currentNine,exit,finalQ⟩
        · intro s lower upper
          have equal : s=k := by omega
          simpa only [equal] using retainedCurrent
        · intro s lower upper
          omega
  exact descend (W-i) i rfl state

#check same_zero_nine_low011_enters_alternating_run
#print axioms same_zero_nine_low011_enters_alternating_run
#check same_zero_nine_low010_has_finite_first_exit
#print axioms same_zero_nine_low010_has_finite_first_exit

end P196.Research.OneEightLow111ZeroNineFiniteRun

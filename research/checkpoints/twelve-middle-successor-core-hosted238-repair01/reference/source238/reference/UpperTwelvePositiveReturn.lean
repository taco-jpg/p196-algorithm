import OneEightLow111SmallSurvivorSuccessor

namespace P196.Research.OneEightLow111UpperTwelvePositiveReturn
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111SmallSurvivorSuccessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED. The actual Q14 Upper/U12 branch returns in one
   further column to matched1 or2. No future boundary is reidentified. -/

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

private theorem twelve_low011_reflected_r_zero
    (t r a b c : Nat) (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (et : t=12%10+(12+a)%10)
    (er : r=(t+1)%10+(t+b)%10)
    (rh : (r+c)/10=0) :
    t=4 ∧ r=9 ∧ a=0 ∧ b=0 ∧ c=0 := by
  omega

private theorem low101_high000_small
    (u t r a b c : Nat) (bound : u≤9)
    (uh : (u+a)/10=0) (th : (t+b)/10=0) (rh : (r+c)/10=0)
    (et : t=(u+1)%10+(u+a)%10)
    (er : r=t%10+(t+b)%10) : u≤1 := by
  by_cases nine : u=9
  · have aZero : a=0 := by omega
    have tNine : t=9 := by
      simpa only [nine,aZero,Nat.reduceAdd,Nat.reduceMod] using et
    have bZero : b=0 := by omega
    have rEighteen : r=18 := by
      simpa only [tNine,bZero,Nat.reduceAdd,Nat.reduceMod] using er
    omega
  · have lowSmall : u+1<10 := by omega
    have highSmall : u+a<10 := by omega
    have tBalance : t=2*u+1+a := by
      rw [Nat.mod_eq_of_lt lowSmall,Nat.mod_eq_of_lt highSmall] at et
      omega
    have tSmall : t<10 := by omega
    have tbSmall : t+b<10 := by omega
    have rBalance : r=2*t+b := by
      rw [Nat.mod_eq_of_lt tSmall,Nat.mod_eq_of_lt tbSmall] at er
      omega
    omega

private theorem eight_fourteen_reflected_r_zero
    (t r a b c : Nat) (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (et : t=(8+1)%10+(8+a)%10)
    (er : r=(t+1)%10+(t+b)%10)
    (eq : 14=r%10+(r+c)%10) : c=0 := by
  have aa : a=0 ∨ a=1 := by omega
  have bb : b=0 ∨ b=1 := by omega
  have cc : c=0 ∨ c=1 := by omega
  rcases aa with rfl | rfl <;> rcases bb with rfl | rfl <;>
    rcases cc with rfl | rfl <;> subst t r <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at eq <;> omega

def UpperTwelveLow011Entry
    (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  i<W ∧ UpperMismatch P W i ∧ U i=12 ∧
    carry U i=0 ∧ carry T i=1 ∧ carry R i=1 ∧ carry R (L-i)=0

def UpperTwelveReturnedRows (U : Nat → Nat) (L j : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  carry U j=1 ∧ carry T j=0 ∧ carry R j=1 ∧
    a≤1 ∧ b≤1 ∧ c≤1 ∧
    T j=(U j+1)%10+(U j+a)%10 ∧
    R j=T j%10+(T j+b)%10 ∧
    Q j=(R j+1)%10+(R j+c)%10 ∧
    (U j+a)/10=0 ∧ (T j+b)/10=0 ∧ (R j+c)/10=0

def UpperTwelvePositiveReturn
    (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  UpperTwelveLow011Entry P U W L i ∧ T i=4 ∧ R i=9 ∧ Q i=9 ∧
    carry U (L-j)=0 ∧ carry T (L-j)=0 ∧ carry R (L-j)=0 ∧
    j<W ∧ ∃ base,(base=1 ∨ base=2) ∧ Matched P W j base ∧ U j+1=base ∧
      UpperTwelveReturnedRows U L j

theorem same_upper_twelve_low011_positive_return
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : UpperTwelveLow011Entry P U W L i) :
    UpperTwelvePositiveReturn P U W L i := by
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
  obtain ⟨inside,upper,uTwelve,lowU,lowT,lowR,rHighZero⟩ := state
  change carry T i=1 at lowT
  change carry R i=1 at lowR
  change carry R (L-i)=0 at rHighZero
  have iL : i<L := by omega
  have aBit : a≤1 := row_bit U L (L-j) hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L (L-j) hT (Nat.sub_le _ _)
  have cBit : c≤1 := row_bit R L (L-j) hR (Nat.sub_le _ _)
  have currentT : T i=12%10+(12+a)%10 := by
    have step := row_ng U L i hU iL hcU
    simpa only [uTwelve,lowU,Nat.add_zero] using step
  have currentR : R i=(T i+1)%10+(T i+b)%10 := by
    have step := row_ng T L i hT iL hcT
    simpa only [lowT] using step
  have highR : (R i+c)/10=0 := by
    have step := row_high R L i hR iL
    rw [rHighZero] at step
    exact step.symm
  obtain ⟨tFour,rNine,aZero,bZero,cZero⟩ :=
    twelve_low011_reflected_r_zero (T i) (R i) a b c
      aBit bBit cBit currentT currentR highR
  have qNine : Q i=9 := by
    have step := row_ng R L i hR iL hcR
    change Q i=(R i+carry R i)%10+(R i+c)%10 at step
    simpa only [rNine,lowR,cZero,Nat.reduceAdd,Nat.reduceMod] using step
  have room : j<W := by
    by_cases more : j<W
    · exact more
    · have last : i+1=W := by dsimp [j] at more; omega
      have lowP : carry P (i+1)=0 := upper.2.1
      rw [last,hGrowP] at lowP
      omega
  have jL : j<L := by omega
  let na := carry U (L-(j+1))
  let nb := carry T (L-(j+1))
  let nc := carry R (L-(j+1))
  have naBit : na≤1 := row_bit U L (L-(j+1)) hU (Nat.sub_le _ _)
  have nbBit : nb≤1 := row_bit T L (L-(j+1)) hT (Nat.sub_le _ _)
  have ncBit : nc≤1 := row_bit R L (L-(j+1)) hR (Nat.sub_le _ _)
  have nextLowU : carry U j=1 := by
    have step := row_low U i
    simpa only [uTwelve,lowU,Nat.reduceAdd,Nat.reduceDiv] using step
  have nextLowT : carry T j=0 := by
    have step := row_low T i
    simpa only [tFour,lowT,Nat.reduceAdd,Nat.reduceDiv] using step
  have nextLowR : carry R j=1 := by
    have step := row_low R i
    simpa only [rNine,lowR,Nat.reduceAdd,Nat.reduceDiv] using step
  have nextT : T j=(U j+1)%10+(U j+na)%10 := by
    have step := row_ng U L j hU jL hcU
    simpa only [nextLowU] using step
  have nextR : R j=T j%10+(T j+nb)%10 := by
    have step := row_ng T L j hT jL hcT
    simpa only [nextLowT,Nat.add_zero] using step
  have nextQ : Q j=(R j+1)%10+(R j+nc)%10 := by
    have step := row_ng R L j hR jL hcR
    simpa only [nextLowR] using step
  have nextUHigh : (U j+na)/10=0 := by
    have step := row_high U L j hU jL
    change a=(U j+na)/10 at step
    rw [aZero] at step
    exact step.symm
  have nextTHigh : (T j+nb)/10=0 := by
    have step := row_high T L j hT jL
    change b=(T j+nb)/10 at step
    rw [bZero] at step
    exact step.symm
  have nextRHigh : (R j+nc)/10=0 := by
    have step := row_high R L j hR jL
    change c=(R j+nc)/10 at step
    rw [cZero] at step
    exact step.symm
  have phase := (same_upper_ancestor_phase_step P U W i
    hP room hGrowP hPU upper).2
  change ((∃ base,1≤base ∧ base≤9 ∧ Matched P W j base ∧ U j+1=base) ∨
    (UpperMismatch P W j ∧ U j=9 ∧ carry P (W-(i+2))=1)) at phase
  have bound : U j≤9 := by
    rcases phase with ⟨base,_pos,hi,_matched,emission⟩ | ⟨_upper,nine,_back⟩ <;> omega
  have small := low101_high000_small (U j) (T j) (R j) na nb nc
    bound nextUHigh nextTHigh nextRHigh nextT nextR
  have nextRows : UpperTwelveReturnedRows U L j :=
    ⟨nextLowU,nextLowT,nextLowR,naBit,nbBit,ncBit,
      nextT,nextR,nextQ,nextUHigh,nextTHigh,nextRHigh⟩
  change UpperTwelveLow011Entry P U W L i ∧ T i=4 ∧ R i=9 ∧ Q i=9 ∧
    a=0 ∧ b=0 ∧ c=0 ∧ j<W ∧
    ∃ base,(base=1 ∨ base=2) ∧ Matched P W j base ∧ U j+1=base ∧
      UpperTwelveReturnedRows U L j
  refine ⟨originalState,tFour,rNine,qNine,aZero,bZero,cZero,room,?_⟩
  rcases phase with ⟨base,pos,_hi,matched,emission⟩ | ⟨_upper,nine,_back⟩
  · exact ⟨base,by omega,matched,emission,nextRows⟩
  · omega

theorem same_small_low110_q14_upper_positive_return
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : SmallLow110SurvivingEntry P U W L i)
    (qFourteen : nextColumns (nextColumns (nextColumns U L) L) L i=14) :
    SmallLow110NextSupport P U W L i ∧
      (UpperMismatch P W (i+1) →
        UpperTwelvePositiveReturn P U W L (i+1)) := by
  have previous := same_small_low110_surviving_next_support
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state
  refine ⟨previous,?_⟩
  intro actualUpper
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
  change Q i=14 at qFourteen
  change UpperMismatch P W j at actualUpper
  have retained := previous
  obtain ⟨base,data,room,rows,_q3,_q4,_q5,_q8,_q12,_q13,q14⟩ := retained
  have nextUpper := q14 qFourteen
  have uTwelve : U j=12 := by
    rcases nextUpper with ⟨returned,_lo,_hi,matched,_emission⟩ | ⟨_upper,twelve⟩
    · have same : carry P (j+1)=carry P (W-j) := matched.2
      have lowP : carry P (j+1)=0 := actualUpper.2.1
      have highP : carry P (W-j)=1 := actualUpper.2.2
      omega
    · exact twelve
  obtain ⟨inside,_bases,_matched,uEmission,lowU,lowT,lowR,survivors⟩ := data
  change carry T i=1 at lowT
  change carry R i=0 at lowR
  change SmallLow110Survivor base (Q i) at survivors
  have baseTwo : base=2 := by
    dsimp only [SmallLow110Survivor] at survivors
    omega
  have uEight : U i=8 := by omega
  have iL : i<L := by omega
  have aBit : a≤1 := row_bit U L (L-j) hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L (L-j) hT (Nat.sub_le _ _)
  have cBit : c≤1 := row_bit R L (L-j) hR (Nat.sub_le _ _)
  have currentT : T i=(8+1)%10+(8+a)%10 := by
    have step := row_ng U L i hU iL hcU
    simpa only [uEight,lowU] using step
  have currentR : R i=(T i+1)%10+(T i+b)%10 := by
    have step := row_ng T L i hT iL hcT
    simpa only [lowT] using step
  have currentQ : 14=R i%10+(R i+c)%10 := by
    have step := row_ng R L i hR iL hcR
    change Q i=(R i+carry R i)%10+(R i+c)%10 at step
    simpa only [qFourteen,lowR,Nat.add_zero] using step
  have reflectedRZero : c=0 :=
    eight_fourteen_reflected_r_zero (T i) (R i) a b c
      aBit bBit cBit currentT currentR currentQ
  obtain ⟨nextLowU,nextLowT,nextLowR,_otherRows⟩ := rows
  have inlet : UpperTwelveLow011Entry P U W L j :=
    ⟨room,actualUpper,uTwelve,nextLowU,nextLowT,nextLowR,reflectedRZero⟩
  exact same_upper_twelve_low011_positive_return P U W L j
    hP hU hT hR hLW hGrowP hPU hcU hcT hcR inlet

#check same_upper_twelve_low011_positive_return
#print axioms same_upper_twelve_low011_positive_return
#check same_small_low110_q14_upper_positive_return
#print axioms same_small_low110_q14_upper_positive_return

end P196.Research.OneEightLow111UpperTwelvePositiveReturn

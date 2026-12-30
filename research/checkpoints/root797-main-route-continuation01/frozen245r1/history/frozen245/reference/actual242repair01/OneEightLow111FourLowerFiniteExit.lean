import OneEightLow111FourMiddleSuccessor

namespace P196.Research.OneEightLow111FourLowerFiniteExit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111SmallSurvivorSuccessor
open P196.Research.OneEightLow111FourMiddleSuccessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED.
   SAME-parent finite exit from the Q4/base5 minimum Lower-U4 branch.
   The repeating rows are Lower-U9/T9/R9/Q18, low010/reflected100.
   The exact matched exits have bases0/1/2/4 and U10/11/12/14.
   No global exclusion, canonical reset, or accepted source240 is assumed. -/

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N-i) = (X i+carry X (N-(i+1)))/10 := by
  have index : N-1-i=N-(i+1) := by omega
  simpa only [index] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i+1)=(X i+carry X i)/10 := rfl

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i<N) (hc : carry X N=0) :
    nextColumns X N i=(X i+carry X i)%10+
      (X i+carry X (N-(i+1)))%10 := by
  have index : N-1-i=N-(i+1) := by omega
  simpa only [index] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem room_after_nonhead (P : Nat → Nat) (W i : Nat)
    (hP : Admissible W P) (inside : i<W) (head : P 0=10) (other : P i≠10) :
    i+1<W := by
  by_cases room : i+1<W
  · exact room
  · have terminal : W=i+1 := by omega
    have reflection := hP.2.2.2.1 i inside
    have index : W-1-i=0 := by omega
    rw [index,head] at reflection
    exact False.elim (other reflection)

private theorem low010_high100_cases
    (u t r q a b c : Nat)
    (_uBound : u≤18) (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (uh : (u+a)/10=1) (th : (t+b)/10=0) (rh : (r+c)/10=0)
    (et : t=u%10+(u+a)%10)
    (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) :
    (u=9 ∧ t=9 ∧ r=9 ∧ q=18 ∧ a=1 ∧ b=0 ∧ c=0) ∨
    ((u=10 ∨ u=11) ∧ t+20=2*u+a ∧ r=2*t+1+b ∧
      q+78=8*u+4*a+2*b+c) ∨
    (u=12 ∧ t=4 ∧ r=9 ∧ q=18 ∧ a=0 ∧ b=0 ∧ c=0) ∨
    (u=14 ∧ t=9 ∧ r=9 ∧ q=18 ∧ a=1 ∧ b=0 ∧ c=0) := by
  have lower : 9≤u := by omega
  have upper : u≤14 := by
    by_cases nine : u=9
    · omega
    · have div : u/10=1 := by omega
      have left := Nat.mod_add_div u 10
      have right := Nat.mod_add_div (u+a) 10
      rw [div] at left
      rw [uh] at right
      have balance : t+20=2*u+a := by omega
      omega
  have choices : u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 ∨ u=14 := by omega
  have aa : a=0 ∨ a=1 := by omega
  have bb : b=0 ∨ b=1 := by omega
  have cc : c=0 ∨ c=1 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases aa with rfl | rfl <;> rcases bb with rfl | rfl <;>
    rcases cc with rfl | rfl <;> subst t r q <;> first | omega | decide

private theorem lower_base_choices (u base : Nat)
    (emission : u=base+10)
    (values : u=10 ∨ u=11 ∨ u=12 ∨ u=14) :
    base=0 ∨ base=1 ∨ base=2 ∨ base=4 := by omega

private theorem lower_small_base (u base : Nat)
    (emission : u=base+10) (values : u=10 ∨ u=11) :
    base=0 ∨ base=1 := by omega

private theorem lower_base_eq (u base expected : Nat)
    (emission : u=base+10) (value : u=expected+10) : base=expected :=
  Nat.add_right_cancel (emission.symm.trans value)

private theorem lower_not_nine (u base : Nat) (emission : u=base+10) :
    u≠9 := by omega

private theorem lower_small_not_head (p base : Nat)
    (value : p=base) (bound : base≤8) : p≠10 := by omega

private theorem lower_small_row_bounds (u t r a b : Nat)
    (choices : u=10 ∨ u=11) (aBit : a≤1) (bBit : b≤1)
    (tBalance : t+20=2*u+a) (rBalance : r=2*t+1+b) :
    (t+1)/10=0 ∧ r/10=0 := by omega

private theorem lower_exit_u_div (u : Nat)
    (values : u=10 ∨ u=11 ∨ u=12 ∨ u=14) : u/10=1 := by omega

private theorem inside_of_room (i W : Nat) (room : i+1<W) : i<W := by omega

private theorem empty_strict_interval (start s : Nat)
    (afterStart : start<s) (beforeStart : s≤start) : False := by omega

private theorem fuel_decrease (W start fuel : Nat)
    (inside : start<W) (bound : W-start≤fuel+1) : W-(start+1)≤fuel := by omega

private theorem next_le_of_ne (start s : Nat)
    (afterStart : start≤s) (different : s≠start) : start+1≤s := by omega

private theorem next_lt_of_ne (start s : Nat)
    (afterStart : start<s) (different : s≠start+1) : start+1<s := by omega

private theorem six_selects_five (u base : Nat)
    (six : u=6) (emission : u=base+1) : base=5 := by omega

private theorem eleven_is_minimum (q base : Nat)
    (eleven : q=11) (five : base=5) : q+29=8*base := by omega

def LowerFourRunState (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  i<W ∧ LowerMismatch P W i ∧ (U i=4 ∨ U i=9) ∧ T i=9 ∧ R i=9 ∧
    carry U i=0 ∧ carry T i=1 ∧ carry R i=0 ∧
    carry U (L-(i+1))=1 ∧ carry T (L-(i+1))=0 ∧
    carry R (L-(i+1))=0 ∧ Q i=18

def LowerFourMatchedExit (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  j+1<W ∧
    ∃ base,(base=0 ∨ base=1 ∨ base=2 ∨ base=4) ∧ Matched P W j base ∧
      P j=base ∧ carry P (j+1)=0 ∧ carry P (W-j)=0 ∧ U j=base+10 ∧
      carry U j=0 ∧ carry T j=1 ∧ carry R j=0 ∧
      carry U (L-j)=1 ∧ carry T (L-j)=0 ∧ carry R (L-j)=0 ∧
      a≤1 ∧ b≤1 ∧ c≤1 ∧
      T j=U j%10+(U j+a)%10 ∧
      R j=(T j+1)%10+(T j+b)%10 ∧ Q j=R j%10+(R j+c)%10 ∧
      (U j+a)/10=1 ∧ (T j+b)/10=0 ∧ (R j+c)/10=0 ∧
      carry U (j+1)=1 ∧ carry R (j+1)=0 ∧
      (((base=0 ∨ base=1) ∧ T j+20=2*U j+a ∧ R j=2*T j+1+b ∧
          Q j+78=8*U j+4*a+2*b+c ∧ carry T (j+1)=0) ∨
        (base=2 ∧ U j=12 ∧ T j=4 ∧ R j=9 ∧ Q j=18 ∧
          a=0 ∧ b=0 ∧ c=0 ∧ carry T (j+1)=0) ∨
        (base=4 ∧ U j=14 ∧ T j=9 ∧ R j=9 ∧ Q j=18 ∧
          a=1 ∧ b=0 ∧ c=0 ∧ carry T (j+1)=1))

def LowerFourFirstMatchedExit
    (P U : Nat → Nat) (W L start : Nat) : Prop :=
  ∃ finish,start≤finish ∧ finish+2<W ∧
    (∀ s,start≤s → s≤finish → LowerFourRunState P U W L s) ∧
    (∀ s,start<s → s≤finish → U s=9) ∧
    LowerFourMatchedExit P U W L finish

private theorem lower_four_raw_step
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : LowerFourRunState P U W L i) :
    (U (i+1)=9 ∧ LowerFourRunState P U W L (i+1)) ∨
      LowerFourMatchedExit P U W L i := by
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  obtain ⟨inside,lower,values,tNine,rNine,ul,tl,rl,uh,th,rh,_qHere⟩ := state
  change T i=9 at tNine
  change R i=9 at rNine
  change carry T i=1 at tl
  change carry R i=0 at rl
  change carry T (L-j)=0 at th
  change carry R (L-j)=0 at rh
  have pNotHead : P i≠10 := by
    rw [lower.1]
    decide
  have room : j<W := room_after_nonhead P W i hP inside hP0 pNotHead
  have jL : j<L := by omega
  have aBit : a≤1 := row_bit U L (L-(j+1)) hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L (L-(j+1)) hT (Nat.sub_le _ _)
  have cBit : c≤1 := row_bit R L (L-(j+1)) hR (Nat.sub_le _ _)
  have nextULow : carry U j=0 := by
    rcases values with four | nine
    · simpa only [four,ul,Nat.reduceAdd,Nat.reduceDiv] using row_low U i
    · simpa only [nine,ul,Nat.reduceAdd,Nat.reduceDiv] using row_low U i
  have nextTLow : carry T j=1 := by
    simpa only [tNine,tl,Nat.reduceAdd,Nat.reduceDiv] using row_low T i
  have nextRLow : carry R j=0 := by
    simpa only [rNine,rl,Nat.reduceAdd,Nat.reduceDiv] using row_low R i
  have highU : (U j+a)/10=1 := by
    have step := row_high U L j hU jL
    change carry U (L-j)=(U j+a)/10 at step
    rw [uh] at step
    exact step.symm
  have highT : (T j+b)/10=0 := by
    have step := row_high T L j hT jL
    change carry T (L-j)=(T j+b)/10 at step
    rw [th] at step
    exact step.symm
  have highR : (R j+c)/10=0 := by
    have step := row_high R L j hR jL
    change carry R (L-j)=(R j+c)/10 at step
    rw [rh] at step
    exact step.symm
  have nextT : T j=U j%10+(U j+a)%10 := by
    have step := row_ng U L j hU jL hcU
    simpa only [nextULow,Nat.add_zero] using step
  have nextR : R j=(T j+1)%10+(T j+b)%10 := by
    have step := row_ng T L j hT jL hcT
    simpa only [nextTLow] using step
  have nextQ : Q j=R j%10+(R j+c)%10 := by
    have step := row_ng R L j hR jL hcR
    simpa only [nextRLow,Nat.add_zero] using step
  have scalar := low010_high100_cases (U j) (T j) (R j) (Q j) a b c
    (hU.2.2.1 j jL) aBit bBit cBit highU highT highR nextT nextR nextQ
  have phase := same_lower_ancestor_phase_step P U W i hP room hGrowP hPU lower
  rcases phase.2 with ⟨base,baseBound,matched,emission⟩ | ⟨nextLower,uNine,_pInner⟩
  · have pValue : P j=base := by
      have value := matched.1
      rw [phase.1] at value
      simpa only [Nat.mul_zero,Nat.add_zero] using value
    have pLow : carry P (j+1)=0 := matched.2.trans phase.1
    have roomAfter : j+1<W :=
      room_after_nonhead P W j hP room hP0
        (lower_small_not_head (P j) base pValue baseBound)
    have notNine : U j≠9 := lower_not_nine (U j) base emission
    have exitValues : U j=10 ∨ U j=11 ∨ U j=12 ∨ U j=14 := by
      rcases scalar with nine | small | twelve | fourteen
      · exact False.elim (notNine nine.1)
      · rcases small.1 with ten | eleven
        · exact Or.inl ten
        · exact Or.inr (Or.inl eleven)
      · exact Or.inr (Or.inr (Or.inl twelve.1))
      · exact Or.inr (Or.inr (Or.inr fourteen.1))
    have baseChoices := lower_base_choices (U j) base emission exitValues
    have followingULow : carry U (j+1)=1 := by
      have div := lower_exit_u_div (U j) exitValues
      simpa only [nextULow,Nat.add_zero,div] using row_low U j
    have tail :
        carry R (j+1)=0 ∧
        (((base=0 ∨ base=1) ∧ T j+20=2*U j+a ∧ R j=2*T j+1+b ∧
            Q j+78=8*U j+4*a+2*b+c ∧ carry T (j+1)=0) ∨
          (base=2 ∧ U j=12 ∧ T j=4 ∧ R j=9 ∧ Q j=18 ∧
            a=0 ∧ b=0 ∧ c=0 ∧ carry T (j+1)=0) ∨
          (base=4 ∧ U j=14 ∧ T j=9 ∧ R j=9 ∧ Q j=18 ∧
            a=1 ∧ b=0 ∧ c=0 ∧ carry T (j+1)=1)) := by
      rcases scalar with nine | small | twelve | fourteen
      · exact False.elim (notNine nine.1)
      · obtain ⟨uSmall,tBalance,rBalance,qBalance⟩ := small
        have bounds := lower_small_row_bounds (U j) (T j) (R j) a b
          uSmall aBit bBit tBalance rBalance
        have tOut : carry T (j+1)=0 := by
          simpa only [nextTLow,bounds.1] using row_low T j
        have rOut : carry R (j+1)=0 := by
          simpa only [nextRLow,Nat.add_zero,bounds.2] using row_low R j
        exact ⟨rOut,Or.inl ⟨lower_small_base (U j) base emission uSmall,
          tBalance,rBalance,qBalance,tOut⟩⟩
      · obtain ⟨uTwelve,tFour,rNineNext,qEighteen,aZero,bZero,cZero⟩ := twelve
        have baseTwo : base=2 := lower_base_eq (U j) base 2 emission uTwelve
        have tOut : carry T (j+1)=0 := by
          simpa only [tFour,nextTLow,Nat.reduceAdd,Nat.reduceDiv] using row_low T j
        have rOut : carry R (j+1)=0 := by
          simpa only [rNineNext,nextRLow,Nat.reduceAdd,Nat.reduceDiv] using row_low R j
        exact ⟨rOut,Or.inr (Or.inl
          ⟨baseTwo,uTwelve,tFour,rNineNext,qEighteen,aZero,bZero,cZero,tOut⟩)⟩
      · obtain ⟨uFourteen,tNineNext,rNineNext,qEighteen,aOne,bZero,cZero⟩ := fourteen
        have baseFour : base=4 := lower_base_eq (U j) base 4 emission uFourteen
        have tOut : carry T (j+1)=1 := by
          simpa only [tNineNext,nextTLow,Nat.reduceAdd,Nat.reduceDiv] using row_low T j
        have rOut : carry R (j+1)=0 := by
          simpa only [rNineNext,nextRLow,Nat.reduceAdd,Nat.reduceDiv] using row_low R j
        exact ⟨rOut,Or.inr (Or.inr
          ⟨baseFour,uFourteen,tNineNext,rNineNext,qEighteen,aOne,bZero,cZero,tOut⟩)⟩
    exact Or.inr ⟨roomAfter,base,baseChoices,matched,pValue,pLow,phase.1,emission,
      nextULow,nextTLow,nextRLow,uh,th,rh,aBit,bBit,cBit,nextT,nextR,nextQ,
      highU,highT,highR,followingULow,tail.1,tail.2⟩
  · change U j=9 at uNine
    have exactRow : T j=9 ∧ R j=9 ∧ Q j=18 ∧ a=1 ∧ b=0 ∧ c=0 := by
      rcases scalar with nine | small | twelve | fourteen
      · exact nine.2
      · have wrong : (9=10 ∨ 9=11) := by simpa only [uNine] using small.1
        rcases wrong with wrong | wrong <;> contradiction
      · have wrong : (9:Nat)=12 := by simpa only [uNine] using twelve.1
        contradiction
      · have wrong : (9:Nat)=14 := by simpa only [uNine] using fourteen.1
        contradiction
    obtain ⟨tNineNext,rNineNext,qEighteen,aOne,bZero,cZero⟩ := exactRow
    exact Or.inl ⟨uNine,room,nextLower,Or.inr uNine,tNineNext,rNineNext,
      nextULow,nextTLow,nextRLow,aOne,bZero,cZero,qEighteen⟩

theorem same_lower_four_low010_has_finite_matched_exit
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : LowerFourRunState P U W L i) :
    LowerFourFirstMatchedExit P U W L i := by
  have finite : ∀ fuel start,W-start≤fuel → LowerFourRunState P U W L start →
      LowerFourFirstMatchedExit P U W L start := by
    intro fuel
    induction fuel with
    | zero =>
      intro start bounded frame
      have inside := frame.1
      omega
    | succ fuel ih =>
      intro start bounded frame
      have step := lower_four_raw_step P U W L start
        hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR frame
      rcases step with ⟨nextNine,nextFrame⟩ | exit
      · have nextBound := fuel_decrease W start fuel frame.1 bounded
        obtain ⟨finish,afterNext,finishRoom,allFrames,laterNines,atExit⟩ :=
          ih (start+1) nextBound nextFrame
        refine ⟨finish,Nat.le_trans (Nat.le_succ start) afterNext,finishRoom,?_,?_,atExit⟩
        · intro s afterStart beforeFinish
          by_cases same : s=start
          · simpa only [same] using frame
          · exact allFrames s (next_le_of_ne start s afterStart same) beforeFinish
        · intro s afterStart beforeFinish
          by_cases same : s=start+1
          · simpa only [same] using nextNine
          · exact laterNines s (next_lt_of_ne start s afterStart same) beforeFinish
      · refine ⟨start,Nat.le_refl start,exit.1,?_,?_,exit⟩
        · intro s afterStart beforeStart
          have same : s=start := Nat.le_antisymm beforeStart afterStart
          simpa only [same] using frame
        · intro s afterStart beforeStart
          exact False.elim (empty_strict_interval start s afterStart beforeStart)
  exact finite (W-i) i (Nat.le_refl _) state

theorem same_small_low110_four_six_eleven_lower_finite_exit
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
        U (i+1)=6 →
        nextColumns (nextColumns (nextColumns U L) L) L (i+1)=11 →
        LowerFourFirstMatchedExit P U W L ((i+1)+1)) := by
  have previous := same_small_low110_four_middle_reduction P U W L i
    hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state
  refine ⟨previous.1,?_⟩
  intro qFour uSix qEleven
  obtain ⟨base,_baseChoices,support⟩ := previous.2 qFour (Or.inr uSix)
  have entry := support.1
  have baseFive := six_selects_five (U (i+1)) base uSix entry.2.2.2.1
  obtain ⟨_entry,_room,_aBit,_bBit,_cBit,_tBalance,_rBalance,_currentBalance,
    _incomingU,_incomingT,_incomingR,_uLower,_uUpper,_rows,_phase,
    _fourRange,_fiveRange,minimum,_maximum⟩ := support
  have boundary := minimum
    (eleven_is_minimum (nextColumns (nextColumns (nextColumns U L) L) L (i+1))
      base qEleven baseFive)
  obtain ⟨roomAfter,_outerU,_outerT,_outerR,uFour,tNine,rNine,qEighteen,
    ul,tl,rl,innerU,innerT,innerR,_nextU,_nextT,_nextR,endpoint⟩ := boundary
  have lower : LowerMismatch P W ((i+1)+1) := by
    rcases endpoint with ⟨four,_matched⟩ | ⟨_five,lower⟩
    · have wrong : (5:Nat)=4 := baseFive.symm.trans four
      contradiction
    · exact lower
  have inside : (i+1)+1<W := inside_of_room ((i+1)+1) W roomAfter
  have frame : LowerFourRunState P U W L ((i+1)+1) :=
    ⟨inside,lower,Or.inl uFour,tNine,rNine,ul,tl,rl,innerU,innerT,innerR,qEighteen⟩
  exact same_lower_four_low010_has_finite_matched_exit P U W L ((i+1)+1)
    hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR frame

#check same_lower_four_low010_has_finite_matched_exit
#print axioms same_lower_four_low010_has_finite_matched_exit
#check same_small_low110_four_six_eleven_lower_finite_exit
#print axioms same_small_low110_four_six_eleven_lower_finite_exit

end P196.Research.OneEightLow111FourLowerFiniteExit

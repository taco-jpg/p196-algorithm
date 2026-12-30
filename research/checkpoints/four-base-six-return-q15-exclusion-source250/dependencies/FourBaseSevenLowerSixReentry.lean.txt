import OneEightLow111FourBaseTwoExhaustiveReturn

namespace P196.Research.OneEightLow111FourBaseSevenLowerSixReentry
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.HeadTenTransientReflectedCarries
open P196.Research.OneEightLow111SmallSurvivorSuccessor
open P196.Research.OneEightLow111FourLowerFiniteExit
open P196.Research.OneEightLow111FourBaseTwoLowerOne
open P196.Research.OneEightLow111FourBaseTwoEighteenReturn
open P196.Research.OneEightLow111FourBaseTwoMiddleReturn
open P196.Research.OneEightLow111FourBaseTwoExhaustiveReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED.
   Reuse the complete248 parent and its SAME first/later selected witnesses.
   The guarded base7/Q18 endpoint retains its matched2/U9 escape.
   Its actual R0 Lower6 branch returns to the existing242 matched boundary
   or the existing Lower9 finite consumer. No new finite-existence proof,
   caller premise, canonical reset, or orbit196 membership is asserted.
   The exact242 proof-only repair remains native pending. -/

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
def LowerSixZeroReentryEntry
    (P U : Nat → Nat) (W L j : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  j<W ∧ LowerMismatch P W j ∧ U j=6 ∧ T j=14 ∧ R j=9 ∧ Q j=18 ∧
    carry U j=1 ∧ carry T j=1 ∧ carry R j=0 ∧
    carry U (L-j)=0 ∧ carry T (L-j)=1 ∧ carry R (L-j)=0 ∧
    carry U (L-(j+1))=1 ∧ carry T (L-(j+1))=0 ∧
    carry R (L-(j+1))=0

def LowerSixControlledReturn
    (P U : Nat → Nat) (W L j : Nat) : Prop :=
  LowerFourMatchedExit P U W L j ∨
    (U (j+1)=9 ∧ LowerFourRunState P U W L (j+1) ∧
      LowerFourFirstMatchedExit P U W L (j+1))

def SevenEighteenNextSupport
    (P U : Nat → Nat) (W L finish : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := finish+1
  let c := carry R (L-(j+1))
  j<W ∧ carry U j=1 ∧ carry T j=1 ∧ carry R j=0 ∧
    carry U (L-j)=0 ∧ carry T (L-j)=1 ∧ carry R (L-j)=0 ∧
    ((Matched P W j 2 ∧ U j=9 ∧ T j=9 ∧ R j=0 ∧
      Q j=c ∧ c≤1 ∧ (Q j=0 ∨ Q j=1) ∧
      carry U (L-(j+1))=0 ∧ carry T (L-(j+1))=1) ∨
     (LowerSixZeroReentryEntry P U W L j ∧
      LowerSixControlledReturn P U W L j))

def BaseTwoExhaustiveFiniteReturnWithSevenReentry
    (P U : Nat → Nat) (W L k : Nat) : Prop :=
  let Q := nextColumns (nextColumns (nextColumns U L) L) L
  ∃ finish base, (
k<finish ∧ finish<W ∧ base≤8 ∧
    Matched P W finish base ∧ U finish=base+10 ∧
    (∀ s,k≤s → s<finish →
      LowerMismatch P W s ∧ (k<s → U s=9)) ∧
    (((Q k=16 ∨ Q k=17) ∧
      (∀ s,k<s → s≤finish → MiddleZeroZeroFrame U L k s) ∧
      (∀ s,k<s → s<finish → MiddleLowerNineRow U L s) ∧
      MiddleMatchedReturnEndpoint P U W L k finish base ∧
      (Q k=16 → MiddleImmediateSixteenReturn U L k finish base) ∧
      (Q k=17 → MiddleSeventeenEndpointTiming U L k finish base)) ∨
     (Q k=18 ∧
      (∀ s,k<s → s≤finish → ZeroLowReflected110 U L s) ∧
      (∀ s,k<s → s<finish → EighteenNineRow U L s) ∧
      EighteenMatchedReturnEndpoint P U W L finish base))
  ) ∧ (Q k=18 → base=7 → Q finish=18 →
    SevenEighteenNextSupport P U W L finish)

def LowerFourFirstMatchedExitWithBaseTwoSevenReentry
    (P U : Nat → Nat) (W L start : Nat) : Prop :=
  let Q := nextColumns (nextColumns (nextColumns U L) L) L
  ∃ finish, (
start≤finish ∧ finish+2<W ∧
    (∀ s,start≤s → s≤finish → LowerFourRunState P U W L s) ∧
    (∀ s,start<s → s≤finish → U s=9) ∧
    LowerFourMatchedExit P U W L finish ∧
    (U (finish+1)=12 →
      (BaseTwoLowerOneSupport P U W L (finish+1) ∧
        ((Q ((finish+1)+1)=16 ∨ Q ((finish+1)+1)=17) →
          LowerOneMiddleFiniteReturn P U W L ((finish+1)+1))) ∧
      Q ((finish+1)+1)≠15 ∧
      (Q ((finish+1)+1)=16 ∨ Q ((finish+1)+1)=17 ∨ Q ((finish+1)+1)=18) ∧
      BaseTwoExhaustiveFiniteReturn P U W L ((finish+1)+1))
  ) ∧ (U (finish+1)=12 →
    BaseTwoExhaustiveFiniteReturnWithSevenReentry P U W L ((finish+1)+1))

private theorem inside_extended (i W L : Nat)
    (hLW : L=W+1) (inside : i<W) : i<L := by omega

private theorem seven_eighteen_bits (q y z : Nat)
    (yBit : y≤1) (zBit : z≤1)
    (qValue : q=16+2*y+z) (qEighteen : q=18) :
    y=1 ∧ z=0 := by omega

private theorem seven_normal_floor (u base : Nat)
    (emission : u=7+base) : 6≤u := by omega

private theorem seven_lower_value (u : Nat)
    (emission : u+1=7) : u=6 := by omega

private theorem six_floor (u : Nat) (six : u=6) : 6≤u := by omega

private theorem six_not_seven_normal (u base : Nat)
    (emission : u=7+base) (six : u=6) : False := by omega

private theorem seven_nine_base (u base : Nat)
    (emission : u=7+base) (nine : u=9) : base=2 := by omega

private theorem nine_not_seven_lower (u : Nat)
    (emission : u+1=7) (nine : u=9) : False := by omega

private theorem nine_not_seven_upper (u : Nat)
    (emission : u=7+10) (nine : u=9) : False := by omega

private theorem q_zero_one (q c : Nat)
    (value : q=c) (bounded : c≤1) : q=0 ∨ q=1 := by omega

private theorem middle_not_eighteen (q : Nat)
    (middle : q=16 ∨ q=17) (eighteen : q=18) : False := by omega

private theorem seven_next_scalar
    (u t r q a b c : Nat)
    (lower : 6≤u) (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (uh : (u+a)/10=0) (th : (t+b)/10=1) (rh : (r+c)/10=0)
    (et : t=(u+1)%10+(u+a)%10)
    (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) :
    u=6 ∨ (u=9 ∧ t=9 ∧ r=0 ∧ q=c ∧ a=0 ∧ b=1) := by
  have upper : u≤9 := by omega
  have values : u=6 ∨ u=7 ∨ u=8 ∨ u=9 := by omega
  have aa : a=0 ∨ a=1 := by omega
  have bb : b=0 ∨ b=1 := by omega
  have cc : c=0 ∨ c=1 := by omega
  rcases values with rfl | rfl | rfl | rfl <;>
    rcases aa with rfl | rfl <;> rcases bb with rfl | rfl <;>
    rcases cc with rfl | rfl <;> subst t r q <;> first | omega | decide

private theorem six_actual_one_rows (t r q b c : Nat)
    (bBit : b≤1) (cBit : c≤1)
    (et : t=(6+1)%10+(6+1)%10)
    (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) (rh : (r+c)/10=0) :
    t=14 ∧ r=9 ∧ q=18 ∧ b=0 ∧ c=0 := by
  have bb : b=0 ∨ b=1 := by omega
  have cc : c=0 ∨ c=1 := by omega
  rcases bb with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst t r q <;> first | omega | decide

private theorem lower_six_zero_raw_step
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : LowerSixZeroReentryEntry P U W L i) :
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
  obtain ⟨inside,lower,uSix,tFourteen,rNine,_qHere,ul,tl,rl,
    _uBefore,_tBefore,_rBefore,uh,th,rh⟩ := state
  change T i=14 at tFourteen
  change R i=9 at rNine
  change carry T i=1 at tl
  change carry R i=0 at rl
  change carry T (L-j)=0 at th
  change carry R (L-j)=0 at rh
  have pNotHead : P i≠10 := by
    rw [lower.1]
    decide
  have room : j<W := room_after_nonhead P W i hP inside hP0 pNotHead
  have jL : j<L := inside_extended j W L hLW room
  have aBit : a≤1 := row_bit U L (L-(j+1)) hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L (L-(j+1)) hT (Nat.sub_le _ _)
  have cBit : c≤1 := row_bit R L (L-(j+1)) hR (Nat.sub_le _ _)
  have nextULow : carry U j=0 := by
    simpa only [uSix,ul,Nat.reduceAdd,Nat.reduceDiv] using row_low U i
  have nextTLow : carry T j=1 := by
    simpa only [tFourteen,tl,Nat.reduceAdd,Nat.reduceDiv] using row_low T i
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

theorem same_lower_six_zero_controlled_return
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : LowerSixZeroReentryEntry P U W L i) :
    LowerSixZeroReentryEntry P U W L i ∧ LowerSixControlledReturn P U W L i := by
  have next := lower_six_zero_raw_step P U W L i hP hU hT hR hLW hGrowP hPU hP0
    hcU hcT hcR state
  refine ⟨state,?_⟩
  rcases next with ⟨uNine,nextEntry⟩ | matchedExit
  · exact Or.inr ⟨uNine,nextEntry,
      same_lower_four_low010_has_finite_matched_exit P U W L (i+1)
        hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR nextEntry⟩
  · exact Or.inl matchedExit

private theorem existing_seven_eighteen_next
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : EighteenMatchedReturnEndpoint P U W L i 7)
    (qEighteen : nextColumns (nextColumns (nextColumns U L) L) L i=18) :
    SevenEighteenNextSupport P U W L i := by
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  let x := carry U (L-j)
  let y := carry T (L-j)
  let z := carry R (L-j)
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  change Q i=18 at qEighteen
  obtain ⟨room,_baseChoices,matched,_emission,_frame,
    _xBit,yBit,zBit,_tForm,_rSmall,_qForm,nextULow,nextRLow,
    _atFour,atLarge,atSeven⟩ := state
  obtain ⟨xZero,_tFourteen,_rValue,qValue,_atYOne⟩ := atSeven rfl
  change x=0 at xZero
  change Q i=16+2*y+z at qValue
  have yz : y=1 ∧ z=0 :=
    seven_eighteen_bits (Q i) y z yBit zBit qValue qEighteen
  have nextTLow : carry T j=1 := (atLarge (Or.inr (Or.inr rfl))).2
  change carry U j=1 at nextULow
  change carry R j=0 at nextRLow
  have jL : j<L := inside_extended j W L hLW room
  have aBit : a≤1 := row_bit U L (L-(j+1)) hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L (L-(j+1)) hT (Nat.sub_le _ _)
  have cBit : c≤1 := row_bit R L (L-(j+1)) hR (Nat.sub_le _ _)
  have highU : (U j+a)/10=0 := by
    have step := row_high U L j hU jL
    change x=(U j+a)/10 at step
    exact step.symm.trans xZero
  have highT : (T j+b)/10=1 := by
    have step := row_high T L j hT jL
    change y=(T j+b)/10 at step
    exact step.symm.trans yz.1
  have highR : (R j+c)/10=0 := by
    have step := row_high R L j hR jL
    change z=(R j+c)/10 at step
    exact step.symm.trans yz.2
  have nextT : T j=(U j+1)%10+(U j+a)%10 := by
    have step := row_ng U L j hU jL hcU
    change T j=(U j+carry U j)%10+(U j+a)%10 at step
    simpa only [nextULow] using step
  have nextR : R j=(T j+1)%10+(T j+b)%10 := by
    have step := row_ng T L j hT jL hcT
    change R j=(T j+carry T j)%10+(T j+b)%10 at step
    simpa only [nextTLow] using step
  have nextQ : Q j=R j%10+(R j+c)%10 := by
    have step := row_ng R L j hR jL hcR
    change Q j=(R j+carry R j)%10+(R j+c)%10 at step
    simpa only [nextRLow,Nat.add_zero] using step
  have phase := (same_matched_ancestor_phase_step P U W i 7 hP room
    hGrowP hPU (by decide) matched).2
  change (∃ nextBase,nextBase≤9 ∧ Matched P W j nextBase ∧ U j=7+nextBase) ∨
    (LowerMismatch P W j ∧ U j+1=7) ∨
    (UpperMismatch P W j ∧ U j=7+10) at phase
  have floor : 6≤U j := by
    rcases phase with ⟨base,_bounded,_matched,emission⟩ |
      ⟨_lower,emission⟩ | ⟨_upper,emission⟩
    · exact seven_normal_floor (U j) base emission
    · exact six_floor (U j) (seven_lower_value (U j) emission)
    · exact seven_normal_floor (U j) 10 emission
  have selected := seven_next_scalar (U j) (T j) (R j) (Q j) a b c
    floor aBit bBit cBit highU highT highR nextT nextR nextQ
  refine ⟨room,nextULow,nextTLow,nextRLow,xZero,yz.1,yz.2,?_⟩
  rcases selected with uSix | nine
  · have nextLower : LowerMismatch P W j := by
      rcases phase with ⟨base,_bounded,_matched,emission⟩ |
        ⟨lower,_emission⟩ | ⟨_upper,emission⟩
      · exact False.elim (six_not_seven_normal (U j) base emission uSix)
      · exact lower
      · exact False.elim (six_not_seven_normal (U j) 10 emission uSix)
    have aOne : a=1 :=
      same_head_ten_lower_reflected_one P U W L j
        hP hU hLW hGrowP hPU hP0 room nextLower
    have tSix : T j=(6+1)%10+(6+1)%10 := by
      simpa only [uSix,aOne] using nextT
    obtain ⟨tFourteenNext,rNine,qNextEighteen,bZero,cZero⟩ :=
      six_actual_one_rows (T j) (R j) (Q j) b c
        bBit cBit tSix nextR nextQ highR
    have entry : LowerSixZeroReentryEntry P U W L j :=
      ⟨room,nextLower,uSix,tFourteenNext,rNine,qNextEighteen,
        nextULow,nextTLow,nextRLow,xZero,yz.1,yz.2,aOne,bZero,cZero⟩
    exact Or.inr (same_lower_six_zero_controlled_return P U W L j
      hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR entry)
  · obtain ⟨uNine,tNine,rZero,qActual,aZero,bOne⟩ := nine
    have nextMatched : Matched P W j 2 := by
      rcases phase with ⟨base,_bounded,matchedNext,emission⟩ |
        ⟨_lower,emission⟩ | ⟨_upper,emission⟩
      · have baseTwo : base=2 := seven_nine_base (U j) base emission uNine
        simpa only [baseTwo] using matchedNext
      · exact False.elim (nine_not_seven_lower (U j) emission uNine)
      · exact False.elim (nine_not_seven_upper (U j) emission uNine)
    exact Or.inl ⟨nextMatched,uNine,tNine,rZero,qActual,cBit,
      q_zero_one (Q j) c qActual cBit,aZero,bOne⟩

private theorem existing_exhaustive_seven_attachment
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : BaseTwoExhaustiveFiniteReturn P U W L i) :
    BaseTwoExhaustiveFiniteReturnWithSevenReentry P U W L i := by
  let Q := nextColumns (nextColumns (nextColumns U L) L) L
  obtain ⟨finish,base,after,before,bounded,matched,emission,run,tagged⟩ := state
  refine ⟨finish,base,⟨after,before,bounded,matched,emission,run,tagged⟩,?_⟩
  intro initialEighteen baseSeven endpointEighteen
  rcases tagged with middle | eighteen
  · exact False.elim (middle_not_eighteen (Q i) middle.1 initialEighteen)
  · have endpoint : EighteenMatchedReturnEndpoint P U W L finish 7 := by
      have current := eighteen.2.2.2
      simpa only [baseSeven] using current
    exact existing_seven_eighteen_next P U W L finish
      hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR endpoint endpointEighteen

theorem same_small_low110_four_six_eleven_base_seven_controlled_reentry
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : SmallLow110SurvivingEntry P U W L i)  :
    ((((SmallLow110NextSupport P U W L i ∧
      (nextColumns (nextColumns (nextColumns U L) L) L i=4 →
        U (i+1)=6 →
        nextColumns (nextColumns (nextColumns U L) L) L (i+1)=11 →
        LowerFourFirstMatchedExit P U W L ((i+1)+1))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L i=4 →
      U (i+1)=6 →
      nextColumns (nextColumns (nextColumns U L) L) L (i+1)=11 →
      LowerFourFirstMatchedExitWithBaseTwo P U W L ((i+1)+1))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L i=4 →
      U (i+1)=6 →
      nextColumns (nextColumns (nextColumns U L) L) L (i+1)=11 →
      LowerFourFirstMatchedExitWithBaseTwoMiddle P U W L ((i+1)+1))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L i=4 →
      U (i+1)=6 →
      nextColumns (nextColumns (nextColumns U L) L) L (i+1)=11 →
      LowerFourFirstMatchedExitWithBaseTwoExhaustive P U W L ((i+1)+1))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L i=4 →
      U (i+1)=6 →
      nextColumns (nextColumns (nextColumns U L) L) L (i+1)=11 →
      LowerFourFirstMatchedExitWithBaseTwoSevenReentry P U W L ((i+1)+1)) := by
  have previous := same_small_low110_four_six_eleven_base_two_exhaustive_refinement P U W L i
    hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state
  refine ⟨previous,?_⟩
  intro qFour uSix qEleven
  obtain ⟨finish,afterStart,finishRoom,allFrames,laterNines,atExit,atBaseTwo⟩ :=
    previous.2 qFour uSix qEleven
  refine ⟨finish,⟨afterStart,finishRoom,allFrames,laterNines,atExit,atBaseTwo⟩,?_⟩
  intro uTwelve
  have current := atBaseTwo uTwelve
  exact existing_exhaustive_seven_attachment P U W L ((finish+1)+1)
    hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR current.2.2.2

#check same_lower_six_zero_controlled_return
#print axioms same_lower_six_zero_controlled_return
#check same_small_low110_four_six_eleven_base_seven_controlled_reentry
#print axioms same_small_low110_four_six_eleven_base_seven_controlled_reentry

end P196.Research.OneEightLow111FourBaseSevenLowerSixReentry

import OneEightLow111FourBaseSixFifteenExclusion

namespace P196.Research.OneEightLow111FourBaseSixResidualNextSupport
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
open P196.Research.OneEightLow111FourBaseSevenLowerSixReentry
open P196.Research.OneEightLow111FourBaseSixFifteenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED.
   Refine source250's SAME later matched-base6 endpoint by its next actual
   phase and rows. Endpoint Q8/Q9 force matched3 triple-nine successors
   with different actual reflected-R bits. The other five Q values have
   restricted next matched bases; Lower occurs only at Q10 and Upper only
   at Q14. A successor Q18 can arise only from endpoint Q8,Q10,Q12.
   All actual future bits, the entire250 parent and the SAME first/later
   selected witnesses are retained. Seven exact private copies receive zero
   new proof credit. No caller room/carry/future premise is added. -/

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N-i) = (X i+carry X (N-(i+1)))/10 := by
  have index : N-1-i=N-(i+1) := by omega
  simpa only [index] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i<N) (hc : carry X N=0) :
    nextColumns X N i=(X i+carry X i)%10+
      (X i+carry X (N-(i+1)))%10 := by
  have index : N-1-i=N-(i+1) := by omega
  simpa only [index] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem inside_extended (i W L : Nat)
    (hLW : L=W+1) (inside : i<W) : i<L := by omega

private theorem six_endpoint_q_balance (r q x y z : Nat)
    (rBalance : r+20=4*6+2*x+y) (qValue : q=2*r+z) :
    q=8+4*x+2*y+z := by omega

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i+1)=(X i+carry X i)/10 := rfl

private theorem six_normal_profile (u base : Nat)
    (baseBound : base≤9) (emission : u=6+base) :
    5≤u ∧ u≤16 ∧ u≠5 ∧ u≠16 := by omega

private theorem six_lower_value (u : Nat)
    (emission : u+1=6) : u=5 := by omega

private theorem six_upper_value (u : Nat)
    (emission : u=6+10) : u=16 := by omega

private theorem five_sixteen_conflict (u : Nat)
    (five : u=5) (sixteen : u=16) : False := by omega

private theorem six_phase_normal_selection
    (P : Nat → Nat) (W j selected u : Nat)
    (selectedBound : selected≤9)
    (phase :
      (∃ base,base≤9 ∧ Matched P W j base ∧ u=6+base) ∨
      (LowerMismatch P W j ∧ u+1=6) ∨
      (UpperMismatch P W j ∧ u=6+10))
    (uValue : u=6+selected) :
    Matched P W j selected := by
  have selectedProfile := six_normal_profile u selected selectedBound uValue
  rcases phase with ⟨base,_baseBound,matched,emission⟩ |
    ⟨_lower,emission⟩ | ⟨_upper,emission⟩
  · have equal : base=selected := Nat.add_left_cancel (emission.symm.trans uValue)
    simpa only [equal] using matched
  · exact False.elim (selectedProfile.2.2.1 (six_lower_value u emission))
  · exact False.elim (selectedProfile.2.2.2 (six_upper_value u emission))

private theorem six_phase_lower_selection
    (P : Nat → Nat) (W j u : Nat)
    (phase :
      (∃ base,base≤9 ∧ Matched P W j base ∧ u=6+base) ∨
      (LowerMismatch P W j ∧ u+1=6) ∨
      (UpperMismatch P W j ∧ u=6+10))
    (uFive : u=5) :
    LowerMismatch P W j := by
  rcases phase with ⟨base,baseBound,_matched,emission⟩ |
    ⟨lower,_emission⟩ | ⟨_upper,emission⟩
  · exact False.elim ((six_normal_profile u base baseBound emission).2.2.1 uFive)
  · exact lower
  · exact False.elim (five_sixteen_conflict u uFive (six_upper_value u emission))

private theorem six_phase_upper_selection
    (P : Nat → Nat) (W j u : Nat)
    (phase :
      (∃ base,base≤9 ∧ Matched P W j base ∧ u=6+base) ∨
      (LowerMismatch P W j ∧ u+1=6) ∨
      (UpperMismatch P W j ∧ u=6+10))
    (uSixteen : u=16) :
    UpperMismatch P W j := by
  rcases phase with ⟨base,baseBound,_matched,emission⟩ |
    ⟨_lower,emission⟩ | ⟨upper,_emission⟩
  · exact False.elim ((six_normal_profile u base baseBound emission).2.2.2 uSixteen)
  · exact False.elim (five_sixteen_conflict u (six_lower_value u emission) uSixteen)
  · exact upper

private theorem six_residual_next_scalar
    (u t r q s a b c : Nat)
    (uLower : 5≤u) (uUpper : u≤16)
    (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (tRow : t=(u+1)%10+(u+a)%10)
    (rRow : r=(t+1)%10+(t+b)%10)
    (sRow : s=r%10+(r+c)%10)
    (qBalance : q=8+4*((u+a)/10)+2*((t+b)/10)+(r+c)/10) :
    (u=5 → a=1) → (u=16 → a=0) →
    (q=8 → u=9 ∧ t=9 ∧ r=9 ∧ s=18 ∧ a=0 ∧ b=0 ∧ c=0) ∧
    (q=9 → u=9 ∧ t=9 ∧ r=9 ∧ s=9 ∧ a=0 ∧ b=0 ∧ c=1) ∧
    (q=10 → u=5 ∨ u=6 ∨ u=9) ∧
    (q=11 → u=6 ∨ u=7 ∨ u=8) ∧
    (q=12 → u=9 ∨ u=10 ∨ u=11 ∨ u=14) ∧
    (q=13 → u=11 ∨ u=12 ∨ u=13 ∨ u=14) ∧
    (q=14 → u=14 ∨ u=15 ∨ u=16) ∧
    (u=5 → q=10 ∧ t=12 ∧ r=5+b ∧ s=10+2*b+c ∧ a=1) ∧
    (u=6 → q=10 →
      t=13+a ∧ r=7+2*a+b ∧ r+c<10 ∧ s=2*r+c) ∧
    (u=9 → q=10 → t=9 ∧ r=0 ∧ s=c ∧ a=0 ∧ b=1) ∧
    (u=16 → q=14 ∧ t=13 ∧ r=7+b ∧ s=14+2*b+c ∧ a=0) ∧
    (s=18 → q=8 ∨ q=10 ∨ q=12) := by
  have uCases :
      u=5 ∨ u=6 ∨ u=7 ∨ u=8 ∨ u=9 ∨ u=10 ∨ u=11 ∨
      u=12 ∨ u=13 ∨ u=14 ∨ u=15 ∨ u=16 := by omega
  have aCases : a=0 ∨ a=1 := by omega
  have bCases : b=0 ∨ b=1 := by omega
  have cCases : c=0 ∨ c=1 := by omega
  rcases uCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  all_goals rcases aCases with rfl | rfl
  all_goals rcases bCases with rfl | rfl
  all_goals rcases cCases with rfl | rfl
  all_goals subst t r s q
  all_goals decide

def SixReturnResidualNextSupport
    (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  j<W ∧ 5≤U j ∧ U j≤16 ∧ a≤1 ∧ b≤1 ∧ c≤1 ∧
    carry U j=1 ∧ carry T j=1 ∧ carry R j=0 ∧
    T j=(U j+1)%10+(U j+a)%10 ∧
    R j=(T j+1)%10+(T j+b)%10 ∧
    Q j=R j%10+(R j+c)%10 ∧
    carry U (L-j)=(U j+a)/10 ∧
    carry T (L-j)=(T j+b)/10 ∧
    carry R (L-j)=(R j+c)/10 ∧
    carry U (j+1)=(U j+1)/10 ∧
    carry T (j+1)=(T j+1)/10 ∧
    carry R (j+1)=R j/10 ∧
    (Q i=8 →
      Matched P W j 3 ∧ U j=9 ∧ T j=9 ∧ R j=9 ∧ Q j=18 ∧
        a=0 ∧ b=0 ∧ c=0 ∧
        carry U (j+1)=1 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∧
    (Q i=9 →
      Matched P W j 3 ∧ U j=9 ∧ T j=9 ∧ R j=9 ∧ Q j=9 ∧
        a=0 ∧ b=0 ∧ c=1 ∧
        carry U (j+1)=1 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∧
    (Q i=10 →
      (LowerMismatch P W j ∧ U j=5 ∧ T j=12 ∧ R j=5+b ∧
        Q j=10+2*b+c ∧ a=1) ∨
      (Matched P W j 0 ∧ U j=6 ∧ T j=13+a ∧ R j=7+2*a+b ∧
        R j+c<10 ∧ Q j=2*R j+c) ∨
      (Matched P W j 3 ∧ U j=9 ∧ T j=9 ∧ R j=0 ∧ Q j=c ∧
        a=0 ∧ b=1)) ∧
    (Q i=11 → ∃ nextBase,nextBase≤2 ∧
      Matched P W j nextBase ∧ U j=6+nextBase) ∧
    (Q i=12 → ∃ nextBase,
      (nextBase=3 ∨ nextBase=4 ∨ nextBase=5 ∨ nextBase=8) ∧
      Matched P W j nextBase ∧ U j=6+nextBase) ∧
    (Q i=13 → ∃ nextBase,5≤nextBase ∧ nextBase≤8 ∧
      Matched P W j nextBase ∧ U j=6+nextBase) ∧
    (Q i=14 →
      (∃ nextBase,(nextBase=8 ∨ nextBase=9) ∧
        Matched P W j nextBase ∧ U j=6+nextBase) ∨
      (UpperMismatch P W j ∧ U j=16 ∧ T j=13 ∧ R j=7+b ∧
        Q j=14+2*b+c ∧ a=0)) ∧
    (Q j=18 → Q i=8 ∨ Q i=10 ∨ Q i=12)

def BaseTwoExhaustiveFiniteReturnWithSixNextSupport
    (P U : Nat → Nat) (W L k : Nat) : Prop :=
  let Q := nextColumns (nextColumns (nextColumns U L) L) L
  ∃ finish base, (
(
(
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
  ) ∧ (Q k=18 → base=6 → SixReturnFifteenExcluded U L finish)) ∧
    (Q k=18 → base=6 → SixReturnResidualNextSupport P U W L finish)

def LowerFourFirstMatchedExitWithBaseTwoSixNextSupport
    (P U : Nat → Nat) (W L start : Nat) : Prop :=
  let Q := nextColumns (nextColumns (nextColumns U L) L) L
  ∃ finish, (
(
(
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
  ) ∧ (U (finish+1)=12 →
    BaseTwoExhaustiveFiniteReturnWithSixExclusion P U W L ((finish+1)+1))) ∧
    (U (finish+1)=12 →
      BaseTwoExhaustiveFiniteReturnWithSixNextSupport P U W L ((finish+1)+1))

theorem same_matched_six_eighteen_return_residual_next_support
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (_hcR : carry (nextColumns (nextColumns U L) L) L=0)

    (state : EighteenMatchedReturnEndpoint P U W L i 6) :
    (EighteenMatchedReturnEndpoint P U W L i 6 ∧
      SixReturnFifteenExcluded U L i) ∧
      SixReturnResidualNextSupport P U W L i := by
  have previous := same_matched_six_eighteen_return_not_fifteen P U W L i
    hP hU hT hR hLW hGrowP hPU hP0 hcU hcT _hcR state
  refine ⟨previous,?_⟩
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
  change carry R L=0 at _hcR
  obtain ⟨room,_baseChoices,matched,_uValue,_frame,_xBit,_yBit,_zBit,
    _tForm,_rSmall,qValue,uLow,rLow,_atFour,atLarge,_atSeven⟩ := state
  obtain ⟨rBalance,tLow⟩ := atLarge (Or.inr (Or.inl rfl))
  change j<W at room
  change carry U j=1 at uLow
  change carry T j=1 at tLow
  change carry R j=0 at rLow
  change R i+20=4*6+2*x+y at rBalance
  change Q i=2*R i+z at qValue
  have endpointBalance : Q i=8+4*x+2*y+z :=
    six_endpoint_q_balance (R i) (Q i) x y z rBalance qValue
  have jL : j<L := inside_extended j W L hLW room
  have aBit : a≤1 := row_bit U L (L-(j+1)) hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L (L-(j+1)) hT (Nat.sub_le _ _)
  have cBit : c≤1 := row_bit R L (L-(j+1)) hR (Nat.sub_le _ _)
  have highU : x=(U j+a)/10 := by
    exact row_high U L j hU jL
  have highT : y=(T j+b)/10 := by
    exact row_high T L j hT jL
  have highR : z=(R j+c)/10 := by
    exact row_high R L j hR jL
  have tRow : T j=(U j+1)%10+(U j+a)%10 := by
    have step := row_ng U L j hU jL hcU
    change T j=(U j+carry U j)%10+(U j+a)%10 at step
    simpa only [uLow] using step
  have rRow : R j=(T j+1)%10+(T j+b)%10 := by
    have step := row_ng T L j hT jL hcT
    change R j=(T j+carry T j)%10+(T j+b)%10 at step
    simpa only [tLow] using step
  have qRow : Q j=R j%10+(R j+c)%10 := by
    have step := row_ng R L j hR jL _hcR
    change Q j=(R j+carry R j)%10+(R j+c)%10 at step
    simpa only [rLow,Nat.add_zero] using step
  have qBalance :
      Q i=8+4*((U j+a)/10)+2*((T j+b)/10)+(R j+c)/10 := by
    rw [highU,highT,highR] at endpointBalance
    exact endpointBalance
  have nextU : carry U (j+1)=(U j+1)/10 := by
    simpa only [uLow] using row_low U j
  have nextT : carry T (j+1)=(T j+1)/10 := by
    simpa only [tLow] using row_low T j
  have nextR : carry R (j+1)=R j/10 := by
    simpa only [rLow,Nat.add_zero] using row_low R j
  have phase := (same_matched_ancestor_phase_step P U W i 6 hP room
    hGrowP hPU (by decide) matched).2
  change (∃ nextBase,nextBase≤9 ∧ Matched P W j nextBase ∧ U j=6+nextBase) ∨
    (LowerMismatch P W j ∧ U j+1=6) ∨
    (UpperMismatch P W j ∧ U j=6+10) at phase
  have bounds : 5≤U j ∧ U j≤16 := by
    rcases phase with ⟨base,baseBound,_matched,emission⟩ |
      ⟨_lower,emission⟩ | ⟨_upper,emission⟩
    · have profile := six_normal_profile (U j) base baseBound emission
      exact ⟨profile.1,profile.2.1⟩
    · have five := six_lower_value (U j) emission
      simpa only [five] using (show 5≤5 ∧ 5≤16 from by decide)
    · have sixteen := six_upper_value (U j) emission
      simpa only [sixteen] using (show 5≤16 ∧ 16≤16 from by decide)
  have lowerBit : U j=5 → a=1 := by
    intro uFive
    have lower := six_phase_lower_selection P W j (U j) phase uFive
    exact same_head_ten_lower_reflected_one P U W L j
      hP hU hLW hGrowP hPU hP0 room lower
  have upperBit : U j=16 → a=0 := by
    intro uSixteen
    have upper := six_phase_upper_selection P W j (U j) phase uSixteen
    exact same_head_ten_upper_reflected_zero P U W L j
      hP hU hLW hGrowP hPU hP0 room upper
  obtain ⟨scalarEight,scalarNine,scalarTen,scalarEleven,scalarTwelve,
    scalarThirteen,scalarFourteen,scalarFive,scalarSix,scalarNineTen,
    scalarSixteen,eighteenSources⟩ :=
      six_residual_next_scalar (U j) (T j) (R j) (Q i) (Q j) a b c
        bounds.1 bounds.2 aBit bBit cBit tRow rRow qRow qBalance lowerBit upperBit
  have atEight : Q i=8 →
      Matched P W j 3 ∧ U j=9 ∧ T j=9 ∧ R j=9 ∧ Q j=18 ∧
        a=0 ∧ b=0 ∧ c=0 ∧
        carry U (j+1)=1 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0 := by
    intro qEight
    obtain ⟨uNine,tNine,rNine,qEighteen,aZero,bZero,cZero⟩ := scalarEight qEight
    have nextMatched := six_phase_normal_selection P W j 3 (U j) (by decide)
      phase (by simpa only [Nat.reduceAdd] using uNine)
    have lowU : carry U (j+1)=1 := by
      simpa only [uNine,Nat.reduceAdd,Nat.reduceDiv] using nextU
    have lowT : carry T (j+1)=1 := by
      simpa only [tNine,Nat.reduceAdd,Nat.reduceDiv] using nextT
    have lowR : carry R (j+1)=0 := by
      simpa only [rNine,Nat.reduceDiv] using nextR
    exact ⟨nextMatched,uNine,tNine,rNine,qEighteen,aZero,bZero,cZero,lowU,lowT,lowR⟩
  have atNine : Q i=9 →
      Matched P W j 3 ∧ U j=9 ∧ T j=9 ∧ R j=9 ∧ Q j=9 ∧
        a=0 ∧ b=0 ∧ c=1 ∧
        carry U (j+1)=1 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0 := by
    intro qNine
    obtain ⟨uNine,tNine,rNine,qNextNine,aZero,bZero,cOne⟩ := scalarNine qNine
    have nextMatched := six_phase_normal_selection P W j 3 (U j) (by decide)
      phase (by simpa only [Nat.reduceAdd] using uNine)
    have lowU : carry U (j+1)=1 := by
      simpa only [uNine,Nat.reduceAdd,Nat.reduceDiv] using nextU
    have lowT : carry T (j+1)=1 := by
      simpa only [tNine,Nat.reduceAdd,Nat.reduceDiv] using nextT
    have lowR : carry R (j+1)=0 := by
      simpa only [rNine,Nat.reduceDiv] using nextR
    exact ⟨nextMatched,uNine,tNine,rNine,qNextNine,aZero,bZero,cOne,lowU,lowT,lowR⟩
  have atTen : Q i=10 →
      (LowerMismatch P W j ∧ U j=5 ∧ T j=12 ∧ R j=5+b ∧
        Q j=10+2*b+c ∧ a=1) ∨
      (Matched P W j 0 ∧ U j=6 ∧ T j=13+a ∧ R j=7+2*a+b ∧
        R j+c<10 ∧ Q j=2*R j+c) ∨
      (Matched P W j 3 ∧ U j=9 ∧ T j=9 ∧ R j=0 ∧ Q j=c ∧
        a=0 ∧ b=1) := by
    intro qTen
    rcases scalarTen qTen with uFive | uSix | uNine
    · have lower := six_phase_lower_selection P W j (U j) phase uFive
      obtain ⟨_currentQ,tTwelve,rForm,qForm,aOne⟩ := scalarFive uFive
      exact Or.inl ⟨lower,uFive,tTwelve,rForm,qForm,aOne⟩
    · have nextMatched := six_phase_normal_selection P W j 0 (U j) (by decide)
        phase (by simpa only [Nat.reduceAdd] using uSix)
      obtain ⟨tForm,rForm,rSmall,qForm⟩ := scalarSix uSix qTen
      exact Or.inr (Or.inl ⟨nextMatched,uSix,tForm,rForm,rSmall,qForm⟩)
    · have nextMatched := six_phase_normal_selection P W j 3 (U j) (by decide)
        phase (by simpa only [Nat.reduceAdd] using uNine)
      obtain ⟨tNine,rZero,qForm,aZero,bOne⟩ := scalarNineTen uNine qTen
      exact Or.inr (Or.inr ⟨nextMatched,uNine,tNine,rZero,qForm,aZero,bOne⟩)
  have atEleven : Q i=11 → ∃ nextBase,nextBase≤2 ∧
      Matched P W j nextBase ∧ U j=6+nextBase := by
    intro qEleven
    rcases scalarEleven qEleven with uSix | uSeven | uEight
    · exact ⟨0,by decide,six_phase_normal_selection P W j 0 (U j) (by decide)
        phase (by simpa only [Nat.reduceAdd] using uSix),uSix⟩
    · exact ⟨1,by decide,six_phase_normal_selection P W j 1 (U j) (by decide)
        phase (by simpa only [Nat.reduceAdd] using uSeven),uSeven⟩
    · exact ⟨2,by decide,six_phase_normal_selection P W j 2 (U j) (by decide)
        phase (by simpa only [Nat.reduceAdd] using uEight),uEight⟩
  have atTwelve : Q i=12 → ∃ nextBase,
      (nextBase=3 ∨ nextBase=4 ∨ nextBase=5 ∨ nextBase=8) ∧
      Matched P W j nextBase ∧ U j=6+nextBase := by
    intro qTwelve
    rcases scalarTwelve qTwelve with uNine | uTen | uEleven | uFourteen
    · exact ⟨3,by decide,six_phase_normal_selection P W j 3 (U j) (by decide)
        phase (by simpa only [Nat.reduceAdd] using uNine),uNine⟩
    · exact ⟨4,by decide,six_phase_normal_selection P W j 4 (U j) (by decide)
        phase (by simpa only [Nat.reduceAdd] using uTen),uTen⟩
    · exact ⟨5,by decide,six_phase_normal_selection P W j 5 (U j) (by decide)
        phase (by simpa only [Nat.reduceAdd] using uEleven),uEleven⟩
    · exact ⟨8,by decide,six_phase_normal_selection P W j 8 (U j) (by decide)
        phase (by simpa only [Nat.reduceAdd] using uFourteen),uFourteen⟩
  have atThirteen : Q i=13 → ∃ nextBase,5≤nextBase ∧ nextBase≤8 ∧
      Matched P W j nextBase ∧ U j=6+nextBase := by
    intro qThirteen
    rcases scalarThirteen qThirteen with uEleven | uTwelve | uThirteen | uFourteen
    · exact ⟨5,by decide,by decide,
        six_phase_normal_selection P W j 5 (U j) (by decide)
          phase (by simpa only [Nat.reduceAdd] using uEleven),uEleven⟩
    · exact ⟨6,by decide,by decide,
        six_phase_normal_selection P W j 6 (U j) (by decide)
          phase (by simpa only [Nat.reduceAdd] using uTwelve),uTwelve⟩
    · exact ⟨7,by decide,by decide,
        six_phase_normal_selection P W j 7 (U j) (by decide)
          phase (by simpa only [Nat.reduceAdd] using uThirteen),uThirteen⟩
    · exact ⟨8,by decide,by decide,
        six_phase_normal_selection P W j 8 (U j) (by decide)
          phase (by simpa only [Nat.reduceAdd] using uFourteen),uFourteen⟩
  have atFourteen : Q i=14 →
      (∃ nextBase,(nextBase=8 ∨ nextBase=9) ∧
        Matched P W j nextBase ∧ U j=6+nextBase) ∨
      (UpperMismatch P W j ∧ U j=16 ∧ T j=13 ∧ R j=7+b ∧
        Q j=14+2*b+c ∧ a=0) := by
    intro qFourteen
    rcases scalarFourteen qFourteen with uFourteen | uFifteen | uSixteen
    · exact Or.inl ⟨8,by decide,
        six_phase_normal_selection P W j 8 (U j) (by decide)
          phase (by simpa only [Nat.reduceAdd] using uFourteen),uFourteen⟩
    · exact Or.inl ⟨9,by decide,
        six_phase_normal_selection P W j 9 (U j) (by decide)
          phase (by simpa only [Nat.reduceAdd] using uFifteen),uFifteen⟩
    · have upper := six_phase_upper_selection P W j (U j) phase uSixteen
      obtain ⟨_currentQ,tThirteen,rForm,qForm,aZero⟩ := scalarSixteen uSixteen
      exact Or.inr ⟨upper,uSixteen,tThirteen,rForm,qForm,aZero⟩
  exact ⟨room,bounds.1,bounds.2,aBit,bBit,cBit,uLow,tLow,rLow,tRow,rRow,qRow,
    highU,highT,highR,nextU,nextT,nextR,
    atEight,atNine,atTen,atEleven,atTwelve,atThirteen,atFourteen,eighteenSources⟩

private theorem middle_not_eighteen (q : Nat)
    (middle : q=16 ∨ q=17) (eighteen : q=18) : False := by omega

private theorem existing_exhaustive_six_next_attachment
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : BaseTwoExhaustiveFiniteReturnWithSixExclusion P U W L i) :
    BaseTwoExhaustiveFiniteReturnWithSixNextSupport P U W L i := by
  let Q := nextColumns (nextColumns (nextColumns U L) L) L
  obtain ⟨finish,base,parentBody,atSix⟩ := state
  refine ⟨finish,base,⟨parentBody,atSix⟩,?_⟩
  intro initialEighteen baseSix
  have tagged := parentBody.1.2.2.2.2.2.2
  rcases tagged with middle | eighteen
  · exact False.elim (middle_not_eighteen (Q i) middle.1 initialEighteen)
  · have endpoint : EighteenMatchedReturnEndpoint P U W L finish 6 := by
      have current := eighteen.2.2.2
      simpa only [baseSix] using current
    exact (same_matched_six_eighteen_return_residual_next_support P U W L finish
      hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR endpoint).2


theorem same_small_low110_four_six_eleven_base_six_residual_next_support
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : SmallLow110SurvivingEntry P U W L i)   :
    ((((((SmallLow110NextSupport P U W L i ∧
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
      LowerFourFirstMatchedExitWithBaseTwoSevenReentry P U W L ((i+1)+1))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L i=4 →
      U (i+1)=6 →
      nextColumns (nextColumns (nextColumns U L) L) L (i+1)=11 →
      LowerFourFirstMatchedExitWithBaseTwoSixExclusion P U W L ((i+1)+1))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L i=4 →
      U (i+1)=6 →
      nextColumns (nextColumns (nextColumns U L) L) L (i+1)=11 →
      LowerFourFirstMatchedExitWithBaseTwoSixNextSupport P U W L ((i+1)+1)) := by
  have previous := same_small_low110_four_six_eleven_base_six_fifteen_exclusion P U W L i
    hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state
  refine ⟨previous,?_⟩
  intro qFour uSix qEleven
  obtain ⟨finish,parentBody,atSix⟩ := previous.2 qFour uSix qEleven
  refine ⟨finish,⟨parentBody,atSix⟩,?_⟩
  intro uTwelve
  exact existing_exhaustive_six_next_attachment P U W L ((finish+1)+1)
    hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR (atSix uTwelve)

#check same_matched_six_eighteen_return_residual_next_support
#print axioms same_matched_six_eighteen_return_residual_next_support
#check same_small_low110_four_six_eleven_base_six_residual_next_support
#print axioms same_small_low110_four_six_eleven_base_six_residual_next_support

end P196.Research.OneEightLow111FourBaseSixResidualNextSupport

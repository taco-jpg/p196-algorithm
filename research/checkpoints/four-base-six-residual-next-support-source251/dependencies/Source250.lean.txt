import OneEightLow111FourBaseSevenLowerSixReentry

namespace P196.Research.OneEightLow111FourBaseSixFifteenExclusion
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
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED.
   Retain the complete249 parent and its SAME first/later selected witnesses.
   On the original Q18 return branch with selected later base6, the local
   endpoint Q is8..14: actual reflected-after111, equivalently local Q15,
   would force an Upper successor with reflected-U1 and contradict the
   accepted13 reflected-zero theorem. Original Q18 is not endpoint Q18.
   Reuse six existing private helper bodies, including the exact220
   scalar, with zero new proof credit. No finite-existence proof or caller premise is
   added. The later actual242 admission does not rewrite earlier history. -/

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

private theorem middle_not_eighteen (q : Nat)
    (middle : q=16 ∨ q=17) (eighteen : q=18) : False := by omega

private theorem high111_at_most_sixteen (u t r a b c : Nat)
    (uBound : u≤16) (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (uHigh : (u+a)/10=1) (tHigh : (t+b)/10=1) (rHigh : (r+c)/10=1)
    (tEmission : t=(u+1)%10+(u+a)%10)
    (rEmission : r=(t+1)%10+(t+b)%10) :
    u=16 ∧ a=1 := by
  have uLower : 9≤u := by omega
  have tLower : 9≤t := by omega
  have rLower : 9≤r := by omega
  have notNine : u≠9 := by
    intro nine
    have aOne : a=1 := by omega
    have tZero : t=0 := by
      simpa only [nine,aOne,Nat.reduceAdd,Nat.reduceMod] using tEmission
    omega
  have uAtLeastTen : 10≤u := by omega
  have uLowDiv : (u+1)/10=1 := by omega
  have leftU := Nat.mod_add_div (u+1) 10
  have rightU := Nat.mod_add_div (u+a) 10
  rw [uLowDiv] at leftU
  rw [uHigh] at rightU
  have tBalance : t+20=2*u+1+a := by omega
  have tBound : t≤14 := by omega
  have tLowDiv : (t+1)/10=1 := by omega
  have leftT := Nat.mod_add_div (t+1) 10
  have rightT := Nat.mod_add_div (t+b) 10
  rw [tLowDiv] at leftT
  rw [tHigh] at rightT
  have rBalance : r+20=2*t+1+b := by omega
  omega

private theorem six_endpoint_q_balance (r q x y z : Nat)
    (rBalance : r+20=4*6+2*x+y) (qValue : q=2*r+z) :
    q=8+4*x+2*y+z := by omega

private theorem six_normal_bound (u base : Nat)
    (baseBound : base≤9) (emission : u=6+base) : u≤15 := by omega

private theorem six_lower_bound (u : Nat)
    (emission : u+1=6) : u≤15 := by omega

private theorem six_upper_bound (u : Nat)
    (emission : u=6+10) : u≤16 := by omega

private theorem below_sixteen_contradiction (u : Nat)
    (small : u≤15) (sixteen : u=16) : False := by omega

private theorem six_nonfifteen_bounds (q x y z : Nat)
    (xBit : x≤1) (yBit : y≤1) (zBit : z≤1)
    (balance : q=8+4*x+2*y+z)
    (noAll : x=1 → y=1 → z=1 → False) :
    8≤q ∧ q≤14 ∧ q≠15 := by
  have notFifteen : q≠15 := by
    intro fifteen
    have xOne : x=1 := by omega
    have yOne : y=1 := by omega
    have zOne : z=1 := by omega
    exact noAll xOne yOne zOne
  omega

def SixReturnFifteenExcluded
    (U : Nat → Nat) (L finish : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let x := carry U (L-(finish+1))
  let y := carry T (L-(finish+1))
  let z := carry R (L-(finish+1))
  8≤Q finish ∧ Q finish≤14 ∧ Q finish≠15 ∧
    (x=1 → y=1 → z=1 → False)

def BaseTwoExhaustiveFiniteReturnWithSixExclusion
    (P U : Nat → Nat) (W L k : Nat) : Prop :=
  let Q := nextColumns (nextColumns (nextColumns U L) L) L
  ∃ finish base, (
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
  ) ∧ (Q k=18 → base=6 → SixReturnFifteenExcluded U L finish)

def LowerFourFirstMatchedExitWithBaseTwoSixExclusion
    (P U : Nat → Nat) (W L start : Nat) : Prop :=
  let Q := nextColumns (nextColumns (nextColumns U L) L) L
  ∃ finish, (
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
    BaseTwoExhaustiveFiniteReturnWithSixExclusion P U W L ((finish+1)+1))

theorem same_matched_six_eighteen_return_not_fifteen
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (_hcR : carry (nextColumns (nextColumns U L) L) L=0)

    (state : EighteenMatchedReturnEndpoint P U W L i 6) :
    EighteenMatchedReturnEndpoint P U W L i 6 ∧
      SixReturnFifteenExcluded U L i := by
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
  refine ⟨state,?_⟩
  obtain ⟨room,_baseChoices,matched,_uValue,_frame,xBit,yBit,zBit,
    _tForm,_rSmall,qValue,nextULow,_nextRLow,_atFour,atLarge,_atSeven⟩ := state
  obtain ⟨rBalance,nextTLow⟩ := atLarge (Or.inr (Or.inl rfl))
  change x≤1 at xBit
  change y≤1 at yBit
  change z≤1 at zBit
  change R i+20=4*6+2*x+y at rBalance
  change Q i=2*R i+z at qValue
  change carry U j=1 at nextULow
  change carry T j=1 at nextTLow
  have qBalance : Q i=8+4*x+2*y+z :=
    six_endpoint_q_balance (R i) (Q i) x y z rBalance qValue
  have noAll : x=1 → y=1 → z=1 → False := by
    intro xOne yOne zOne
    have jL : j<L := inside_extended j W L hLW room
    have aBit : a≤1 := row_bit U L (L-(j+1)) hU (Nat.sub_le _ _)
    have bBit : b≤1 := row_bit T L (L-(j+1)) hT (Nat.sub_le _ _)
    have cBit : c≤1 := row_bit R L (L-(j+1)) hR (Nat.sub_le _ _)
    have highU : (U j+a)/10=1 := by
      have step := row_high U L j hU jL
      change x=(U j+a)/10 at step
      exact step.symm.trans xOne
    have highT : (T j+b)/10=1 := by
      have step := row_high T L j hT jL
      change y=(T j+b)/10 at step
      exact step.symm.trans yOne
    have highR : (R j+c)/10=1 := by
      have step := row_high R L j hR jL
      change z=(R j+c)/10 at step
      exact step.symm.trans zOne
    have nextT : T j=(U j+1)%10+(U j+a)%10 := by
      have step := row_ng U L j hU jL hcU
      change T j=(U j+carry U j)%10+(U j+a)%10 at step
      simpa only [nextULow] using step
    have nextR : R j=(T j+1)%10+(T j+b)%10 := by
      have step := row_ng T L j hT jL hcT
      change R j=(T j+carry T j)%10+(T j+b)%10 at step
      simpa only [nextTLow] using step
    have phase := (same_matched_ancestor_phase_step P U W i 6 hP room
      hGrowP hPU (by decide) matched).2
    change (∃ nextBase,nextBase≤9 ∧ Matched P W j nextBase ∧ U j=6+nextBase) ∨
      (LowerMismatch P W j ∧ U j+1=6) ∨
      (UpperMismatch P W j ∧ U j=6+10) at phase
    have uBound : U j≤16 := by
      rcases phase with ⟨base,bounded,_matched,emission⟩ |
        ⟨_lower,emission⟩ | ⟨_upper,emission⟩
      · exact Nat.le_trans (six_normal_bound (U j) base bounded emission) (by decide)
      · exact Nat.le_trans (six_lower_bound (U j) emission) (by decide)
      · exact six_upper_bound (U j) emission
    have forced := high111_at_most_sixteen (U j) (T j) (R j) a b c
      uBound aBit bBit cBit highU highT highR nextT nextR
    have upper : UpperMismatch P W j := by
      rcases phase with ⟨base,bounded,_matched,emission⟩ |
        ⟨_lower,emission⟩ | ⟨upper,_emission⟩
      · exact False.elim (below_sixteen_contradiction (U j)
          (six_normal_bound (U j) base bounded emission) forced.1)
      · exact False.elim (below_sixteen_contradiction (U j)
          (six_lower_bound (U j) emission) forced.1)
      · exact upper
    have aZero : a=0 :=
      same_head_ten_upper_reflected_zero P U W L j
        hP hU hLW hGrowP hPU hP0 room upper
    exact Nat.zero_ne_one (aZero.symm.trans forced.2)
  have bounds := six_nonfifteen_bounds (Q i) x y z xBit yBit zBit qBalance noAll
  exact ⟨bounds.1,bounds.2.1,bounds.2.2,noAll⟩

private theorem existing_exhaustive_six_attachment
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)

    (state : BaseTwoExhaustiveFiniteReturnWithSevenReentry P U W L i) :
    BaseTwoExhaustiveFiniteReturnWithSixExclusion P U W L i := by
  let Q := nextColumns (nextColumns (nextColumns U L) L) L
  obtain ⟨finish,base,parentBody,atSeven⟩ := state
  refine ⟨finish,base,⟨parentBody,atSeven⟩,?_⟩
  intro initialEighteen baseSix
  have tagged := parentBody.2.2.2.2.2.2
  rcases tagged with middle | eighteen
  · exact False.elim (middle_not_eighteen (Q i) middle.1 initialEighteen)
  · have endpoint : EighteenMatchedReturnEndpoint P U W L finish 6 := by
      have current := eighteen.2.2.2
      simpa only [baseSix] using current
    exact (same_matched_six_eighteen_return_not_fifteen P U W L finish
      hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR endpoint).2

theorem same_small_low110_four_six_eleven_base_six_fifteen_exclusion
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : SmallLow110SurvivingEntry P U W L i)  :
    (((((SmallLow110NextSupport P U W L i ∧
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
      LowerFourFirstMatchedExitWithBaseTwoSixExclusion P U W L ((i+1)+1)) := by
  have previous := same_small_low110_four_six_eleven_base_seven_controlled_reentry P U W L i
    hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state
  refine ⟨previous,?_⟩
  intro qFour uSix qEleven
  obtain ⟨finish,parentBody,atBaseTwo⟩ := previous.2 qFour uSix qEleven
  refine ⟨finish,⟨parentBody,atBaseTwo⟩,?_⟩
  intro uTwelve
  exact existing_exhaustive_six_attachment P U W L ((finish+1)+1)
    hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR (atBaseTwo uTwelve)

#check same_matched_six_eighteen_return_not_fifteen
#print axioms same_matched_six_eighteen_return_not_fifteen
#check same_small_low110_four_six_eleven_base_six_fifteen_exclusion
#print axioms same_small_low110_four_six_eleven_base_six_fifteen_exclusion

end P196.Research.OneEightLow111FourBaseSixFifteenExclusion

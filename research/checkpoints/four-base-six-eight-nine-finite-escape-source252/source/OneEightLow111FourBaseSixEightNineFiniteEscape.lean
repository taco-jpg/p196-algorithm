import OneEightLow111FourBaseSixResidualNextSupport

namespace P196.Research.OneEightLow111FourBaseSixEightNineFiniteEscape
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
open P196.Research.OneEightLow111FourBaseSixResidualNextSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED.
   A SAME matched3/6 triple-nine low110 frame with actual reflected00c
   has a finite first non-nine exit. Continuations complement the matched
   base to9 and preserve the actual c. The first exit is after matched3:
   matched1/U4 always remains, while c1 also permits Lower/U2 or matched0/U3.
   The exit column is inside W; no room beyond that column is assumed.
   The original caller17 and its entire251 parent, first witness and later
   witness are retained. Copied row/room/index helpers receive zero new
   mathematical credit. Local compatible rows are not global trajectories. -/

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

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i+1)=(X i+carry X i)/10 := rfl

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

def TripleNinePairAt (P : Nat → Nat) (W i : Nat) : Prop :=
  ∃ base,(base=3 ∨ base=6) ∧ Matched P W i base

def TripleNineLow110Frame
    (P U : Nat → Nat) (W L i c : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  i<W ∧ c≤1 ∧ TripleNinePairAt P W i ∧
    U i=9 ∧ T i=9 ∧ R i=9 ∧
    carry U i=1 ∧ carry T i=1 ∧ carry R i=0 ∧
    carry U (L-(i+1))=0 ∧ carry T (L-(i+1))=0 ∧
    carry R (L-(i+1))=c ∧ Q i+9*c=18

def TripleNineLow110Edge (P : Nat → Nat) (W i : Nat) : Prop :=
  ∃ base nextBase,(base=3 ∨ base=6) ∧ base+nextBase=9 ∧
    Matched P W i base ∧ Matched P W (i+1) nextBase

def TripleNineLow110ExitChoice
    (P U : Nat → Nat) (W L j c : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let d := carry R (L-(j+1))
  ((Matched P W j 1 ∧ U j=4 ∧ T j=9 ∧ R j=9 ∧ Q j+9*c=18 ∧
      a=0 ∧ b=0 ∧ d=c ∧
      carry U (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
     (c=1 ∧ LowerMismatch P W j ∧ U j=2 ∧ T j=6 ∧
      R j=13+b ∧ Q j=6+2*b+d ∧ a=1 ∧
      carry U (j+1)=0 ∧ carry T (j+1)=0 ∧ carry R (j+1)=1) ∨
     (c=1 ∧ Matched P W j 0 ∧ U j=3 ∧
      T j=7+a ∧ R j=15+2*a+b ∧ Q j=10+4*a+2*b+d ∧
      carry U (j+1)=0 ∧ carry T (j+1)=0 ∧ carry R (j+1)=1))

def TripleNineLow110Escape
    (P U : Nat → Nat) (W L i c : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let d := carry R (L-(j+1))
  j<W ∧ Matched P W i 3 ∧ U j≠9 ∧ c≤1 ∧
    carry U j=1 ∧ carry T j=1 ∧ carry R j=0 ∧
    carry U (L-j)=0 ∧ carry T (L-j)=0 ∧ carry R (L-j)=c ∧
    a≤1 ∧ b≤1 ∧ d≤1 ∧
    T j=(U j+1)%10+(U j+a)%10 ∧
    R j=(T j+1)%10+(T j+b)%10 ∧ Q j=R j%10+(R j+d)%10 ∧
    (U j+a)/10=0 ∧ (T j+b)/10=0 ∧ (R j+d)/10=c ∧
    carry U (j+1)=(U j+1)/10 ∧
    carry T (j+1)=(T j+1)/10 ∧ carry R (j+1)=R j/10 ∧
    TripleNineLow110ExitChoice P U W L j c

def TripleNineLow110FirstEscape
    (P U : Nat → Nat) (W L start c : Nat) : Prop :=
  ∃ finish,start≤finish ∧ finish+1<W ∧
    (∀ s,start≤s → s≤finish → TripleNineLow110Frame P U W L s c) ∧
    (∀ s,start≤s → s<finish → TripleNineLow110Edge P W s) ∧
    TripleNineLow110Escape P U W L finish c

def SixReturnEightNineFiniteEscape
    (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let Q := nextColumns (nextColumns (nextColumns U L) L) L
  (Q i=8 → TripleNineLow110FirstEscape P U W L (i+1) 0) ∧
  (Q i=9 → TripleNineLow110FirstEscape P U W L (i+1) 1)

def BaseTwoExhaustiveFiniteReturnWithSixFiniteEscape
    (P U : Nat → Nat) (W L k : Nat) : Prop :=
  let Q := nextColumns (nextColumns (nextColumns U L) L) L
  ∃ finish base, ((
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
    (Q k=18 → base=6 → SixReturnResidualNextSupport P U W L finish)) ∧
    (Q k=18 → base=6 → SixReturnEightNineFiniteEscape P U W L finish)

def LowerFourFirstMatchedExitWithBaseTwoSixFiniteEscape
    (P U : Nat → Nat) (W L start : Nat) : Prop :=
  let Q := nextColumns (nextColumns (nextColumns U L) L) L
  ∃ finish, ((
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
      BaseTwoExhaustiveFiniteReturnWithSixNextSupport P U W L ((finish+1)+1))) ∧
    (U (finish+1)=12 →
      BaseTwoExhaustiveFiniteReturnWithSixFiniteEscape P U W L ((finish+1)+1))

private theorem pair_base_bound (base : Nat)
    (_choices : base=3 ∨ base=6) : base≤9 := by omega

private theorem pair_nonhead (base value bit : Nat)
    (_choices : base=3 ∨ base=6) (_bit : bit≤1)
    (_value : value=base+9*bit) : value≠10 := by omega

private theorem pair_matched_lower (base nextBase u : Nat)
    (_choices : base=3 ∨ base=6) (_emission : u=base+nextBase) :
    2≤u := by omega

private theorem pair_lower_lower (base u : Nat)
    (_choices : base=3 ∨ base=6) (_emission : u+1=base) :
    2≤u := by omega

private theorem pair_upper_lower (base u : Nat)
    (_choices : base=3 ∨ base=6) (_emission : u=base+10) :
    2≤u := by omega

private theorem high_zero_bound (u a : Nat)
    (_high : (u+a)/10=0) : u≤9 := by omega

private theorem pair_nine_numbers (base nextBase u : Nat)
    (_choices : base=3 ∨ base=6) (_emission : u=base+nextBase)
    (_nine : u=9) :
    (nextBase=3 ∨ nextBase=6) ∧ base+nextBase=9 := by omega

private theorem pair_nine_not_lower (base u : Nat)
    (_choices : base=3 ∨ base=6) (_emission : u+1=base)
    (_nine : u=9) : False := by omega

private theorem pair_nine_not_upper (base u : Nat)
    (_choices : base=3 ∨ base=6) (_emission : u=base+10)
    (_nine : u=9) : False := by omega

private theorem pair_small_selected (base nextBase selected u : Nat)
    (_choices : base=3 ∨ base=6) (_selected : selected≤1)
    (_emission : u=base+nextBase) (_value : u=3+selected) :
    base=3 ∧ nextBase=selected := by omega

private theorem pair_small_not_lower (base selected u : Nat)
    (_choices : base=3 ∨ base=6) (_selected : selected≤1)
    (_emission : u+1=base) (_value : u=3+selected) : False := by omega

private theorem pair_small_not_upper (base selected u : Nat)
    (_choices : base=3 ∨ base=6) (_selected : selected≤1)
    (_emission : u=base+10) (_value : u=3+selected) : False := by omega

private theorem pair_two_not_matched (base nextBase u : Nat)
    (_choices : base=3 ∨ base=6) (_emission : u=base+nextBase)
    (_two : u=2) : False := by omega

private theorem pair_two_lower_base (base u : Nat)
    (_choices : base=3 ∨ base=6) (_emission : u+1=base)
    (_two : u=2) : base=3 := by omega

private theorem pair_two_not_upper (base u : Nat)
    (_choices : base=3 ∨ base=6) (_emission : u=base+10)
    (_two : u=2) : False := by omega

private theorem small_not_nine (u : Nat)
    (_value : u=2 ∨ u=3 ∨ u=4) : u≠9 := by omega

private theorem triple_nine_low110_rows
    (u t r q a b d c : Nat)
    (_uLower : 2≤u) (_uUpper : u≤9)
    (_aBit : a≤1) (_bBit : b≤1) (_dBit : d≤1) (_cBit : c≤1)
    (_tRow : t=(u+1)%10+(u+a)%10)
    (_rRow : r=(t+1)%10+(t+b)%10)
    (_qRow : q=r%10+(r+d)%10) :
    (u+a)/10=0 → (t+b)/10=0 → (r+d)/10=c →
    ((u=9 ∧ t=9 ∧ r=9 ∧ a=0 ∧ b=0 ∧ d=c ∧ q+9*c=18 ∧
      (u+1)/10=1 ∧ (t+1)/10=1 ∧ r/10=0) ∨
     (u=4 ∧ t=9 ∧ r=9 ∧ a=0 ∧ b=0 ∧ d=c ∧ q+9*c=18 ∧
      (u+1)/10=0 ∧ (t+1)/10=1 ∧ r/10=0) ∨
     (u=3 ∧ c=1 ∧ t=7+a ∧ r=15+2*a+b ∧ q=10+4*a+2*b+d ∧
      (u+1)/10=0 ∧ (t+1)/10=0 ∧ r/10=1) ∨
     (u=2 ∧ c=1 ∧ t=5+a ∧ r=11+2*a+b ∧ q=2+4*a+2*b+d ∧
      (u+1)/10=0 ∧ (t+1)/10=0 ∧ r/10=1)) := by
  have uAlternatives : u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 ∨ u=7 ∨ u=8 ∨ u=9 := by omega
  have aAlternatives : a=0 ∨ a=1 := by omega
  have bAlternatives : b=0 ∨ b=1 := by omega
  have dAlternatives : d=0 ∨ d=1 := by omega
  have cAlternatives : c=0 ∨ c=1 := by omega
  rcases uAlternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases aAlternatives with rfl | rfl <;>
    rcases bAlternatives with rfl | rfl <;>
    rcases dAlternatives with rfl | rfl <;>
    rcases cAlternatives with rfl | rfl <;>
    subst t r q <;> decide

private theorem pair_nine_phase
    (P : Nat → Nat) (W j base u : Nat)
    (choices : base=3 ∨ base=6)
    (phase :
      (∃ nextBase,nextBase≤9 ∧ Matched P W j nextBase ∧ u=base+nextBase) ∨
      (LowerMismatch P W j ∧ u+1=base) ∨
      (UpperMismatch P W j ∧ u=base+10))
    (nine : u=9) :
    ∃ nextBase,(nextBase=3 ∨ nextBase=6) ∧ base+nextBase=9 ∧
      Matched P W j nextBase := by
  rcases phase with ⟨nextBase,_bound,matched,emission⟩ |
    ⟨_lower,emission⟩ | ⟨_upper,emission⟩
  · have facts := pair_nine_numbers base nextBase u choices emission nine
    exact ⟨nextBase,facts.1,facts.2,matched⟩
  · exact False.elim (pair_nine_not_lower base u choices emission nine)
  · exact False.elim (pair_nine_not_upper base u choices emission nine)

private theorem pair_small_phase
    (P : Nat → Nat) (W j base selected u : Nat)
    (choices : base=3 ∨ base=6) (selectedBound : selected≤1)
    (phase :
      (∃ nextBase,nextBase≤9 ∧ Matched P W j nextBase ∧ u=base+nextBase) ∨
      (LowerMismatch P W j ∧ u+1=base) ∨
      (UpperMismatch P W j ∧ u=base+10))
    (value : u=3+selected) :
    base=3 ∧ Matched P W j selected := by
  rcases phase with ⟨nextBase,_bound,matched,emission⟩ |
    ⟨_lower,emission⟩ | ⟨_upper,emission⟩
  · have facts := pair_small_selected base nextBase selected u
      choices selectedBound emission value
    refine ⟨facts.1,?_⟩
    simpa only [facts.2] using matched
  · exact False.elim (pair_small_not_lower base selected u
      choices selectedBound emission value)
  · exact False.elim (pair_small_not_upper base selected u
      choices selectedBound emission value)

private theorem pair_two_phase
    (P : Nat → Nat) (W j base u : Nat)
    (choices : base=3 ∨ base=6)
    (phase :
      (∃ nextBase,nextBase≤9 ∧ Matched P W j nextBase ∧ u=base+nextBase) ∨
      (LowerMismatch P W j ∧ u+1=base) ∨
      (UpperMismatch P W j ∧ u=base+10))
    (two : u=2) :
    base=3 ∧ LowerMismatch P W j := by
  rcases phase with ⟨nextBase,_bound,_matched,emission⟩ |
    ⟨lower,emission⟩ | ⟨_upper,emission⟩
  · exact False.elim (pair_two_not_matched base nextBase u choices emission two)
  · exact ⟨pair_two_lower_base base u choices emission two,lower⟩
  · exact False.elim (pair_two_not_upper base u choices emission two)

private theorem triple_nine_low110_raw_step
    (P U : Nat → Nat) (W L i c : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : TripleNineLow110Frame P U W L i c) :
    (TripleNineLow110Frame P U W L (i+1) c ∧
      TripleNineLow110Edge P W i) ∨
    TripleNineLow110Escape P U W L i c := by
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let d := carry R (L-(j+1))
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  obtain ⟨inside,cBit,selected,uNine,tNine,rNine,ul,tl,rl,
    uh,th,rh,_qBalance⟩ := state
  obtain ⟨base,bases,matched⟩ := selected
  change T i=9 at tNine
  change R i=9 at rNine
  change carry T i=1 at tl
  change carry R i=0 at rl
  change carry U (L-j)=0 at uh
  change carry T (L-j)=0 at th
  change carry R (L-j)=c at rh
  have pBit := row_bit P W (W-i) hP (Nat.sub_le _ _)
  have pValue : P i=base+9*carry P (W-i) := matched.1
  have notHead := pair_nonhead base (P i) (carry P (W-i)) bases pBit pValue
  have room : j<W := room_after_nonhead P W i hP inside hP0 notHead
  have jL : j<L := inside_extended j W L hLW room
  have aBit : a≤1 := row_bit U L (L-(j+1)) hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L (L-(j+1)) hT (Nat.sub_le _ _)
  have dBit : d≤1 := row_bit R L (L-(j+1)) hR (Nat.sub_le _ _)
  have nextULow : carry U j=1 := by
    simpa only [uNine,ul,Nat.reduceAdd,Nat.reduceDiv] using row_low U i
  have nextTLow : carry T j=1 := by
    simpa only [tNine,tl,Nat.reduceAdd,Nat.reduceDiv] using row_low T i
  have nextRLow : carry R j=0 := by
    simpa only [rNine,rl,Nat.add_zero,Nat.reduceDiv] using row_low R i
  have highU : (U j+a)/10=0 := by
    have step := row_high U L j hU jL
    change carry U (L-j)=(U j+a)/10 at step
    exact step.symm.trans uh
  have highT : (T j+b)/10=0 := by
    have step := row_high T L j hT jL
    change carry T (L-j)=(T j+b)/10 at step
    exact step.symm.trans th
  have highR : (R j+d)/10=c := by
    have step := row_high R L j hR jL
    change carry R (L-j)=(R j+d)/10 at step
    exact step.symm.trans rh
  have nextT : T j=(U j+1)%10+(U j+a)%10 := by
    have step := row_ng U L j hU jL hcU
    change T j=(U j+carry U j)%10+(U j+a)%10 at step
    simpa only [nextULow] using step
  have nextR : R j=(T j+1)%10+(T j+b)%10 := by
    have step := row_ng T L j hT jL hcT
    change R j=(T j+carry T j)%10+(T j+b)%10 at step
    simpa only [nextTLow] using step
  have nextQ : Q j=R j%10+(R j+d)%10 := by
    have step := row_ng R L j hR jL hcR
    change Q j=(R j+carry R j)%10+(R j+d)%10 at step
    simpa only [nextRLow,Nat.add_zero] using step
  have afterULow : carry U (j+1)=(U j+1)/10 := by
    simpa only [nextULow] using row_low U j
  have afterTLow : carry T (j+1)=(T j+1)/10 := by
    simpa only [nextTLow] using row_low T j
  have afterRLow : carry R (j+1)=R j/10 := by
    simpa only [nextRLow,Nat.add_zero] using row_low R j
  have phase := (same_matched_ancestor_phase_step P U W i base
    hP room hGrowP hPU (pair_base_bound base bases) matched).2
  have uLower : 2≤U j := by
    rcases phase with ⟨nextBase,_bound,_matched,emission⟩ |
      ⟨_lower,emission⟩ | ⟨_upper,emission⟩
    · exact pair_matched_lower base nextBase (U j) bases emission
    · exact pair_lower_lower base (U j) bases emission
    · exact pair_upper_lower base (U j) bases emission
  have uUpper := high_zero_bound (U j) a highU
  have rows := triple_nine_low110_rows (U j) (T j) (R j) (Q j) a b d c
    uLower uUpper aBit bBit dBit cBit nextT nextR nextQ highU highT highR
  have assemble : Matched P W i 3 → U j≠9 →
      TripleNineLow110ExitChoice P U W L j c →
      TripleNineLow110Escape P U W L i c := by
    intro atThree notNine choice
    exact ⟨room,atThree,notNine,cBit,nextULow,nextTLow,nextRLow,
      uh,th,rh,aBit,bBit,dBit,nextT,nextR,nextQ,highU,highT,highR,
      afterULow,afterTLow,afterRLow,choice⟩
  rcases rows with nine | four | three | two
  · obtain ⟨uNext,tNext,rNext,aZero,bZero,dSame,qNext,
      _uDiv,_tDiv,_rDiv⟩ := nine
    obtain ⟨nextBase,nextBases,total,nextMatched⟩ :=
      pair_nine_phase P W j base (U j) bases phase uNext
    have nextFrame : TripleNineLow110Frame P U W L j c :=
      ⟨room,cBit,⟨nextBase,nextBases,nextMatched⟩,uNext,tNext,rNext,
        nextULow,nextTLow,nextRLow,aZero,bZero,dSame,qNext⟩
    exact Or.inl ⟨nextFrame,⟨base,nextBase,bases,total,matched,nextMatched⟩⟩
  · obtain ⟨uFour,tNext,rNext,aZero,bZero,dSame,qNext,uDiv,tDiv,rDiv⟩ := four
    have selectedNext := pair_small_phase P W j base 1 (U j)
      bases (Nat.le_refl 1) phase uFour
    have current : Matched P W i 3 := by
      simpa only [selectedNext.1] using matched
    apply Or.inr
    apply assemble current (small_not_nine (U j) (Or.inr (Or.inr uFour)))
    exact Or.inl ⟨selectedNext.2,uFour,tNext,rNext,qNext,aZero,bZero,dSame,
      afterULow.trans uDiv,afterTLow.trans tDiv,afterRLow.trans rDiv⟩
  · obtain ⟨uThree,cOne,tValue,rValue,qValue,uDiv,tDiv,rDiv⟩ := three
    have selectedNext := pair_small_phase P W j base 0 (U j)
      bases (by decide) phase uThree
    have current : Matched P W i 3 := by
      simpa only [selectedNext.1] using matched
    apply Or.inr
    apply assemble current (small_not_nine (U j) (Or.inr (Or.inl uThree)))
    exact Or.inr (Or.inr ⟨cOne,selectedNext.2,uThree,tValue,rValue,qValue,
      afterULow.trans uDiv,afterTLow.trans tDiv,afterRLow.trans rDiv⟩)
  · obtain ⟨uTwo,cOne,tValue,rValue,qValue,uDiv,tDiv,rDiv⟩ := two
    have selectedNext := pair_two_phase P W j base (U j) bases phase uTwo
    have current : Matched P W i 3 := by
      simpa only [selectedNext.1] using matched
    have aOne : a=1 := same_head_ten_lower_reflected_one P U W L j
      hP hU hLW hGrowP hPU hP0 room selectedNext.2
    have tSix : T j=6 := by
      simpa only [aOne,Nat.reduceAdd] using tValue
    have rValue' : R j=13+b := by
      simpa only [aOne,Nat.reduceMul,Nat.reduceAdd] using rValue
    have qValue' : Q j=6+2*b+d := by
      simpa only [aOne,Nat.reduceMul,Nat.reduceAdd] using qValue
    apply Or.inr
    apply assemble current (small_not_nine (U j) (Or.inl uTwo))
    exact Or.inr (Or.inl ⟨cOne,selectedNext.2,uTwo,tSix,rValue',qValue',aOne,
      afterULow.trans uDiv,afterTLow.trans tDiv,afterRLow.trans rDiv⟩)

private theorem zero_fuel_impossible (W start : Nat)
    (_inside : start<W) (_bound : W-start≤0) : False := by omega

private theorem fuel_decrease (W start fuel : Nat)
    (_inside : start<W) (_bound : W-start≤fuel+1) :
    W-(start+1)≤fuel := by omega

private theorem next_le_of_ne (start s : Nat)
    (_afterStart : start≤s) (_different : s≠start) : start+1≤s := by omega

private theorem empty_strict_interval (start s : Nat)
    (_afterStart : start≤s) (_before : s<start) : False := by omega

private theorem frame_q_zero (q : Nat) (_value : q=18) :
    q+9*0=18 := by omega

private theorem frame_q_one (q : Nat) (_value : q=9) :
    q+9*1=18 := by omega

theorem same_triple_nine_low110_has_finite_first_escape
    (P U : Nat → Nat) (W L i c : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : TripleNineLow110Frame P U W L i c) :
    TripleNineLow110FirstEscape P U W L i c := by
  have finite : ∀ fuel start,W-start≤fuel →
      TripleNineLow110Frame P U W L start c →
      TripleNineLow110FirstEscape P U W L start c := by
    intro fuel
    induction fuel with
    | zero =>
      intro start bounded frame
      exact False.elim (zero_fuel_impossible W start frame.1 bounded)
    | succ fuel ih =>
      intro start bounded frame
      have step := triple_nine_low110_raw_step P U W L start c
        hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR frame
      rcases step with ⟨nextFrame,edge⟩ | exit
      · have nextBound := fuel_decrease W start fuel frame.1 bounded
        obtain ⟨finish,afterNext,finishRoom,allFrames,allEdges,atExit⟩ :=
          ih (start+1) nextBound nextFrame
        refine ⟨finish,Nat.le_trans (Nat.le_succ start) afterNext,finishRoom,?_,?_,atExit⟩
        · intro s afterStart beforeFinish
          by_cases same : s=start
          · simpa only [same] using frame
          · exact allFrames s (next_le_of_ne start s afterStart same) beforeFinish
        · intro s afterStart beforeFinish
          by_cases same : s=start
          · simpa only [same] using edge
          · exact allEdges s (next_le_of_ne start s afterStart same) beforeFinish
      · refine ⟨start,Nat.le_refl start,exit.1,?_,?_,exit⟩
        · intro s afterStart beforeFinish
          have same : s=start := Nat.le_antisymm beforeFinish afterStart
          simpa only [same] using frame
        · intro s afterStart beforeFinish
          exact False.elim (empty_strict_interval start s afterStart beforeFinish)
  exact finite (W-i) i (Nat.le_refl (W-i)) state

private theorem supplied_six_support_finite_escape
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : SixReturnResidualNextSupport P U W L i) :
    SixReturnEightNineFiniteEscape P U W L i := by
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  obtain ⟨room,_uLower,_uUpper,_aBit,_bBit,_cBit,ul,tl,rl,
    _tRow,_rRow,_qRow,_highU,_highT,_highR,_lowU,_lowT,_lowR,
    atEight,atNine,_otherRoutes⟩ := state
  refine ⟨?_,?_⟩
  · intro qEight
    obtain ⟨matched,uNine,tNine,rNine,qEighteen,aZero,bZero,dZero,
      _uOut,_tOut,_rOut⟩ := atEight qEight
    have frame : TripleNineLow110Frame P U W L j 0 :=
      ⟨room,by decide,⟨3,Or.inl rfl,matched⟩,uNine,tNine,rNine,
        ul,tl,rl,aZero,bZero,dZero,frame_q_zero (Q j) qEighteen⟩
    exact same_triple_nine_low110_has_finite_first_escape P U W L j 0
      hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR frame
  · intro qNine
    obtain ⟨matched,uNine,tNine,rNine,qNextNine,aZero,bZero,dOne,
      _uOut,_tOut,_rOut⟩ := atNine qNine
    have frame : TripleNineLow110Frame P U W L j 1 :=
      ⟨room,Nat.le_refl 1,⟨3,Or.inl rfl,matched⟩,uNine,tNine,rNine,
        ul,tl,rl,aZero,bZero,dOne,frame_q_one (Q j) qNextNine⟩
    exact same_triple_nine_low110_has_finite_first_escape P U W L j 1
      hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR frame

theorem same_matched_six_eighteen_return_eight_nine_finite_escape
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)

    (state : EighteenMatchedReturnEndpoint P U W L i 6) :
    ((EighteenMatchedReturnEndpoint P U W L i 6 ∧
      SixReturnFifteenExcluded U L i) ∧
      SixReturnResidualNextSupport P U W L i) ∧ SixReturnEightNineFiniteEscape P U W L i := by
  have previous := same_matched_six_eighteen_return_residual_next_support P U W L i
    hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state
  exact ⟨previous,supplied_six_support_finite_escape P U W L i
    hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR previous.2⟩

private theorem existing_exhaustive_six_finite_attachment
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : BaseTwoExhaustiveFiniteReturnWithSixNextSupport P U W L i) :
    BaseTwoExhaustiveFiniteReturnWithSixFiniteEscape P U W L i := by
  obtain ⟨finish,base,parentBody,atSix⟩ := state
  refine ⟨finish,base,⟨parentBody,atSix⟩,?_⟩
  intro initialEighteen baseSix
  exact supplied_six_support_finite_escape P U W L finish
    hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR
    (atSix initialEighteen baseSix)

theorem same_small_low110_four_six_eleven_base_six_eight_nine_finite_escape
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : SmallLow110SurvivingEntry P U W L i)   :
    (((((((SmallLow110NextSupport P U W L i ∧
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
      LowerFourFirstMatchedExitWithBaseTwoSixNextSupport P U W L ((i+1)+1))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L i=4 →
      U (i+1)=6 →
      nextColumns (nextColumns (nextColumns U L) L) L (i+1)=11 →
      LowerFourFirstMatchedExitWithBaseTwoSixFiniteEscape P U W L ((i+1)+1)) := by
  have previous := same_small_low110_four_six_eleven_base_six_residual_next_support P U W L i
    hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state
  refine ⟨previous,?_⟩
  intro qFour uSix qEleven
  obtain ⟨finish,parentBody,atSix⟩ := previous.2 qFour uSix qEleven
  refine ⟨finish,⟨parentBody,atSix⟩,?_⟩
  intro uTwelve
  exact existing_exhaustive_six_finite_attachment P U W L ((finish+1)+1)
    hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR (atSix uTwelve)

#check same_triple_nine_low110_has_finite_first_escape
#print axioms same_triple_nine_low110_has_finite_first_escape
#check same_matched_six_eighteen_return_eight_nine_finite_escape
#print axioms same_matched_six_eighteen_return_eight_nine_finite_escape
#check same_small_low110_four_six_eleven_base_six_eight_nine_finite_escape
#print axioms same_small_low110_four_six_eleven_base_six_eight_nine_finite_escape

end P196.Research.OneEightLow111FourBaseSixEightNineFiniteEscape

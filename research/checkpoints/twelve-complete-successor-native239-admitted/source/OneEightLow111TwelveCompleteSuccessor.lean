import OneEightLow111SmallFourFiniteExit
import OneEightLow111SmallSevenLowerFour
import OneEightLow111TwelveMiddleSuccessor

namespace P196.Research.OneEightLow111TwelveCompleteSuccessor
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111SmallSurvivorSuccessor
open P196.Research.OneEightLow111SmallFourFiniteExit
open P196.Research.OneEightLow111SmallSevenLowerFour
open P196.Research.OneEightLow111TwelveMiddleSuccessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED.
   Complete SAME-original17 Q12 successor support, composing the existing
   U4 finite2/7 exit, U5/U6 middle support, and U7 Lower/U4 endpoint.
   At the U5 maximum Q9 row, the SAME next matched6/U9/T9/R0 low010
   frame also supplies the existing finite3/6 first high exit.
   No canonical future reset, extra room premise, or global conclusion. -/

private theorem twelve_next_four_to_seven
    (P U : Nat → Nat) (W L i : Nat)
    (previous : SmallLow110NextSupport P U W L i)
    (qTwelve : nextColumns (nextColumns (nextColumns U L) L) L i=12) :
    U (i+1)=4 ∨ U (i+1)=5 ∨ U (i+1)=6 ∨ U (i+1)=7 := by
  obtain ⟨base,original,_room,_rows,_q3,_q4,_q5,_q8,q12,_q13,_q14⟩ :=
    previous
  obtain ⟨_inside,_bases,_matched,_currentU,_lowU,_lowT,_lowR,survivors⟩ :=
    original
  change SmallLow110Survivor base
    (nextColumns (nextColumns (nextColumns U L) L) L i) at survivors
  have baseTwo : base=2 := by
    dsimp only [SmallLow110Survivor] at survivors
    omega
  obtain ⟨returnedBase,lower,upper,_matched,emission⟩ := q12 qTwelve
  change U (i+1)=base+returnedBase at emission
  omega

private theorem three_maximum_pair_frame
    (P U : Nat → Nat) (W L i : Nat)
    (maximum : TwelveMiddleMaximum P U W L i 3) :
    SmallPairNineFrame P U W L (i+1) 3 ∧ Matched P W (i+1) 6 := by
  obtain ⟨room,_incomingU,_incomingT,_incomingR,nextT,nextR,nextQ,
    nextQChoices,lowU,lowT,lowR,highU,highT,_outU,_outT,_outR,phase⟩ :=
    maximum
  have matchedSix : Matched P W (i+1) 6 ∧ U (i+1)=9 := by
    rcases phase with normal | upper
    · obtain ⟨returnedBase,_range,emission,matched,nine⟩ := normal
      have six : returnedBase=6 := by omega
      exact ⟨by simpa only [six] using matched,nine⟩
    · have impossible : (3:Nat)=4 := upper.1
      omega
  have inside : i+1<W := by omega
  have reflectedRBit :
      carry (nextColumns (nextColumns U L) L) (L-((i+1)+1))≤1 := by
    rcases nextQChoices with qZero | qOne <;> omega
  refine ⟨?_,matchedSix.1⟩
  refine ⟨inside,Or.inr rfl,?_,matchedSix.2,nextT,nextR,
    lowU,lowT,lowR,highU,highT,nextQ,reflectedRBit⟩
  exact ⟨6,Or.inr (by decide),matchedSix.1⟩

def TwelveFiveMaximumFinite
    (P U : Nat → Nat) (W L i : Nat) : Prop :=
  TwelveMiddleMaximum P U W L i 3 ∧
    Matched P W (i+1) 6 ∧
    SmallPairNineFrame P U W L (i+1) 3 ∧
    SmallPairFirstHighExit P U W L (i+1) 3

def TwelveCompleteSuccessorSupport
    (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  SmallLow110NextSupport P U W L i ∧
    (Q i=12 →
      ((U j=4 ∧ SmallFourFiniteSupport P U W L j 2) ∨
       (U j=5 ∧ TwelveMiddleSupport P U W L j 3 ∧
         (Q j=9 → TwelveFiveMaximumFinite P U W L j)) ∨
       (U j=6 ∧ TwelveMiddleSupport P U W L j 4) ∨
       (U j=7 ∧ SevenLowerFourSupport P U W L j 5)))

theorem same_small_low110_twelve_complete_successor
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : SmallLow110SurvivingEntry P U W L i) :
    TwelveCompleteSuccessorSupport P U W L i := by
  have fourSupport := same_small_low110_four_finite_high_exit
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state
  have middleSupport := same_small_low110_twelve_middle_reduction
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state
  have sevenSupport := same_small_low110_seven_reduction
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state
  refine ⟨fourSupport.1,?_⟩
  intro qTwelve
  change nextColumns (nextColumns (nextColumns U L) L) L i=12 at qTwelve
  have choices := twelve_next_four_to_seven P U W L i fourSupport.1 qTwelve
  rcases choices with four | five | six | seven
  · obtain ⟨small,route,finite⟩ := fourSupport.2 (Or.inr qTwelve) four
    have smallTwo : small=2 := by
      rcases route with wrong | right
      · have wrongQ := wrong.1
        omega
      · exact right.2
    have sameFinite : SmallFourFiniteSupport P U W L (i+1) 2 := by
      simpa only [smallTwo] using finite
    exact Or.inl ⟨four,sameFinite⟩
  · obtain ⟨returnedBase,_baseChoices,support⟩ :=
      middleSupport.2 qTwelve (Or.inl five)
    have selectedValue : U (i+1)=returnedBase+2 := support.1.2.2.2.1
    have baseThree : returnedBase=3 := by omega
    have sameSupport : TwelveMiddleSupport P U W L (i+1) 3 := by
      simpa only [baseThree] using support
    refine Or.inr (Or.inl ⟨five,sameSupport,?_⟩)
    intro qNine
    have supportCopy := sameSupport
    obtain ⟨_entry,_room,_aBit,_bBit,_cBit,_tEquation,_rEquation,
      _qEquation,_incomingU,_incomingT,_incomingR,_lower,_upper,
      _rows,_phase,_threeRange,_fourRange,_minimum,maximumGate⟩ :=
      supportCopy
    have maximumEquality :
        nextColumns (nextColumns (nextColumns U L) L) L (i+1)+15=8*3 := by
      change nextColumns (nextColumns (nextColumns U L) L) L (i+1)=9 at qNine
      omega
    have maximum := maximumGate maximumEquality
    have frame := three_maximum_pair_frame P U W L (i+1) maximum
    have finite := same_small_pair_low010_finite_high_exit
      P U W L ((i+1)+1) 3 hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR
        frame.1
    exact ⟨maximum,frame.2,frame.1,finite⟩
  · obtain ⟨returnedBase,_baseChoices,support⟩ :=
      middleSupport.2 qTwelve (Or.inr six)
    have selectedValue : U (i+1)=returnedBase+2 := support.1.2.2.2.1
    have baseFour : returnedBase=4 := by omega
    have sameSupport : TwelveMiddleSupport P U W L (i+1) 4 := by
      simpa only [baseFour] using support
    exact Or.inr (Or.inr (Or.inl ⟨six,sameSupport⟩))
  · exact Or.inr (Or.inr (Or.inr
      ⟨seven,sevenSupport.2.2 qTwelve seven⟩))

#check same_small_low110_twelve_complete_successor
#print axioms same_small_low110_twelve_complete_successor

end P196.Research.OneEightLow111TwelveCompleteSuccessor

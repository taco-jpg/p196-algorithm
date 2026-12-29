import OneEightLow111Q4FifteenSixFutureFilter
import OneEightLow111FifteenSixPositiveMaxima

namespace P196.Research.OneEightLow111Q4FifteenSixPositiveFilter
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneTenEightSeventeenFullPhase
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111Corridor
open P196.Research.OneEightLow111LowerReturn
open P196.Research.HeadTenTransientPositiveReturn
open P196.Research.HeadTenTransientReflectedCarries
open P196.Research.OneEightLow111OneUpperEntry
open P196.Research.OneEightLow111OneFourOddReturn
open P196.Research.OneEightLow111OneFourReturnReduction
open P196.Research.OneEightLow111OneFourNineContinuation
open P196.Research.OneEightLow111Q4FifteenSevenExclusion
open P196.Research.OneEightLow111FifteenNineRepeatLower
open P196.Research.OneEightLow111FifteenFourteenBoundedReturn
open P196.Research.OneEightLow111Q4FifteenNextReturnReduction
open P196.Research.OneEightLow111FifteenFifteenSmallReturn
open P196.Research.OneEightLow111Q4FifteenHighReturnReduction
open P196.Research.OneEightLow111FifteenEighteenExclusion
open P196.Research.OneEightLow111Q4FifteenEighteenExclusion
open P196.Research.OneEightLow111FifteenSixteenFirstReturn
open P196.Research.OneEightLow111Q4FifteenRemainingHighReturn
open P196.Research.OneEightLow111FifteenTenExclusion
open P196.Research.OneEightLow111Q4FifteenOuterRestriction
open P196.Research.OneEightLow111FifteenSixReduction
open P196.Research.OneEightLow111Q4FifteenCurrentSixReturn
open P196.Research.SixElevenFutureSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED. The complete original26 result and its SAME
   selected finish/base/run remain. The actual future row excludes eight
   following Q values and narrows the matched-base1/2 alternatives.
   Physical high exits and triple-nine are retained; no corridor closure. -/

open P196.Research.OneEightLow111Q4FifteenSixFutureFilter
open P196.Research.OneEightLow111FifteenSixPositiveMaxima

def FifteenSixPositiveFutureFilter (U : Nat → Nat) (L i : Nat) : Prop :=
  let Q := nextColumns (nextColumns (nextColumns U L) L) L
  let j := i+1
  FifteenSixFutureFilter U L i ∧
    (U j=7 → Q j=3 ∨ Q j=4 ∨ Q j=5 ∨ Q j=8) ∧
    (U j=8 → Q j=12 ∨ Q j=13 ∨ Q j=14)

def Q4FifteenSixPositiveFirstReturn (P U : Nat → Nat) (W L k : Nat) : Prop :=
  ∃ finish base, ((k≤finish ∧ finish+1<W ∧
    1≤base ∧ base≤9 ∧ (base=5 ∨ base=7 ∨ base=9) ∧
    Matched P W (finish+1) base ∧ U (finish+1)+1=base ∧
    (∀ s, k≤s → s≤finish → UpperHighTRQFrame P U W L s) ∧
    Q4ReturnProfiles P U W L k finish base ∧
    (base=9 → Q4NineNextPorts P U W L finish) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)≠7) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      ((nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=9 →
        FifteenNineRepeatedFrame P U W L (finish+3) ∧ finish+4<W ∧
          LowerMismatch P W (finish+4) ∧ U (finish+4)=8 ∧
          LowerHeadTenReturn P U W (finish+4)) ∧
       (nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=14 →
        FifteenFourteenBoundedReturn P U W L (finish+2)))) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=15 →
      FifteenFifteenSmallReturn P U W L (finish+2)) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)≠18) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+3)=16 →
      FifteenSixteenFirstReturn P U W L (finish+2)) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)≠10) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=6 →
      FifteenSixSuccessorReduction P U W L (finish+2))) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=6 →
      FifteenSixFutureFilter U L (finish+2))) ∧
    (base=9 → U (finish+2)=15 →
      nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=6 →
      FifteenSixPositiveFutureFilter U L (finish+2))

theorem same_low111_one_q_four_fifteen_six_positive_filter
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hB : Admissible (L+1)
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) L=1)
    (hcB : carry
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)=0)
    (hcC : carry
      (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns
        (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1) j≤9)
    (hFuture : FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L i)
    (hExit : OneEightLow111ExitPorts P U W L i)
    (hOne : U (i+1)=1)
    (hHigh : carry U (L-(i+2))=1) :
    (((((((((((nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      UpperHighTRQFirstReturn P U W L (i+2)) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      Q4RefinedFirstReturn P U W L (i+2))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      Q4NineContinuedFirstReturn P U W L (i+2))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      Q4FifteenSevenExcludedFirstReturn P U W L (i+2))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      Q4FifteenReducedFirstReturn P U W L (i+2))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      Q4FifteenHighReducedFirstReturn P U W L (i+2))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      Q4FifteenNoEighteenFirstReturn P U W L (i+2))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      Q4FifteenRemainingHighFirstReturn P U W L (i+2))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      Q4FifteenCurrentRestrictedFirstReturn P U W L (i+2))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      Q4FifteenCurrentSixFirstReturn P U W L (i+2))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      Q4FifteenSixFutureFirstReturn P U W L (i+2))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      Q4FifteenSixPositiveFirstReturn P U W L (i+2)) := by
  have previous := same_low111_one_q_four_fifteen_six_future_filter
    P U W L i hP hU hT hR hQ hB hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC
    hsmall hFuture hExit hOne hHigh
  refine ⟨previous,?_⟩
  intro qFour
  obtain ⟨finish,base,data⟩ := previous.2 qFour
  refine ⟨finish,base,data,?_⟩
  intro nine uFifteen qSix
  have filtered := data.2 nine uFifteen qSix
  have retained := data.1
  obtain ⟨_after,_room,_positive,_bounded,_bases,_matched,_emission,_run,
    _profiles,ports,_notSeven,_previousReturns,_fifteenReturn,_notEighteen,
    _sixteenReturn,_notTen,_sixReduction⟩ := retained
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let n := finish+1
  let m := n+1
  have indexM : m=finish+2 := by omega
  rw [← indexM] at uFifteen qSix filtered
  change Q m=6 at qSix
  obtain ⟨nextBase,_baseBound,nextMatched,nextRoom,nextEmission,uLow,tLow,rLow,
    _qLow,_bLow,_tEmission,_rEmission,_qEmission,_bEmission,_qBack,_noBad,
    _branches⟩ := ports nine
  change Matched P W m nextBase at nextMatched
  change m+1<W at nextRoom
  change U m=9+nextBase at nextEmission
  change carry U m=0 at uLow
  change carry T m=1 at tLow
  change carry R m=1 at rLow
  have baseSix : nextBase=6 := by omega
  have inlet : FifteenLow011SixEntry P U W L m := by
    refine ⟨by omega,?_,uFifteen,uLow,tLow,rLow⟩
    simpa only [baseSix] using nextMatched
  have excluded := same_matched_six_fifteen_current_six_excludes_positive_maxima
    P U W L m hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR inlet qSix
  have narrowed : FifteenSixPositiveFutureFilter U L m := by
    refine ⟨filtered,?_,?_⟩
    · intro seven
      have choices := filtered.2.1 seven
      have notNine := excluded.2.1 seven
      rcases choices with three | four | five | eight | nineValue
      · exact Or.inl three
      · exact Or.inr (Or.inl four)
      · exact Or.inr (Or.inr (Or.inl five))
      · exact Or.inr (Or.inr (Or.inr eight))
      · exact False.elim (notNine nineValue)
    · intro eight
      have choices := filtered.2.2 eight
      have notSeventeen := excluded.2.2 eight
      rcases choices with twelve | thirteen | fourteen | seventeen
      · exact Or.inl twelve
      · exact Or.inr (Or.inl thirteen)
      · exact Or.inr (Or.inr fourteen)
      · exact False.elim (notSeventeen seventeen)
  simpa only [indexM] using narrowed

#check same_low111_one_q_four_fifteen_six_positive_filter
#print axioms same_low111_one_q_four_fifteen_six_positive_filter

end P196.Research.OneEightLow111Q4FifteenSixPositiveFilter

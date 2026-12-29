import OneEightLow111Q4FifteenOuterRestriction
import OneEightLow111FifteenSixReduction

namespace P196.Research.OneEightLow111Q4FifteenCurrentSixReturn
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
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED. The complete original26 parent, SAME selected
   finish/base/run and all old guarded conclusions remain. The new current-Q6
   implication has no added current-Q9 premise. The exact triple-nine alternative
   is a physical normal form, not a canonical FutureBoundary return. -/

def Q4FifteenCurrentSixFirstReturn (P U : Nat → Nat) (W L k : Nat) : Prop :=
  ∃ finish base, k≤finish ∧ finish+1<W ∧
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
      FifteenSixSuccessorReduction P U W L (finish+2))

theorem same_low111_one_q_four_fifteen_current_six_return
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
    (((((((((nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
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
      Q4FifteenCurrentSixFirstReturn P U W L (i+2)) := by
  have previous := same_low111_one_q_four_fifteen_current_not_ten
    P U W L i hP hU hT hR hQ hB hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC
    hsmall hFuture hExit hOne hHigh
  refine ⟨previous,?_⟩
  intro qFour
  obtain ⟨finish,base,after,room,positive,bounded,bases,matched,emission,run,
    profiles,ports,notSeven,previousReturns,fifteenReturn,notEighteen,sixteenReturn,notTen⟩ :=
      previous.2 qFour
  refine ⟨finish,base,after,room,positive,bounded,bases,matched,emission,run,
    profiles,ports,notSeven,previousReturns,fifteenReturn,notEighteen,sixteenReturn,notTen,?_⟩
  intro nine uFifteen qSix
  let n := finish+1
  let m := n+1
  have indexM : m=finish+2 := by omega
  rw [← indexM] at uFifteen qSix
  obtain ⟨nextBase,_bound,nextMatched,nextRoom,nextEmission,ul,tl,rl,_ql,_bl,
    _tEmission,_rEmission,_qEmission,_bEmission,_qBack,_noBad,_branches⟩ := ports nine
  change Matched P W m nextBase at nextMatched
  change U m=9+nextBase at nextEmission
  change m+1<W at nextRoom
  change carry U m=0 at ul
  change carry (nextColumns U L) m=1 at tl
  change carry (nextColumns (nextColumns U L) L) m=1 at rl
  have baseSix : nextBase=6 := by omega
  have matchedSix : Matched P W m 6 := by
    simpa only [baseSix] using nextMatched
  have entry : FifteenLow011SixEntry P U W L m :=
    ⟨by omega,matchedSix,uFifteen,ul,tl,rl⟩
  have reduction := same_matched_six_fifteen_current_six_reduction
    P U W L m hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR entry qSix
  simpa only [indexM] using reduction

#check same_low111_one_q_four_fifteen_current_six_return
#print axioms same_low111_one_q_four_fifteen_current_six_return

end P196.Research.OneEightLow111Q4FifteenCurrentSixReturn

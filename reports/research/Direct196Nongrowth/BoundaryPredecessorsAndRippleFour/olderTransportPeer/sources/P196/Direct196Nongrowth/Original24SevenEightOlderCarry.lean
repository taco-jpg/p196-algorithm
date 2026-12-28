import P196.Direct196Nongrowth.Original24SevenEightCorrelations
import P196.Direct196Nongrowth.GrowingFiveNineFollowingCarry

/-! SOURCE_ONLY_UNCOMPILED.
Retain the full existing correlated Original24 history and all r7/r8 rows.
Only the F4=9 arm gains its SAME older F reflected carries. This does not
identify those carries with the current U reflected carry at index5. -/
namespace P196.Direct196Nongrowth.Original24SevenEightOlderCarry
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
open Audit295.Original24GlobalInterface
open P196.Direct196Nongrowth.Original24SevenEightCorrelations
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem original24_seven_eight_older_following_carry
    (tau : Nat) (q : Original24Inputs tau) (hLower : 7 ≤ q.r) :
    (CorrelatedOriginal24History q ∧ SevenEightCorrelation q) ∧
    (columnSum q.f q.U 4 = 9 →
      carry (columnSum q.f q.U) 4 = 0 ∧
      carry (columnSum q.f q.U) 5 = 0 ∧
      carry (columnSum q.f q.U) (q.U - 3) = 0 ∧
      carry (columnSum q.f q.U) (q.U - 4) = q.r - 7 ∧
      carry (columnSum q.f q.U) (q.U - 5) = q.r - 7) := by
  have hParent := original24_seven_eight_correlations tau q hLower
  have hHistory : CorrelatedOriginal24History q := hParent.1
  have hA : wordPrefix (columnSum q.a q.V) 5 = [9,16,11,9,q.r+7] :=
    hHistory.1.1.2.1
  have hU : 6 ≤ q.U := hHistory.1.1.2.2.1
  have hGrow : carry (columnSum q.f q.U) q.U = 1 :=
    hHistory.1.1.2.2.2.2.1
  have hV : 5 ≤ q.V := hHistory.1.1.1.1
  have hThree : columnSum q.f q.U 3 = 5 := hHistory.2.2.2.1
  have hA4 : columnSum q.a q.V 4 = q.r + 7 := by
    have h := congrArg (fun w : List Nat => w.getD 4 0) hA
    change columnSum q.a q.V 4 = q.r + 7 at h
    exact h
  have hTime : 3 ≤ tau := by
    by_cases ht : 3 ≤ tau
    · exact ht
    · have hIndices : tau - 3 = tau - 2 := by omega
      have hSameA : Canonical (orbit 196 (tau - 3)) q.a q.V := by
        rw [hIndices]
        exact q.ha
      have hEqual :=
        (DecimalPrefixObstruction.canonical_columns_agree
          (orbit 196 (tau - 3)) q.f q.a q.U q.V q.hf hSameA).1
      have hGrowthWidth : q.V = q.U + 1 := hHistory.1.1.2.2.2.2.2.1
      omega
  have hShift : tau - 3 + 1 = tau - 2 := by omega
  have hStep : step (orbit 196 (tau - 3)) = orbit 196 (tau - 2) := by
    change orbit 196 (tau - 3 + 1) = orbit 196 (tau - 2)
    rw [hShift]
  have hAstep : Canonical (step (orbit 196 (tau - 3))) q.a q.V := by
    rw [hStep]
    exact q.ha
  obtain ⟨aNext, hCanNext, hRep⟩ :=
    representation_next (orbit 196 (tau - 3)) q.f (columnSum q.f q.U)
      q.U q.hf (fun _ _ => rfl)
  obtain ⟨hWidth, hColumns⟩ :=
    DecimalPrefixObstruction.canonical_columns_agree
      (step (orbit 196 (tau - 3))) aNext q.a
      (nextWidth (columnSum q.f q.U) q.U) q.V hCanNext hAstep
  have hNext : nextColumns (columnSum q.f q.U) q.U 4 = q.r + 7 :=
    (hRep 4 (by omega)).symm.trans ((hColumns 4 (by omega)).trans hA4)
  refine ⟨hParent, ?_⟩
  intro hFour
  have hNew :=
    GrowingFiveNineFollowingCarry.growing_five_nine_following_carry
      (columnSum q.f q.U) q.U q.r
      (NormalizationBridge.canonical_admissible (orbit 196 (tau - 3)) q.f q.U q.hf)
      (by omega) hGrow hThree hFour hNext
  exact hNew.2.2

#print axioms original24_seven_eight_older_following_carry
end P196.Direct196Nongrowth.Original24SevenEightOlderCarry

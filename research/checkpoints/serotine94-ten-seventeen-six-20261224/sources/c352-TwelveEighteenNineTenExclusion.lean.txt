import P196.Actual196TwoFourteenOuterBoundary

/-!
SOURCE_ONLY_NOT_RUN.
Exclude the actual [12,18,9,10] arm using two SAME consecutive predecessors.
The accepted CP152 actual_three_four_high_impossible theorem is reused directly.
The complete inverse tables below are new obligations, not a native acceptance claim.
No new age, mode, clock, or eventual-periodicity hypothesis is added.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection

namespace Direct196Nongrowth.TwelveEighteenNineTenExclusion

private theorem first_inverse :
    SevenColumn.prefixPredecessors [12,18,9,10] = [[6,9,4,15]] := by
  decide

private theorem second_inverse :
    SevenColumn.prefixPredecessors [6,9,4,15] = [[3,4,12,7]] := by
  decide

theorem actual_twelve_eighteen_nine_ten_impossible
    (t L : Nat) (d : Nat → Nat)
    (seven : 7 ≤ L) (canonical : Canonical (orbit 196 t) d L)
    (front : wordPrefix (columnSum d L) 4 = [12,18,9,10]) : False := by
  have age := Actual196FourteenSourceNineReturnSlice.actual_width_five_three
    t L d (by omega) canonical
  obtain ⟨e,K,canE,widthE,columnsE⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d (by omega) canonical
  let q := columnSum e K
  have admissibleQ : Admissible K q := canonical_admissible _ _ _ canE
  change nextWidth q K = L at widthE
  have widthMaxQ : nextWidth q K ≤ K + 1 := by
    unfold nextWidth
    split <;> omega
  have sixK : 6 ≤ K := by omega
  have imageQ : wordPrefix (nextColumns q K) 4 = [12,18,9,10] :=
    (Actual196FourteenSourceNineReturnSlice.image_four q K L d
      (by omega) columnsE).trans front
  have memberQ := actual_mem_prefixPredecessors q K 4 admissibleQ
    (by decide) (by omega)
  rw [imageQ, first_inverse] at memberQ
  have frontQ : wordPrefix q 4 = [6,9,4,15] := by
    simpa only [List.mem_singleton] using memberQ
  obtain ⟨f,M,canF,widthF,columnsF⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns (t - 1) K e (by omega) canE
  let r := columnSum f M
  have admissibleR : Admissible M r := canonical_admissible _ _ _ canF
  change nextWidth r M = K at widthF
  have widthMaxR : nextWidth r M ≤ M + 1 := by
    unfold nextWidth
    split <;> omega
  have fiveM : 5 ≤ M := by omega
  have imageR : wordPrefix (nextColumns r M) 4 = [6,9,4,15] :=
    (Actual196FourteenSourceNineReturnSlice.image_four r M K e
      (by omega) columnsF).trans frontQ
  have memberR := actual_mem_prefixPredecessors r M 4 admissibleR
    (by decide) (by omega)
  rw [imageR, second_inverse] at memberR
  have frontR : wordPrefix r 4 = [3,4,12,7] := by
    simpa only [List.mem_singleton] using memberR
  exact Actual196TwoFourteenOuterAncestry.actual_three_four_high_impossible
    ((t - 1) - 1) M 12 f fiveM (by decide) canF
    (Actual196FourteenSourceNineReturnSlice.first_three_of_four r 3 4 12 7 frontR)

end Direct196Nongrowth.TwelveEighteenNineTenExclusion

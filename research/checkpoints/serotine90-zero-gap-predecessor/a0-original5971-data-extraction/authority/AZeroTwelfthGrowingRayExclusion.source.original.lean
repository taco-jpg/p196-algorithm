import P196.Direct196Overflow.AZeroTwelfthIncomingActual
import P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay

/-!
Exclude only the growing [13,5,9] arm of the retained actual twelfth row.
The existing generic finite-nine-ray theorem is applied without strengthening
the actual-row assumptions. The original TwelfthFront remains in the result.
SOURCE ONLY: no native execution of this new consumer has occurred.
-/
namespace Direct196Overflow.AZeroTwelfthGrowingRayExclusion
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open OverflowCarryNormalization
open Direct196Nongrowth.KOneEighteenPredecessor
open Direct196Overflow.AZeroTenthLateAncestry
open Direct196Overflow.AZeroTwelfthIncomingActual
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem twelfth_front_nongrowing
    (s J : Nat) (v p r z u a b : Nat → Nat) (U V W : Nat)
    (hT : TwelfthFront s J v p r z u a b U V W) :
    TwelfthFront s J v p r z u a b U V W ∧
      carry (columnSum b W) W = 0 ∧ W = V := by
  rcases hT.twelfth_modes with hNo | hGrow | hOther
  · exact ⟨hT,hNo.2.1,hNo.2.2.1⟩
  · obtain ⟨hA1,hG,hWidth,_hDigits,hB0,_hB1,hB2,
      _hLow1,_hLow2,hLow3,_hBack1,hBack2,hBack3⟩ := hGrow
    have hW : 4 ≤ W := by
      have hMin := hT.twelfth_min_width
      by_cases hEnough : 4 ≤ W
      · exact hEnough
      · have hIndex : W - 1 - 0 = 2 := by omega
        have hSym := columnSum_symmetric b W 0 (by omega)
        rw [hIndex] at hSym
        omega
    have hBAd : Admissible W (columnSum b W) :=
      NormalizationBridge.canonical_admissible
        (orbit 196 (s - 6)) b W hT.twelfth
    have hAAdV : Admissible V (columnSum a V) :=
      NormalizationBridge.canonical_admissible
        (orbit 196 (s - 5)) a V hT.eleventh.eleventh
    have hAAd : Admissible (W + 1) (columnSum a V) := by
      rw [hWidth]
      exact hAAdV
    have hAHigh3 : carry (columnSum a V) (V - 3) = 1 := by
      rcases hT.eleventh.eleventh_alternatives with hNine | hFourteen
      · exact hNine.2.2
      · have hA14 := hFourteen.1
        omega
    have hBackA3 : backCarry (columnSum a V) (W + 1) 3 = 1 := by
      change carry (columnSum a V) (W + 1 - 3) = 1
      rw [hWidth]
      exact hAHigh3
    have hBalance := next_column_overflow_interior (columnSum b W) W 3
      (by decide) (by omega) (columnSum_symmetric b W) hG
    have hIndex : W - 3 + 1 = W - 2 := by omega
    rw [hT.twelfth_columns 3 (by omega)] at hBalance
    simp only [Nat.reduceAdd,Nat.reduceSub,hIndex,hB2,hLow3,hBack2,hBack3]
      at hBalance
    have hColumn := column_equation (columnSum b W) 3
    simp only [Nat.reduceAdd,hLow3] at hColumn
    have hOutput := output_bounded (columnSum b W) 3
    have hEqual : columnSum a V 3 = output (columnSum b W) 3 := by
      omega
    have hBackColumn := back_column_equation (columnSum a V) (W + 1) 3
      hAAd.2.2.2.1 (by omega)
    have hNextBit := backCarry_bounded (columnSum a V) (W + 1) 4
      hAAd.2.2.1
    simp only [Nat.reduceAdd,hBackA3] at hBackColumn
    have hANine : columnSum a V 3 = 9 := by omega
    have hBound := hBAd.2.2.1 3 (by omega)
    have hBNine : columnSum b W 3 = 9 := by omega
    have hMap : ∀ i, i < W →
        nextColumns (columnSum b W) W i = columnSum a V i := by
      intro i hi
      exact hT.twelfth_columns i (by omega)
    have hBackB3 : backCarry (columnSum b W) W 3 = 1 := hBack3
    exact False.elim
      (P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay.growing_matched_nine_ray_impossible
        (columnSum b W) (columnSum a V) W 3 hBAd hAAd hG hMap
        (by omega) hBNine hANine hLow3 hBackB3 hBackA3)
  · exact ⟨hT,hOther.2.1,hOther.2.2.1⟩

theorem actual_nongrowing_twelfth_from_eleventh
    (s J : Nat) (v p r z u a : Nat → Nat) (U V : Nat)
    (hs : 6 ≤ s) (hE : EleventhFront s J v p r z u a U V) :
    ∃ (b : Nat → Nat) (W : Nat),
      TwelfthFront s J v p r z u a b U V W ∧
        carry (columnSum b W) W = 0 ∧ W = V := by
  obtain ⟨b,W,hT⟩ :=
    actual_twelfth_from_eleventh s J v p r z u a U V hs hE
  exact ⟨b,W,twelfth_front_nongrowing s J v p r z u a b U V W hT⟩

#print axioms twelfth_front_nongrowing
#print axioms actual_nongrowing_twelfth_from_eleventh
end Direct196Overflow.AZeroTwelfthGrowingRayExclusion

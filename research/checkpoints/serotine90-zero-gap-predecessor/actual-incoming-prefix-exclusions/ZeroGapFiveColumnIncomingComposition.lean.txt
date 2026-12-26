import P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes
import P196.Actual196NongrowthAdjacency.ZeroGapTenFiveZeroTwoIncomingNongrowth
import P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth

/-!
SOURCE_ONLY_NATIVE_PENDING.
Complete clock split for two incoming-prefix restrictions.
Every join is the actual nextColumns of the supplied admissible predecessor.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapFiveColumnIncomingComposition

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes
open P196.Actual196NongrowthAdjacency.ZeroGapTenFiveZeroTwoIncomingNongrowth
open P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth

set_option autoImplicit false
set_option Elab.async false

theorem all_clock_five_two_ten_four_zero_impossible
    (v : Nat → Nat) (V : Nat)
    (hv : Admissible V v) (hW : 5 ≤ nextWidth v V)
    (h0 : nextColumns v V 0 = 5)
    (h1 : nextColumns v V 1 = 2)
    (h2 : nextColumns v V 2 = 10)
    (h3 : nextColumns v V 3 = 4)
    (h4 : nextColumns v V 4 = 0) : False := by
  have hb := carry_bounded v V hv.2.2.1 V (Nat.le_refl V)
  have hc : carry v V = 0 ∨ carry v V = 1 := by omega
  rcases hc with hNG | hG
  · have hV : 5 ≤ V := by
      simpa only [nextWidth, hNG, if_pos] using hW
    exact nongrowing_five_two_ten_four_zero_impossible
      v V hv hV hNG h0 h1 h2 h3 h4
  · have hV : 2 ≤ V := by
      have h : 5 ≤ V + 1 := by
        simpa only [nextWidth, hG, Nat.one_ne_zero, if_false] using hW
      omega
    exact growing_five_two_impossible v V hv hV hG h0 h1

theorem ten_five_zero_nine_zero_forces_five_two_ten_four_zero
    (v : Nat → Nat) (V : Nat)
    (hv : Admissible V v) (hW : 5 ≤ nextWidth v V)
    (h0 : nextColumns v V 0 = 10)
    (h1 : nextColumns v V 1 = 5)
    (h2 : nextColumns v V 2 = 0)
    (h3 : nextColumns v V 3 = 9)
    (h4 : nextColumns v V 4 = 0) :
    carry v V = 0 ∧ 5 ≤ V ∧
      v 0 = 5 ∧ v 1 = 2 ∧ v 2 = 10 ∧ v 3 = 4 ∧ v 4 = 0 := by
  have hb := carry_bounded v V hv.2.2.1 V (Nat.le_refl V)
  have hc : carry v V = 0 ∨ carry v V = 1 := by omega
  rcases hc with hNG | hG
  · have hV : 5 ≤ V := by
      simpa only [nextWidth, hNG, if_pos] using hW
    exact ⟨hNG, hV,
      nongrowing_ten_five_zero_nine_zero_forces_five_two_ten_four_zero
        v V hv hV hNG h0 h1 h2 h3 h4⟩
  · have hV : 3 ≤ V := by
      have h : 5 ≤ V + 1 := by
        simpa only [nextWidth, hG, Nat.one_ne_zero, if_false] using hW
      omega
    exact False.elim
      (growing_ten_five_zero_impossible v V hv hV hG h0 h1 h2)

#print axioms all_clock_five_two_ten_four_zero_impossible
#print axioms ten_five_zero_nine_zero_forces_five_two_ten_four_zero

end P196.Actual196NongrowthAdjacency.ZeroGapFiveColumnIncomingComposition

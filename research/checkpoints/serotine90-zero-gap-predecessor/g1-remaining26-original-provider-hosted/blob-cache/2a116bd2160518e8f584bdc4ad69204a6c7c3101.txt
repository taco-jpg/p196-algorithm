import P196.Direct196Nongrowth.Earlier000OneSixFourIncoming
import P196.Direct196Nongrowth.Earlier000OneSixFourActual196

/-!
SOURCE_ONLY_UNCOMPILED.
A physical predecessor of the folded prefix[1,6,4] forces the fourth
output coefficient to be at least9. This uses the SAME source row.
The canonical corollary reuses the complete two-parent theorem.
No additional tail, center, age-of-occurrence or modular premise is added.
-/
namespace P196.Direct196Nongrowth.Earlier000OneSixFourFourth

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000OneSixFourIncoming
open P196.Direct196Nongrowth.Earlier000OneSixFourActual196

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

private theorem width_four (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (h0 : q 0 = 10) (h2 : q 2 = 9) : 4 ≤ L := by
  by_cases hFour : 4 ≤ L
  · exact hFour
  · have hEq : L = 3 := by omega
    have hSym : q 0 = q 2 := by
      simpa only [hEq] using ha.2.2.2.1 0 ha.1
    omega

private theorem two_lt (L : Nat) (hL : 4 ≤ L) : 2 < L := by omega
private theorem three_lt (L : Nat) (hL : 4 ≤ L) : 3 < L := by omega
private theorem two_sub (L : Nat) : L - 1 - 2 = L - 3 := by omega
private theorem next_five (L W : Nat) (hL : 4 ≤ L) (hW : W = L + 1) :
    5 ≤ W := by omega
private theorem right_nine (a b : Nat) (h : b = a + 9) :
    9 ≤ b := by omega

theorem one_six_four_fourth_lower_bound
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 3 ≤ L)
    (h0 : nextColumns q L 0 = 1)
    (h1 : nextColumns q L 1 = 6)
    (h2 : nextColumns q L 2 = 4) :
    4 ≤ L ∧ 5 ≤ nextWidth q L ∧ 9 ≤ nextColumns q L 3 := by
  have hPhysical := one_six_four_predecessor q L ha hL h0 h1 h2
  obtain ⟨hc, hWidth, hQ0, hQ1, hQ2, hC1, hC2, hC3,
    hB1, hB2, hB3⟩ := hPhysical
  have hL4 : 4 ≤ L := width_four q L ha hL hQ0 hQ2
  have hDelay := folded_delay_update q L 2 (two_lt L hL4) ha.2.2.2.1
  have hDelayed : extended q L (L - 3) = 9 := by
    simpa only [Nat.reduceAdd, two_sub L, hQ2, hB3, Nat.add_zero]
      using hDelay
  have hEmission := folded_emission_overflow q L 3 (three_lt L hL4) hc
  have hFourth : nextColumns q L 3 = (q 3 + carry q 3) % 10 + 9 := by
    simpa only [hDelayed] using hEmission
  exact ⟨hL4, next_five L (nextWidth q L) hL4 hWidth,
    right_nine ((q 3 + carry q 3) % 10) (nextColumns q L 3) hFourth⟩

theorem actual196_one_six_four_fourth_lower_bound
    (t L : Nat) (p : Nat → Nat)
    (ht : 2 ≤ t)
    (hp : Canonical (orbit 196 t) p L)
    (hL : 3 ≤ L)
    (h0 : columnSum p L 0 = 1)
    (h1 : columnSum p L 1 = 6)
    (h2 : columnSum p L 2 = 4) :
    5 ≤ L ∧ 9 ≤ columnSum p L 3 := by
  obtain ⟨d, K, e, J, hd, he, hK, hJ, hLK, hKJ, hMapQ, hMapS,
    hWidthTwo, hMapTwo, hPhysicalQ, hPhysicalS⟩ :=
      actual196_one_six_four_two_predecessors t L p ht hp hL h0 h1 h2
  have hq : Admissible K (columnSum d K) :=
    NormalizationBridge.canonical_admissible _ _ _ hd
  have hi0 : 0 < L := Nat.lt_of_lt_of_le (by decide : 0 < 3) hL
  have hi1 : 1 < L := Nat.lt_of_lt_of_le (by decide : 1 < 3) hL
  have hi2 : 2 < L := Nat.lt_of_lt_of_le (by decide : 2 < 3) hL
  have hBound := one_six_four_fourth_lower_bound (columnSum d K) K hq hK
    ((hMapQ 0 hi0).trans h0) ((hMapQ 1 hi1).trans h1)
    ((hMapQ 2 hi2).trans h2)
  have hNext : nextWidth (columnSum d K) K = L :=
    hPhysicalQ.2.1.trans hLK.symm
  have hL5 : 5 ≤ L := by
    simpa only [hNext] using hBound.2.1
  have hi3 : 3 < L := Nat.lt_of_lt_of_le (by decide : 3 < 5) hL5
  have hFourth : 9 ≤ columnSum p L 3 := by
    rw [← hMapQ 3 hi3]
    exact hBound.2.2
  exact ⟨hL5, hFourth⟩

#print axioms one_six_four_fourth_lower_bound
#print axioms actual196_one_six_four_fourth_lower_bound

end P196.Direct196Nongrowth.Earlier000OneSixFourFourth

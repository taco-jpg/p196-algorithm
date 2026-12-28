import P196.Foundations.LychrelDigitSums

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedVariables true

open DecimalDigits Lychrel196

namespace P196.Actual196NongrowthAdjacency.EighteenEighteenFourWidthFiveObstruction

/-- The width-five case is excluded by the accepted finite nonpalindrome
theorem, after the accepted width bound places its actual clock below ten. -/
theorem actual196_eighteen_eighteen_four_width_five_impossible
    (k : Nat) (d : Nat → Nat)
    (hc : Canonical (orbit 196 k) d 5)
    (h0 : columnSum d 5 0 = 18)
    (h1 : columnSum d 5 1 = 18)
    (h2 : columnSum d 5 2 = 4) : False := by
  obtain ⟨e,W,he,hlower,_⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds k
  have hW : W = 5 :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 k) e W he).symm.trans
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 k) d 5 hc)
  have hk9 : k ≤ 9 := by omega
  have hd0le : d 0 ≤ 9 := hc.2.1 0 (by omega)
  have hd1le : d 1 ≤ 9 := hc.2.1 1 (by omega)
  have hd3le : d 3 ≤ 9 := hc.2.1 3 (by omega)
  have hd4le : d 4 ≤ 9 := hc.2.1 4 (by omega)
  change d 0 + d 4 = 18 at h0
  change d 1 + d 3 = 18 at h1
  change d 2 + d 2 = 4 at h2
  have hd0 : d 0 = 9 := by omega
  have hd1 : d 1 = 9 := by omega
  have hd2 : d 2 = 2 := by omega
  have hd3 : d 3 = 9 := by omega
  have hd4 : d 4 = 9 := by omega
  have hsym : ∀ i : Nat, i < 5 → d i = d (5-1-i) := by
    intro i hi
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hi' with rfl | rfl | rfl | rfl | rfl
    · change d 0 = d 4
      exact hd0.trans hd4.symm
    · change d 1 = d 3
      exact hd1.trans hd3.symm
    · change d 2 = d 2
      exact hd2.trans hd2.symm
    · change d 3 = d 1
      exact hd3.trans hd1.symm
    · change d 4 = d 0
      exact hd4.trans hd0.symm
  have hpalValue : Palindrome (value d 5) :=
    (palindrome_value_iff d 5 hc.2.1 (Or.inr hc.2.2.1)).mpr hsym
  have hpalOrbit : Palindrome (orbit 196 k) := by
    simpa only [hc.2.2.2] using hpalValue
  exact (no_palindrome_through_100 k (Nat.le_trans hk9 (by omega))) hpalOrbit

#print axioms P196.Actual196NongrowthAdjacency.EighteenEighteenFourWidthFiveObstruction.actual196_eighteen_eighteen_four_width_five_impossible

end P196.Actual196NongrowthAdjacency.EighteenEighteenFourWidthFiveObstruction

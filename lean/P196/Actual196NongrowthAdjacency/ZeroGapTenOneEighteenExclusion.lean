import P196.Foundations.LychrelDigitSums

/-!
The actual successor of an admissible finite pairword of width at least
three cannot begin with 10, 1, 18. Both terminal-carry branches use the
same source word and its actual reflected carry cuts.
-/

namespace P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem nongrowth_outer
    (x l h : Nat) (hx : x ≤ 18) (hh : h ≤ 1)
    (hl : l = x / 10) (hback : 0 = (x + h) / 10)
    (he : 10 + 10 * l = 2 * x + h) :
    x = 5 ∧ l = 0 ∧ h = 0 := by
  omega

private theorem nongrowth_second
    (x l h : Nat) (hx : x ≤ 18) (hh : h ≤ 1)
    (hl : l = x / 10) (hback : 0 = (x + h) / 10)
    (he : 1 + 10 * l = 2 * x + h) :
    x = 0 ∧ l = 0 ∧ h = 1 := by
  omega

private theorem nongrowth_third
    (x l h : Nat) (hx : x ≤ 18) (hh : h ≤ 1)
    (hl : l = x / 10)
    (he : 18 + 10 * (l + 1) = 2 * x + h) : False := by
  omega

private theorem growth_outer
    (x l h : Nat) (hx : x ≤ 18) (hh : h ≤ 1)
    (hl : l = x / 10) (hback : 1 = (x + h) / 10)
    (he : 10 + 10 * l = x + 1) :
    x = 9 ∧ l = 0 ∧ h = 1 := by
  omega

private theorem growth_second
    (x l h : Nat) (hx : x ≤ 18) (hh : h ≤ 1)
    (hl : l = x / 10) (hback : 1 = (x + h) / 10)
    (he : 1 + 10 * (l + 1) = x + 10) :
    x = 11 ∧ l = 1 := by
  omega

private theorem growth_third
    (x l h : Nat) (hx : x ≤ 18) (hh : h ≤ 1)
    (hl : l = (x + 1) / 10)
    (he : 18 + 10 * (l + 1) = x + 11 + 1 + h) : False := by
  omega

/-- This excludes the three actual successor coefficients without any
palindrome, orbit-age, preceding-width, or independent-inlet premise.
The width-three boundary is included. -/
theorem ten_one_eighteen_not_next_columns
    (a : Nat → Nat) (L : Nat)
    (ha : Admissible L a) (hL : 3 ≤ L)
    (h0 : nextColumns a L 0 = 10)
    (h1 : nextColumns a L 1 = 1) :
    nextColumns a L 2 ≠ 18 := by
  intro h2
  have hi0 : 0 < L := ha.1
  have hi1 : 1 < L := by omega
  have hi2 : 2 < L := by omega
  have hsub1 : L - 1 - 1 = L - 2 := by omega
  have hsub2 : L - 1 - 2 = L - 3 := by omega
  have htop : L - 1 + 1 = L := by omega
  have hmiddle : L - 2 + 1 = L - 1 := by omega
  have hs : ∀ i, i < L → a i = a (L - 1 - i) := ha.2.2.2.1
  have hbound : ∀ i, i ≤ L → carry a i ≤ 1 :=
    carry_bounded a L ha.2.2.1
  have hterminal := hbound L (Nat.le_refl L)
  have hcases : carry a L = 0 ∨ carry a L = 1 := by omega
  have ha0 : a 0 ≤ 18 := ha.2.2.1 0 hi0
  have ha1 : a 1 ≤ 18 := ha.2.2.1 1 hi1
  have ha2 : a 2 ≤ 18 := ha.2.2.1 2 hi2
  have hh1 : carry a (L - 1) ≤ 1 :=
    hbound (L - 1) (Nat.sub_le L 1)
  have hh2 : carry a (L - 2) ≤ 1 :=
    hbound (L - 2) (Nat.sub_le L 2)
  have hh3 : carry a (L - 3) ≤ 1 :=
    hbound (L - 3) (Nat.sub_le L 3)
  have low0 : carry a 0 = 0 := rfl
  have low1 : carry a 1 = a 0 / 10 := rfl
  have low2 : carry a 2 = (a 1 + carry a 1) / 10 := rfl
  have low3 : carry a 3 = (a 2 + carry a 2) / 10 := rfl
  have back0 : carry a L = (a 0 + carry a (L - 1)) / 10 := by
    simpa only [Nat.sub_zero] using
      (folded_carry_transition a L 0 hi0 hs).2
  have back1 : carry a (L - 1) = (a 1 + carry a (L - 2)) / 10 := by
    simpa only [hsub1] using
      (folded_carry_transition a L 1 hi1 hs).2
  rcases hcases with hng | hg
  · have raw0 := next_column_no_overflow a L 0 hi0 hs hng
    have eq0 : 10 + 10 * carry a 1 = 2 * a 0 + carry a (L - 1) := by
      simpa only [h0, hng, low0, Nat.sub_zero, Nat.zero_add, Nat.add_zero] using raw0
    have back0' : 0 = (a 0 + carry a (L - 1)) / 10 := by
      simpa only [hng] using back0
    obtain ⟨_ha05, hc10, hh10⟩ :=
      nongrowth_outer (a 0) (carry a 1) (carry a (L - 1))
        ha0 hh1 low1 back0' eq0
    have low2' : carry a 2 = a 1 / 10 := by
      simpa only [hc10, Nat.add_zero] using low2
    have back1' : 0 = (a 1 + carry a (L - 2)) / 10 := by
      simpa only [hh10] using back1
    have raw1 := next_column_no_overflow a L 1 hi1 hs hng
    have eq1 : 1 + 10 * carry a 2 = 2 * a 1 + carry a (L - 2) := by
      simpa only [h1, hc10, hh10, hsub1, Nat.add_zero] using raw1
    obtain ⟨_ha10, hc20, hh21⟩ :=
      nongrowth_second (a 1) (carry a 2) (carry a (L - 2))
        ha1 hh2 low2' back1' eq1
    have low3' : carry a 3 = a 2 / 10 := by
      simpa only [hc20, Nat.add_zero] using low3
    have raw2 := next_column_no_overflow a L 2 hi2 hs hng
    have eq2 :
        18 + 10 * (carry a 3 + 1) = 2 * a 2 + carry a (L - 3) := by
      simpa only [h2, hc20, hh21, hsub2, Nat.add_zero] using raw2
    exact nongrowth_third (a 2) (carry a 3) (carry a (L - 3))
      ha2 hh3 low3' eq2
  · have raw0 := next_column_overflow_outer a L hi0 hg
    have eq0 : 10 + 10 * carry a 1 = a 0 + 1 := by
      simpa only [h0] using raw0
    have back0' : 1 = (a 0 + carry a (L - 1)) / 10 := by
      simpa only [hg] using back0
    obtain ⟨ha09, hc10, hh11⟩ :=
      growth_outer (a 0) (carry a 1) (carry a (L - 1))
        ha0 hh1 low1 back0' eq0
    have low2' : carry a 2 = a 1 / 10 := by
      simpa only [hc10, Nat.add_zero] using low2
    have back1' : 1 = (a 1 + carry a (L - 2)) / 10 := by
      simpa only [hh11] using back1
    have raw1 := next_column_overflow_interior a L 1 (by decide) hi1 hs hg
    change nextColumns a L 1 + 10 * (carry a 2 + carry a (L - 1 + 1)) =
      a 1 + a 0 + carry a 1 + carry a (L - 1) at raw1
    have eq1 : 1 + 10 * (carry a 2 + 1) = a 1 + 10 := by
      simpa only [htop, hg, h1, ha09, hc10, hh11, Nat.add_zero,
        Nat.add_assoc] using raw1
    obtain ⟨ha111, hc21⟩ :=
      growth_second (a 1) (carry a 2) (carry a (L - 2))
        ha1 hh2 low2' back1' eq1
    have low3' : carry a 3 = (a 2 + 1) / 10 := by
      simpa only [hc21] using low3
    have raw2 := next_column_overflow_interior a L 2 (by decide) hi2 hs hg
    change nextColumns a L 2 + 10 * (carry a 3 + carry a (L - 2 + 1)) =
      a 2 + a 1 + carry a 2 + carry a (L - 2) at raw2
    have eq2 :
        18 + 10 * (carry a 3 + 1) = a 2 + 11 + 1 + carry a (L - 2) := by
      simpa only [hmiddle, hh11, h2, ha111, hc21] using raw2
    exact growth_third (a 2) (carry a 3) (carry a (L - 2))
      ha2 hh2 low3' eq2

#print axioms ten_one_eighteen_not_next_columns

end P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion

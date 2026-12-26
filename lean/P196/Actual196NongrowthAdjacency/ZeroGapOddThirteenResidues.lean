import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_NATIVE_PENDING.

An arithmetic boundary for a canonical13-digit predecessor. The centre
shape is supplied explicitly; its connection to the four incoming104189
rows is a separate pending theorem. No actual-orbit occurrence is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapOddThirteenResidues

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false

/-- The four centre alternatives obtained in the width13 boundary analysis. -/
def CentreShape (third fourth fifth centreDigit : Nat) : Prop :=
  (fourth = 18 ∧ fifth = 9 ∧ centreDigit ≤ 4) ∨
  (fourth = 9 ∧ third = 5 ∧ fifth = 0 ∧
    (centreDigit = 4 ∨ centreDigit = 8)) ∨
  (fourth = 18 ∧ fifth = 0 ∧
    (centreDigit = 4 ∨ centreDigit = 8)) ∨
  (fourth = 18 ∧ fifth = 9 ∧ centreDigit = 8)

private theorem value_thirteen_mod_three (d : Nat → Nat) :
    value d 13 % 3 =
      (columnSum d 13 0 + columnSum d 13 1 + columnSum d 13 2 +
       columnSum d 13 3 + columnSum d 13 4 + columnSum d 13 5 + d 6) % 3 := by
  change (0 + d 0 * 1 + d 1 * 10 + d 2 * 100 + d 3 * 1000 + d 4 * 10000 + d 5 * 100000 + d 6 * 1000000 + d 7 * 10000000 + d 8 * 100000000 + d 9 * 1000000000 + d 10 * 10000000000 + d 11 * 100000000000 + d 12 * 1000000000000) % 3 =
    ((d 0 + d 12) + (d 1 + d 11) + (d 2 + d 10) + (d 3 + d 9) + (d 4 + d 8) + (d 5 + d 7) + d 6) % 3
  omega

private theorem value_thirteen_mod_eleven (d : Nat → Nat) :
    (value d 13 + columnSum d 13 1 + columnSum d 13 3 +
      columnSum d 13 5) % 11 =
      (columnSum d 13 0 + columnSum d 13 2 + columnSum d 13 4 + d 6) % 11 := by
  change ((0 + d 0 * 1 + d 1 * 10 + d 2 * 100 + d 3 * 1000 + d 4 * 10000 + d 5 * 100000 + d 6 * 1000000 + d 7 * 10000000 + d 8 * 100000000 + d 9 * 1000000000 + d 10 * 10000000000 + d 11 * 100000000000 + d 12 * 1000000000000) + (d 1 + d 11) + (d 3 + d 9) + (d 5 + d 7)) % 11 =
    ((d 0 + d 12) + (d 2 + d 10) + (d 4 + d 8) + d 6) % 11
  omega

private theorem centre_shape_residue
    (first second third fourth fifth centreDigit : Nat)
    (hfirst : first = 4 ∨ first = 13)
    (hsecond : second = 5 ∨ second = 14)
    (hthird : third = 5 ∨ third = 14)
    (hshape : CentreShape third fourth fifth centreDigit)
    (heleven : (first + third + fifth) % 11 =
      (10 + second + fourth + centreDigit) % 11) :
    (10 + first + second + third + fourth + fifth + centreDigit) % 3 = 0 := by
  rcases hshape with h | h | h | h
  · rcases h with ⟨rfl, rfl, hz⟩
    rcases hfirst with rfl | rfl <;>
      rcases hsecond with rfl | rfl <;>
      rcases hthird with rfl | rfl <;> omega
  · rcases h with ⟨rfl, rfl, rfl, hz⟩
    rcases hz with rfl | rfl <;>
      rcases hfirst with rfl | rfl <;>
      rcases hsecond with rfl | rfl <;> omega
  · rcases h with ⟨rfl, rfl, hz⟩
    rcases hz with rfl | rfl <;>
      rcases hfirst with rfl | rfl <;>
      rcases hsecond with rfl | rfl <;>
      rcases hthird with rfl | rfl <;> omega
  · rcases h with ⟨rfl, rfl, rfl⟩
    rcases hfirst with rfl | rfl <;>
      rcases hsecond with rfl | rfl <;>
      rcases hthird with rfl | rfl <;> omega

theorem canonical_thirteen_profile_mod_eleven_forces_mod_three
    (n : Nat) (d : Nat → Nat)
    (hd : Canonical n d 13)
    (h0 : columnSum d 13 0 = 10)
    (h1 : columnSum d 13 1 = 4 ∨ columnSum d 13 1 = 13)
    (h2 : columnSum d 13 2 = 5 ∨ columnSum d 13 2 = 14)
    (h3 : columnSum d 13 3 = 5 ∨ columnSum d 13 3 = 14)
    (hshape : CentreShape (columnSum d 13 3)
      (columnSum d 13 4) (columnSum d 13 5) (d 6))
    (h11 : n % 11 = 0) :
    n % 3 = 0 := by
  have hvalue : value d 13 = n := hd.2.2.2
  have hPair := value_thirteen_mod_eleven d
  rw [hvalue] at hPair
  have hResidue :
      (columnSum d 13 1 + columnSum d 13 3 + columnSum d 13 5) % 11 =
      (10 + columnSum d 13 2 + columnSum d 13 4 + d 6) % 11 := by
    rw [h0] at hPair
    omega
  have hThree := centre_shape_residue
    (columnSum d 13 1) (columnSum d 13 2) (columnSum d 13 3)
    (columnSum d 13 4) (columnSum d 13 5) (d 6)
    h1 h2 h3 hshape hResidue
  have hValueThree := value_thirteen_mod_three d
  rw [hvalue, h0] at hValueThree
  exact hValueThree.trans hThree

#print axioms canonical_thirteen_profile_mod_eleven_forces_mod_three

end P196.Actual196NongrowthAdjacency.ZeroGapOddThirteenResidues

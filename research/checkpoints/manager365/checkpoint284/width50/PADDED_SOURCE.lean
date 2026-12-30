import P196.Direct196Nongrowth.TwoEntryWholeGuardForwardFixture
import P196.Direct196Nongrowth.TwoEntryWholeGuardAncestryObstruction

/-!
SOURCE_ONLY_UNCOMPILED. The original width48 fixture stays immutable.
A single prescribed equal-centre padding gives a generic local certificate
with all six known actual width inequalities at hypothetical clocks106..111.
Those labels are NOT actual196 orbit occurrences. The original seven-input
clock t110 is compatible with these necessary bounds but its actual ancestry
and full no-earlier-hit history are not supplied by this local construction.

The complete guard body is exposed with explicit residue parameters. Its
44/88/77 specialization is literally the old WholeGuardCriterion. The new
22/44/88 specialization records the residue change instead of rewriting it.
The same digit obstruction still excludes the chosen new allocation from
every positive actual clock; a different genuine-image allocation has the
same complete paired profile. Neither mode nor the whole head13 case is excluded.
-/
namespace Direct196Nongrowth.TwoEntryWholeGuardCentrePadding

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryWholeGuardAncestryObstruction

set_option autoImplicit false
set_option Elab.async false

def WholeGuardAtResidues (ra rb rc a b c H P : Nat) (h p g : Nat → Nat) : Prop :=
  47 ≤ H ∧
  Canonical a h H ∧ Canonical b p P ∧ Canonical c g P ∧
  step a = b ∧ step b = c ∧
  SameIncomingDigits h p H P ∧ SameIncomingDigits p g P P ∧
  ((H = P ∧ carry (columnSum h H) H = 0 ∧
      columnSum h H 0 = 3 ∧ carry (columnSum h H) (H - 1) = 0 ∧
      p 0 = 3 ∧ p (P - 1) = 3) ∨
    (P = H + 1 ∧ carry (columnSum h H) H = 1 ∧
      columnSum h H 0 = 15 ∧ p 0 = 5 ∧ p (P - 1) = 1)) ∧
  carry (columnSum p P) P = 0 ∧ columnSum p P 0 = 6 ∧
  carry (columnSum p P) (P - 1) = 1 ∧
  carry (columnSum g P) P = 1 ∧ columnSum g P 0 = 13 ∧
  carry (nextColumns (columnSum g P) P) (P + 1) = 0 ∧
  carry (nextColumns (nextColumns (columnSum g P) P) (P + 1))
    (P + 1) = 0 ∧
  Direct196History100.SourceGuard (columnSum g P) P ∧
  Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum h H) 3) ∧
  (∀ j, j < 5 → ¬ Palindrome (orbit a j)) ∧ Palindrome (orbit a 5) ∧
  (∀ j, j < 3 → ¬ Palindrome (orbit c j)) ∧ Palindrome (orbit c 3) ∧
  a % 99 = ra ∧ b % 99 = rb ∧ c % 99 = rc

/-- Exact six-row width constraints for the selected nongrowing/nongrowing
then growing/nongrowing/nongrowing width pattern. No actual occurrence follows. -/
def SixRowWidthBounds (tau H : Nat) : Prop :=
  106 ≤ tau ∧
  ∀ j, j < 6 →
    (tau + j - 100) + 188 ≤ 4 * (if j < 3 then H else H + 1) + 1 ∧
    2 * (if j < 3 then H else H + 1) ≤ 94 + (tau + j - 100) + 1

theorem six_row_width_bounds_iff (tau H : Nat) :
    SixRowWidthBounds tau H ↔
      (106 ≤ tau ∧ 2 * H + 5 ≤ tau ∧ tau + 89 ≤ 4 * H) := by
  constructor
  · intro h
    have h0 := h.2 0 (by decide)
    have h2 := h.2 2 (by decide)
    change (tau + 0 - 100) + 188 ≤ 4 * H + 1 ∧
      2 * H ≤ 94 + (tau + 0 - 100) + 1 at h0
    change (tau + 2 - 100) + 188 ≤ 4 * H + 1 ∧
      2 * H ≤ 94 + (tau + 2 - 100) + 1 at h2
    exact ⟨h.1, by omega, by omega⟩
  · intro h
    refine ⟨h.1, ?_⟩
    intro j hj
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (tau + 0 - 100) + 188 ≤ 4 * H + 1 ∧
        2 * H ≤ 94 + (tau + 0 - 100) + 1
      constructor <;> omega
    · change (tau + 1 - 100) + 188 ≤ 4 * H + 1 ∧
        2 * H ≤ 94 + (tau + 1 - 100) + 1
      constructor <;> omega
    · change (tau + 2 - 100) + 188 ≤ 4 * H + 1 ∧
        2 * H ≤ 94 + (tau + 2 - 100) + 1
      constructor <;> omega
    · change (tau + 3 - 100) + 188 ≤ 4 * (H + 1) + 1 ∧
        2 * (H + 1) ≤ 94 + (tau + 3 - 100) + 1
      constructor <;> omega
    · change (tau + 4 - 100) + 188 ≤ 4 * (H + 1) + 1 ∧
        2 * (H + 1) ≤ 94 + (tau + 4 - 100) + 1
      constructor <;> omega
    · change (tau + 5 - 100) + 188 ≤ 4 * (H + 1) + 1 ∧
        2 * (H + 1) ≤ 94 + (tau + 5 - 100) + 1
      constructor <;> omega

/-- This joins every original criterion conjunct, including the original residues. -/
theorem original_criterion_iff
    (a b c H P : Nat) (h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryWholeGuardForwardFixture.WholeGuardCriterion a b c H P h p g ↔
      WholeGuardAtResidues 44 88 77 a b c H P h p g := Iff.rfl

private def hDigit (j : Nat) : Nat :=
  ([1,0,0,0,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,9,5,7,7,9,5,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,4,2] : List Nat).getD j 0

private theorem h_canonical : Canonical 24999999999999999999995977595555555555555555550001 hDigit 50 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  have hb : ∀ j : Fin 50, hDigit j.val ≤ 9 := by decide +kernel
  intro j hj
  exact hb ⟨j, hj⟩

private def pDigit (j : Nat) : Nat :=
  ([3,4,9,9,4,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0,0,5,3] : List Nat).getD j 0

private theorem p_canonical : Canonical 35005555555555555555555555555555555555555555549943 pDigit 50 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  have hb : ∀ j : Fin 50, pDigit j.val ≤ 9 := by decide +kernel
  intro j hj
  exact hb ⟨j, hj⟩

private def gDigit (j : Nat) : Nat :=
  ([6,9,9,9,9,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,7] : List Nat).getD j 0

private theorem g_canonical : Canonical 70000111111111111111111111111111111111111111099996 gDigit 50 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  have hb : ∀ j : Fin 50, gDigit j.val ≤ 9 := by decide +kernel
  intro j hj
  exact hb ⟨j, hj⟩

private def rDigit (j : Nat) : Nat :=
  ([3,0,0,0,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,9,9,9,9,3,1] : List Nat).getD j 0

private theorem r_canonical : Canonical 139999122222222222222222222222222222222222222200003 rDigit 51 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  have hb : ∀ j : Fin 51, rDigit j.val ≤ 9 := by decide +kernel
  intro j hj
  exact hb ⟨j, hj⟩

private def sDigit (j : Nat) : Nat :=
  ([4,3,9,9,9,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,1,0,0,0,4,4] : List Nat).getD j 0

private theorem s_canonical : Canonical 440001344444444444444444444444444444444444444199934 sDigit 51 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  have hb : ∀ j : Fin 51, sDigit j.val ≤ 9 := by decide +kernel
  intro j hj
  exact hb ⟨j, hj⟩

private def fDigit (j : Nat) : Nat :=
  ([8,7,9,9,9,2,7,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,7,2,9,9,9,7,8] : List Nat).getD j 0

private theorem f_canonical : Canonical 879992788888888888888888888888888888888888887299978 fDigit 51 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  have hb : ∀ j : Fin 51, fDigit j.val ≤ 9 := by decide +kernel
  intro j hj
  exact hb ⟨j, hj⟩

theorem padded_whole_guard_certificate :
    ∃ h p g r s f : Nat → Nat,
      WholeGuardAtResidues 22 44 88
        24999999999999999999995977595555555555555555550001
        35005555555555555555555555555555555555555555549943
        70000111111111111111111111111111111111111111099996 50 50 h p g ∧
      Canonical 139999122222222222222222222222222222222222222200003 r 51 ∧
      Canonical 440001344444444444444444444444444444444444444199934 s 51 ∧
      Canonical 879992788888888888888888888888888888888888887299978 f 51 ∧
      step 70000111111111111111111111111111111111111111099996 = 139999122222222222222222222222222222222222222200003 ∧
      step 139999122222222222222222222222222222222222222200003 = 440001344444444444444444444444444444444444444199934 ∧
      step 440001344444444444444444444444444444444444444199934 = 879992788888888888888888888888888888888888887299978 ∧
      wordPrefix (columnSum h 50) 3 = [3,4,9] ∧
      carry (columnSum h 50) 47 = 1 ∧
      carry (columnSum p 50) 47 = 1 ∧
      carry (columnSum g 50) 47 = 0 ∧
      carry (nextColumns (columnSum g 50) 50) 48 = 1 ∧
      nextColumns (columnSum g 50) 50 25 = 4 ∧
      carry (nextColumns (columnSum g 50) 50) 25 = 0 ∧
      139999122222222222222222222222222222222222222200003 % 99 = 77 ∧
      440001344444444444444444444444444444444444444199934 % 99 = 55 ∧
      879992788888888888888888888888888888888888887299978 % 99 = 11 ∧
      SixRowWidthBounds 106 50 := by
  have hh := h_canonical
  have hp := p_canonical
  have hg := g_canonical
  have hHP : step 24999999999999999999995977595555555555555555550001 = 35005555555555555555555555555555555555555555549943 := by decide +kernel
  have hPG : step 35005555555555555555555555555555555555555555549943 = 70000111111111111111111111111111111111111111099996 := by decide +kernel
  have mapHP := canonical_step_digits
    24999999999999999999995977595555555555555555550001 35005555555555555555555555555555555555555555549943
    50 50 hDigit pDigit hh hp hHP
  have mapPG := canonical_step_digits
    35005555555555555555555555555555555555555555549943 70000111111111111111111111111111111111111111099996
    50 50 pDigit gDigit hp hg hPG
  have hmodes :
      ((50 = 50 ∧ carry (columnSum hDigit 50) 50 = 0 ∧
        columnSum hDigit 50 0 = 3 ∧ carry (columnSum hDigit 50) 49 = 0 ∧
        pDigit 0 = 3 ∧ pDigit 49 = 3) ∨
      (50 = 50 + 1 ∧ carry (columnSum hDigit 50) 50 = 1 ∧
        columnSum hDigit 50 0 = 15 ∧ pDigit 0 = 5 ∧ pDigit 49 = 1)) := by
    exact Or.inl ⟨rfl, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hclock :
      carry (columnSum gDigit 50) 50 = 1 ∧
      carry (nextColumns (columnSum gDigit 50) 50) 51 = 0 ∧
      carry (nextColumns (nextColumns (columnSum gDigit 50) 50) 51) 51 = 0 := by
    decide +kernel
  have hfirstH : ∀ j, j < 5 → ¬ Palindrome (orbit 24999999999999999999995977595555555555555555550001 j) := by
    intro j hj
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hpalH : Palindrome (orbit 24999999999999999999995977595555555555555555550001 5) := by decide +kernel
  have hfirstG : ∀ j, j < 3 → ¬ Palindrome (orbit 70000111111111111111111111111111111111111111099996 j) := by
    intro j hj
    have cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases cases with rfl | rfl | rfl <;> decide +kernel
  have hpalG : Palindrome (orbit 70000111111111111111111111111111111111111111099996 3) := by decide +kernel
  have hguard :=
    (Direct196History100.canonical_hundred_palindrome_iff_sourceGuard
      70000111111111111111111111111111111111111111099996 50 gDigit hg
      hclock.1 hclock.2.1 hclock.2.2).mp hpalG
  have hprefix : wordPrefix (columnSum hDigit 50) 3 = [3,4,9] := by decide +kernel
  have hmem : Agent124.Forward.Mem Agent124.FwdW3.fset
      (wordPrefix (columnSum hDigit 50) 3) := by
    rw [hprefix]
    decide +kernel
  have hcriterion : WholeGuardAtResidues 22 44 88
      24999999999999999999995977595555555555555555550001 35005555555555555555555555555555555555555555549943
      70000111111111111111111111111111111111111111099996 50 50 hDigit pDigit gDigit := by
    exact ⟨by decide +kernel, hh, hp, hg, hHP, hPG, mapHP, mapPG, hmodes,
      by decide +kernel, by decide +kernel, by decide +kernel,
      hclock.1, by decide +kernel, hclock.2.1, hclock.2.2, hguard, hmem,
      hfirstH, hpalH, hfirstG, hpalG,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hwidths : SixRowWidthBounds 106 50 :=
    (six_row_width_bounds_iff 106 50).mpr ⟨by decide, by decide, by decide⟩
  exact ⟨hDigit, pDigit, gDigit, rDigit, sDigit, fDigit,
    hcriterion, r_canonical, s_canonical, f_canonical,
    by decide +kernel, by decide +kernel, by decide +kernel,
    hprefix, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, hwidths⟩


/-- This selected allocation still fails the independent genuine-image condition. -/
theorem padded_fixture_not_actual (tau : Nat) (ht : 0 < tau) :
    orbit 196 tau ≠ 24999999999999999999995977595555555555555555550001 := by
  intro heq
  have hcan : Canonical (orbit 196 tau) hDigit 50 := by
    rw [heq]
    exact h_canonical
  have hb := actual_top_two_second_four_bounds tau 50 hDigit ht hcan
    (by decide) (by decide +kernel) (by decide +kernel)
  have hz : hDigit 1 = 0 := by decide +kernel
  omega

private def zDigit (i : Nat) : Nat :=
  ([0,6,4,2,4,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,2,5,6,1] : List Nat).getD i 0

private def altDigit (i : Nat) : Nat :=
  ([1,2,0,5,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,4,9,2,2] : List Nat).getD i 0

private theorem z_canonical : Canonical 16523444444444444444444443333333333333333333342460 zDigit 50 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  have hb : ∀ i : Fin 50, zDigit i.val ≤ 9 := by decide +kernel
  intro i hi
  exact hb ⟨i, hi⟩

private theorem alt_canonical : Canonical 22947777777777777777777777777777777777777777775021 altDigit 50 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  have hb : ∀ i : Fin 50, altDigit i.val ≤ 9 := by decide +kernel
  intro i hi
  exact hb ⟨i, hi⟩

/-- The complete padded paired profile also admits a different genuine image.
No original-Fwd or actual-history membership of its predecessor is asserted. -/
theorem padded_profile_image_allocation :
    ∃ z alt old : Nat → Nat,
      Canonical 16523444444444444444444443333333333333333333342460 z 50 ∧ Canonical 22947777777777777777777777777777777777777777775021 alt 50 ∧
      Canonical 24999999999999999999995977595555555555555555550001 old 50 ∧
      step 16523444444444444444444443333333333333333333342460 = 22947777777777777777777777777777777777777777775021 ∧
      SameIncomingDigits z alt 50 50 ∧
      (∀ i, i < 50 → columnSum alt 50 i = columnSum old 50 i) ∧
      step 22947777777777777777777777777777777777777777775021 = 35005555555555555555555555555555555555555555549943 ∧ step 24999999999999999999995977595555555555555555550001 = 35005555555555555555555555555555555555555555549943 := by
  have hZA : step 16523444444444444444444443333333333333333333342460 = 22947777777777777777777777777777777777777777775021 := by decide +kernel
  have hm := canonical_step_digits 16523444444444444444444443333333333333333333342460 22947777777777777777777777777777777777777777775021
    50 50 zDigit altDigit z_canonical alt_canonical hZA
  have heq : ∀ i, i < 50 →
      columnSum altDigit 50 i = columnSum hDigit 50 i := by
    intro i hi
    have hfin : ∀ i : Fin 50,
        columnSum altDigit 50 i.val = columnSum hDigit 50 i.val := by decide +kernel
    exact hfin ⟨i, hi⟩
  exact ⟨zDigit, altDigit, hDigit, z_canonical, alt_canonical, h_canonical,
    hZA, hm, heq, by decide +kernel, by decide +kernel⟩

#print axioms WholeGuardAtResidues
#print axioms SixRowWidthBounds
#print axioms six_row_width_bounds_iff
#print axioms original_criterion_iff
#print axioms padded_whole_guard_certificate
#print axioms padded_fixture_not_actual
#print axioms padded_profile_image_allocation

end Direct196Nongrowth.TwoEntryWholeGuardCentrePadding

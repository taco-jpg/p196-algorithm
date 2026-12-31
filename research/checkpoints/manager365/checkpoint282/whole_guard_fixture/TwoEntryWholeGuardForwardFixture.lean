import P196.Direct196History100.Criterion
import P196.Agent124ForwardInvariant.A124W3Final
import P196.Direct196Nongrowth.KFourUnitFourPreviousImageCore

/-!
SOURCE_ONLY_UNCOMPILED. A single whole-word witness to the insufficiency
of the proposed local head13 criterion, at oldest width48. Both genuine
incoming maps, the complete SourceGuard and100 clock, the original FwdW3
membership, relative first palindrome5, and necessary late scalar residues
are verified by closed propositions below. No actual196 occurrence is claimed.

The original635 rows and prior fixtures are unchanged. The selected whole
word came from the separately frozen finite centre-completion domain.
This source contains no new classifier, enumeration, runtime grant or limit.
All decide +kernel proofs are AUTHORED, NOT EXECUTED in this offline task.
-/
namespace Direct196Nongrowth.TwoEntryWholeGuardForwardFixture

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore

set_option autoImplicit false
set_option Elab.async false

def WholeGuardCriterion (a b c H P : Nat) (h p g : Nat → Nat) : Prop :=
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
  a % 99 = 44 ∧ b % 99 = 88 ∧ c % 99 = 77

private def hDigit (i : Nat) : Nat :=
  ([1,0,0,0,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,9,5,9,5,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,4,2] : List Nat).getD i 0

private def pDigit (i : Nat) : Nat :=
  ([3,4,9,9,4,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0,0,5,3] : List Nat).getD i 0

private def gDigit (i : Nat) : Nat :=
  ([6,9,9,9,9,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,7] : List Nat).getD i 0

private def rDigit (i : Nat) : Nat :=
  ([3,0,0,0,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,9,9,9,9,3,1] : List Nat).getD i 0

private def sDigit (i : Nat) : Nat :=
  ([4,3,9,9,9,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,1,0,0,0,4,4] : List Nat).getD i 0

private def fDigit (i : Nat) : Nat :=
  ([8,7,9,9,9,2,7,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,7,2,9,9,9,7,8] : List Nat).getD i 0

private theorem h_canonical : Canonical 249999999999999999999959595555555555555555550001 hDigit 48 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  have hb : ∀ i : Fin 48, hDigit i.val ≤ 9 := by decide +kernel
  intro i hi
  exact hb ⟨i, hi⟩

private theorem p_canonical : Canonical 350055555555555555555555555555555555555555549943 pDigit 48 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  have hb : ∀ i : Fin 48, pDigit i.val ≤ 9 := by decide +kernel
  intro i hi
  exact hb ⟨i, hi⟩

private theorem g_canonical : Canonical 700001111111111111111111111111111111111111099996 gDigit 48 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  have hb : ∀ i : Fin 48, gDigit i.val ≤ 9 := by decide +kernel
  intro i hi
  exact hb ⟨i, hi⟩

private theorem r_canonical : Canonical 1399991222222222222222222222222222222222222200003 rDigit 49 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  have hb : ∀ i : Fin 49, rDigit i.val ≤ 9 := by decide +kernel
  intro i hi
  exact hb ⟨i, hi⟩

private theorem s_canonical : Canonical 4400013444444444444444444444444444444444444199934 sDigit 49 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  have hb : ∀ i : Fin 49, sDigit i.val ≤ 9 := by decide +kernel
  intro i hi
  exact hb ⟨i, hi⟩

private theorem f_canonical : Canonical 8799927888888888888888888888888888888888887299978 fDigit 49 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  have hb : ∀ i : Fin 49, fDigit i.val ≤ 9 := by decide +kernel
  intro i hi
  exact hb ⟨i, hi⟩

/-- The six complete canonical rows. The oldest nongrowing mode supplies
one realization; the growing mode is neither removed nor classified here. -/
theorem wide_whole_guard_certificate :
    ∃ h p g r s f : Nat → Nat,
      WholeGuardCriterion
        249999999999999999999959595555555555555555550001
        350055555555555555555555555555555555555555549943
        700001111111111111111111111111111111111111099996 48 48 h p g ∧
      Canonical 1399991222222222222222222222222222222222222200003 r 49 ∧
      Canonical 4400013444444444444444444444444444444444444199934 s 49 ∧
      Canonical 8799927888888888888888888888888888888888887299978 f 49 ∧
      step 700001111111111111111111111111111111111111099996 = 1399991222222222222222222222222222222222222200003 ∧
      step 1399991222222222222222222222222222222222222200003 = 4400013444444444444444444444444444444444444199934 ∧
      step 4400013444444444444444444444444444444444444199934 = 8799927888888888888888888888888888888888887299978 ∧
      wordPrefix (columnSum h 48) 3 = [3,4,9] ∧
      carry (columnSum h 48) 45 = 1 ∧
      carry (columnSum p 48) 45 = 1 ∧
      carry (columnSum g 48) 45 = 0 ∧
      carry (nextColumns (columnSum g 48) 48) 46 = 1 ∧
      nextColumns (columnSum g 48) 48 24 = 4 ∧
      carry (nextColumns (columnSum g 48) 48) 24 = 0 ∧
      1399991222222222222222222222222222222222222200003 % 99 = 55 ∧
      4400013444444444444444444444444444444444444199934 % 99 = 11 ∧
      8799927888888888888888888888888888888888887299978 % 99 = 22 := by
  have hh := h_canonical
  have hp := p_canonical
  have hg := g_canonical
  have hHP : step 249999999999999999999959595555555555555555550001 = 350055555555555555555555555555555555555555549943 := by decide +kernel
  have hPG : step 350055555555555555555555555555555555555555549943 = 700001111111111111111111111111111111111111099996 := by decide +kernel
  have mapHP := canonical_step_digits
    249999999999999999999959595555555555555555550001 350055555555555555555555555555555555555555549943
    48 48 hDigit pDigit hh hp hHP
  have mapPG := canonical_step_digits
    350055555555555555555555555555555555555555549943 700001111111111111111111111111111111111111099996
    48 48 pDigit gDigit hp hg hPG
  have hmodes :
      ((48 = 48 ∧ carry (columnSum hDigit 48) 48 = 0 ∧
        columnSum hDigit 48 0 = 3 ∧ carry (columnSum hDigit 48) 47 = 0 ∧
        pDigit 0 = 3 ∧ pDigit 47 = 3) ∨
      (48 = 48 + 1 ∧ carry (columnSum hDigit 48) 48 = 1 ∧
        columnSum hDigit 48 0 = 15 ∧ pDigit 0 = 5 ∧ pDigit 47 = 1)) := by
    exact Or.inl ⟨rfl, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hclock :
      carry (columnSum gDigit 48) 48 = 1 ∧
      carry (nextColumns (columnSum gDigit 48) 48) 49 = 0 ∧
      carry (nextColumns (nextColumns (columnSum gDigit 48) 48) 49) 49 = 0 := by
    decide +kernel
  have hfirstH : ∀ j, j < 5 → ¬ Palindrome (orbit 249999999999999999999959595555555555555555550001 j) := by
    intro j hj
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hpalH : Palindrome (orbit 249999999999999999999959595555555555555555550001 5) := by decide +kernel
  have hfirstG : ∀ j, j < 3 → ¬ Palindrome (orbit 700001111111111111111111111111111111111111099996 j) := by
    intro j hj
    have cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases cases with rfl | rfl | rfl <;> decide +kernel
  have hpalG : Palindrome (orbit 700001111111111111111111111111111111111111099996 3) := by decide +kernel
  have hguard :=
    (Direct196History100.canonical_hundred_palindrome_iff_sourceGuard
      700001111111111111111111111111111111111111099996 48 gDigit hg
      hclock.1 hclock.2.1 hclock.2.2).mp hpalG
  have hprefix : wordPrefix (columnSum hDigit 48) 3 = [3,4,9] := by decide +kernel
  have hmem : Agent124.Forward.Mem Agent124.FwdW3.fset
      (wordPrefix (columnSum hDigit 48) 3) := by
    rw [hprefix]
    decide +kernel
  have hcriterion : WholeGuardCriterion
      249999999999999999999959595555555555555555550001 350055555555555555555555555555555555555555549943
      700001111111111111111111111111111111111111099996 48 48 hDigit pDigit gDigit := by
    exact ⟨by decide +kernel, hh, hp, hg, hHP, hPG, mapHP, mapPG, hmodes,
      by decide +kernel, by decide +kernel, by decide +kernel,
      hclock.1, by decide +kernel, hclock.2.1, hclock.2.2, hguard, hmem,
      hfirstH, hpalH, hfirstG, hpalG,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact ⟨hDigit, pDigit, gDigit, rDigit, sDigit, fDigit,
    hcriterion, r_canonical, s_canonical, f_canonical,
    by decide +kernel, by decide +kernel, by decide +kernel,
    hprefix, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- This negates only a generic all-width contradiction from the stated
local criterion. It does not negate the original decimal conjecture. -/
theorem no_all_width_local_exclusion :
    ¬ (∀ (a b c H P : Nat) (h p g : Nat → Nat),
      WholeGuardCriterion a b c H P h p g → False) := by
  intro hexclude
  obtain ⟨h, p, g, _r, _s, _f, hcriterion, _⟩ := wide_whole_guard_certificate
  exact hexclude
    249999999999999999999959595555555555555555550001 350055555555555555555555555555555555555555549943
    700001111111111111111111111111111111111111099996 48 48 h p g hcriterion

#print axioms WholeGuardCriterion
#print axioms wide_whole_guard_certificate
#print axioms no_all_width_local_exclusion

end Direct196Nongrowth.TwoEntryWholeGuardForwardFixture

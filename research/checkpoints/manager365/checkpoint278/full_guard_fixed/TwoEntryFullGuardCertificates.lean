import P196.Direct196History100.Criterion
import P196.Direct196Nongrowth.KFourUnitFourPreviousImageCore

/-!
Two fixed arbitrary-seed certificates. The larger seed is exactly the
previously tested48-digit head13 destination, with its SAME genuine
nongrowing predecessor retained. Both seeds satisfy the full SourceGuard
and have relative first palindrome3 with actual100 carries.

The concrete predecessor has no ordinary preimage: its leading digit
rules out a growing preimage, and its reflected digits9/3 at column2
contradict a nongrowing one. This is a fixed-fixture ancestry diagnostic,
not an exclusion of all preimages of the head13 destination and not an
actual196 counterexample. No generic family is asserted.
-/
namespace Direct196Nongrowth.TwoEntryFullGuardCertificates

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourPreviousImageCore

set_option autoImplicit false
set_option Elab.async false

def smallDigit (i : Nat) : Nat := ([5,5,0,8] : List Nat).getD i 0

def largeDigit (i : Nat) : Nat := ([6,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,4,7] : List Nat).getD i 0

def predecessorDigit (i : Nat) : Nat := ([3,6,9,6,8,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,3,7,3] : List Nat).getD i 0

private theorem small_canonical : Canonical 8055 smallDigit 4 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hb : ∀ i : Fin 4, smallDigit i.val ≤ 9 := by decide
  intro i hi
  exact hb ⟨i, hi⟩

private theorem large_canonical :
    Canonical 743333333333333333333333333333333333333333333336 largeDigit 48 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hb : ∀ i : Fin 48, largeDigit i.val ≤ 9 := by decide
  intro i hi
  exact hb ⟨i, hi⟩

private theorem predecessor_canonical :
    Canonical 373646666666666666666666666666666666666666686963 predecessorDigit 48 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have hb : ∀ i : Fin 48, predecessorDigit i.val ≤ 9 := by decide
  intro i hi
  exact hb ⟨i, hi⟩

theorem small_certificate :
    Canonical 8055 smallDigit 4 ∧
    (orbit 8055 0 = 8055 ∧
      orbit 8055 1 = 13563 ∧
      orbit 8055 2 = 50094 ∧
      orbit 8055 3 = 99099) ∧
    (carry (columnSum smallDigit 4) 4 = 1 ∧
      carry (nextColumns (columnSum smallDigit 4) 4) 5 = 0 ∧
      carry (nextColumns (nextColumns (columnSum smallDigit 4) 4) 5) 5 = 0) ∧
    (∀ j, j < 3 → ¬ Palindrome (orbit 8055 j)) ∧
    Palindrome (orbit 8055 3) ∧
    Direct196History100.SourceGuard (columnSum smallDigit 4) 4 ∧
    columnSum smallDigit 4 0 = 13 := by
  have hcan := small_canonical
  have hstates :
      orbit 8055 0 = 8055 ∧
      orbit 8055 1 = 13563 ∧
      orbit 8055 2 = 50094 ∧
      orbit 8055 3 = 99099 := by decide
  have hclock :
      carry (columnSum smallDigit 4) 4 = 1 ∧
      carry (nextColumns (columnSum smallDigit 4) 4) 5 = 0 ∧
      carry (nextColumns (nextColumns (columnSum smallDigit 4) 4) 5) 5 = 0 := by
    decide
  have hfirst : ∀ j, j < 3 → ¬ Palindrome (orbit 8055 j) := by
    intro j hj
    have hc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hc with rfl | rfl | rfl <;> decide
  have hpal : Palindrome (orbit 8055 3) := by decide
  have hguard :=
    (Direct196History100.canonical_hundred_palindrome_iff_sourceGuard
      8055 4 smallDigit hcan hclock.1 hclock.2.1 hclock.2.2).mp hpal
  exact ⟨hcan, hstates, hclock, hfirst, hpal, hguard, by decide⟩

private theorem large_relative_certificate :
    Canonical 743333333333333333333333333333333333333333333336 largeDigit 48 ∧
    (orbit 743333333333333333333333333333333333333333333336 0 = 743333333333333333333333333333333333333333333336 ∧
      orbit 743333333333333333333333333333333333333333333336 1 = 1376666666666666666666666666666666666666666666683 ∧
      orbit 743333333333333333333333333333333333333333333336 2 = 5243333333333333333333333333333333333333333333414 ∧
      orbit 743333333333333333333333333333333333333333333336 3 = 9386666666666666666666666666666666666666666666839) ∧
    (carry (columnSum largeDigit 48) 48 = 1 ∧
      carry (nextColumns (columnSum largeDigit 48) 48) 49 = 0 ∧
      carry (nextColumns (nextColumns (columnSum largeDigit 48) 48) 49) 49 = 0) ∧
    (∀ j, j < 3 → ¬ Palindrome (orbit 743333333333333333333333333333333333333333333336 j)) ∧
    Palindrome (orbit 743333333333333333333333333333333333333333333336 3) ∧
    Direct196History100.SourceGuard (columnSum largeDigit 48) 48 ∧
    columnSum largeDigit 48 0 = 13 := by
  have hcan := large_canonical
  have hstates :
      orbit 743333333333333333333333333333333333333333333336 0 = 743333333333333333333333333333333333333333333336 ∧
      orbit 743333333333333333333333333333333333333333333336 1 = 1376666666666666666666666666666666666666666666683 ∧
      orbit 743333333333333333333333333333333333333333333336 2 = 5243333333333333333333333333333333333333333333414 ∧
      orbit 743333333333333333333333333333333333333333333336 3 = 9386666666666666666666666666666666666666666666839 := by decide
  have hclock :
      carry (columnSum largeDigit 48) 48 = 1 ∧
      carry (nextColumns (columnSum largeDigit 48) 48) 49 = 0 ∧
      carry (nextColumns (nextColumns (columnSum largeDigit 48) 48) 49) 49 = 0 := by
    decide
  have hfirst : ∀ j, j < 3 → ¬ Palindrome (orbit 743333333333333333333333333333333333333333333336 j) := by
    intro j hj
    have hc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hc with rfl | rfl | rfl <;> decide
  have hpal : Palindrome (orbit 743333333333333333333333333333333333333333333336 3) := by decide
  have hguard :=
    (Direct196History100.canonical_hundred_palindrome_iff_sourceGuard
      743333333333333333333333333333333333333333333336 48 largeDigit hcan hclock.1 hclock.2.1 hclock.2.2).mp hpal
  exact ⟨hcan, hstates, hclock, hfirst, hpal, hguard, by decide⟩

theorem large_certificate_with_predecessor :
    Canonical 373646666666666666666666666666666666666666686963 predecessorDigit 48 ∧
    step 373646666666666666666666666666666666666666686963 = 743333333333333333333333333333333333333333333336 ∧
    carry (columnSum predecessorDigit 48) 48 = 0 ∧
    columnSum predecessorDigit 48 0 = 6 ∧
    carry (columnSum predecessorDigit 48) 47 = 1 ∧
    ¬ Palindrome 373646666666666666666666666666666666666666686963 ∧
    (∀ i, i < 48 →
      nextColumns (columnSum predecessorDigit 48) 48 i =
        columnSum largeDigit 48 i) ∧
    (Canonical 743333333333333333333333333333333333333333333336 largeDigit 48 ∧
    (orbit 743333333333333333333333333333333333333333333336 0 = 743333333333333333333333333333333333333333333336 ∧
      orbit 743333333333333333333333333333333333333333333336 1 = 1376666666666666666666666666666666666666666666683 ∧
      orbit 743333333333333333333333333333333333333333333336 2 = 5243333333333333333333333333333333333333333333414 ∧
      orbit 743333333333333333333333333333333333333333333336 3 = 9386666666666666666666666666666666666666666666839) ∧
    (carry (columnSum largeDigit 48) 48 = 1 ∧
      carry (nextColumns (columnSum largeDigit 48) 48) 49 = 0 ∧
      carry (nextColumns (nextColumns (columnSum largeDigit 48) 48) 49) 49 = 0) ∧
    (∀ j, j < 3 → ¬ Palindrome (orbit 743333333333333333333333333333333333333333333336 j)) ∧
    Palindrome (orbit 743333333333333333333333333333333333333333333336 3) ∧
    Direct196History100.SourceGuard (columnSum largeDigit 48) 48 ∧
    columnSum largeDigit 48 0 = 13) := by
  have hmap : ∀ i, i < 48 →
      nextColumns (columnSum predecessorDigit 48) 48 i =
        columnSum largeDigit 48 i := by
    have hf : ∀ i : Fin 48,
        nextColumns (columnSum predecessorDigit 48) 48 i.val =
          columnSum largeDigit 48 i.val := by decide
    intro i hi
    exact hf ⟨i, hi⟩
  exact ⟨predecessor_canonical, by decide, by decide, by decide,
    by decide, by decide, hmap, large_relative_certificate⟩

/-- This single concrete predecessor is not itself an ordinary image.
This does not show that the large destination has no other preimages. -/
theorem fixed_predecessor_not_image (n : Nat) :
    step n ≠ 373646666666666666666666666666666666666666686963 := by
  intro hstep
  by_cases hn0 : n = 0
  · subst n
    change 0 = 373646666666666666666666666666666666666666686963 at hstep
    omega
  · have hn : 0 < n := by omega
    obtain ⟨w, K, hw⟩ := DecimalDigits.canonical_exists n hn
    have hm := canonical_step_digits n 373646666666666666666666666666666666666666686963 K 48
      w predecessorDigit hw predecessor_canonical hstep
    rcases hm.digits with ⟨_hc, hW, hout⟩ | ⟨hc, hW, hout⟩
    · have hK : K = 48 := hW.symm
      subst K
      have hlo := hout 2 (by decide)
      have hhi := hout 45 (by decide)
      have hsym := columnSum_symmetric w 48 2 (by decide)
      change columnSum w 48 2 = columnSum w 48 45 at hsym
      have hdl : predecessorDigit 2 = 9 := by decide
      have hdh : predecessorDigit 45 = 3 := by decide
      rw [hdl] at hlo
      rw [hdh] at hhi
      simp only [output] at hlo hhi
      rw [← hsym] at hhi
      have hcl := hm.carry_bounds 2 (by decide)
      have hch := hm.carry_bounds 45 (by decide)
      have hq := columnSum_bounded w 48 hw.2.1 2 (by decide)
      omega
    · have hK : K = 47 := by omega
      subst K
      have htop := hout 47 (by decide)
      change carry (columnSum w 47) 47 = predecessorDigit 47 at htop
      have hlead : predecessorDigit 47 = 3 := by decide
      rw [hc, hlead] at htop
      omega

#print axioms smallDigit
#print axioms largeDigit
#print axioms predecessorDigit
#print axioms small_certificate
#print axioms large_certificate_with_predecessor
#print axioms fixed_predecessor_not_image

end Direct196Nongrowth.TwoEntryFullGuardCertificates

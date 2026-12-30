import P196.Direct196History100.Criterion

/-!
Source-only certificate for the previously computed arbitrary-seed example.
This seed is not attached to orbit196. The certificate concerns its four
fixed relative states only. SourceGuard is obtained from the accepted
canonical hundred-history equivalence, not a new classifier check.
-/
namespace Direct196Nongrowth.TwoEntryGenericGuardCertificate

open Lychrel196 DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false

def seedDigit (i : Nat) : Nat :=
  ([3,9,0,0,0,9,9] : List Nat).getD i 0

theorem certificate :
    Canonical 9900093 seedDigit 7 ∧
    (orbit 9900093 0 = 9900093 ∧
      orbit 9900093 1 = 13800192 ∧
      orbit 9900093 2 = 42901023 ∧
      orbit 9900093 3 = 74911947) ∧
    (carry (columnSum seedDigit 7) 7 = 1 ∧
      carry (nextColumns (columnSum seedDigit 7) 7) 8 = 0 ∧
      carry (nextColumns (nextColumns (columnSum seedDigit 7) 7) 8) 8 = 0) ∧
    (∀ j, j < 3 → ¬ Palindrome (orbit 9900093 j)) ∧
    Palindrome (orbit 9900093 3) ∧
    Direct196History100.SourceGuard (columnSum seedDigit 7) 7 ∧
    (columnSum seedDigit 7 0 = 12 ∧
      columnSum seedDigit 7 1 = 18 ∧ columnSum seedDigit 7 2 = 0) := by
  have hcan : Canonical 9900093 seedDigit 7 := by
    refine ⟨by decide, ?_, by decide, by decide⟩
    intro i hi
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨
        i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hstates :
      orbit 9900093 0 = 9900093 ∧
      orbit 9900093 1 = 13800192 ∧
      orbit 9900093 2 = 42901023 ∧
      orbit 9900093 3 = 74911947 := by decide
  have hclock :
      carry (columnSum seedDigit 7) 7 = 1 ∧
      carry (nextColumns (columnSum seedDigit 7) 7) 8 = 0 ∧
      carry (nextColumns (nextColumns (columnSum seedDigit 7) 7) 8) 8 = 0 := by
    decide
  have hfirst : ∀ j, j < 3 → ¬ Palindrome (orbit 9900093 j) := by
    intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> decide
  have hpal : Palindrome (orbit 9900093 3) := by decide
  have hguard :=
    (Direct196History100.canonical_hundred_palindrome_iff_sourceGuard
      9900093 7 seedDigit hcan hclock.1 hclock.2.1 hclock.2.2).mp hpal
  exact ⟨hcan, hstates, hclock, hfirst, hpal, hguard, by decide⟩

#print axioms seedDigit
#print axioms certificate

end Direct196Nongrowth.TwoEntryGenericGuardCertificate

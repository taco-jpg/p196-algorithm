import P196.Direct196Nongrowth.TwoEntryGenericGuardCertificate

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryGenericGuardCertificate

set_option autoImplicit false
set_option Elab.async false

example (i : Nat) :
    seedDigit i = ([3,9,0,0,0,9,9] : List Nat).getD i 0 := rfl

example :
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
      columnSum seedDigit 7 1 = 18 ∧ columnSum seedDigit 7 2 = 0) := certificate

#print axioms Direct196Nongrowth.TwoEntryGenericGuardCertificate.seedDigit
#print axioms Direct196Nongrowth.TwoEntryGenericGuardCertificate.certificate

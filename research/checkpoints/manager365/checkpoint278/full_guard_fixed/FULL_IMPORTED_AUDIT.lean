import P196.Direct196Nongrowth.TwoEntryFullGuardCertificates

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryFullGuardCertificates

set_option autoImplicit false
set_option Elab.async false

example (i : Nat) : smallDigit i = ([5,5,0,8] : List Nat).getD i 0 := rfl

example (i : Nat) : largeDigit i = ([6,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,4,7] : List Nat).getD i 0 := rfl

example (i : Nat) : predecessorDigit i = ([3,6,9,6,8,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,3,7,3] : List Nat).getD i 0 := rfl

example :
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
    columnSum smallDigit 4 0 = 13 := small_certificate

example :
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
    columnSum largeDigit 48 0 = 13) := large_certificate_with_predecessor

example (n : Nat) :
    step n ≠ 373646666666666666666666666666666666666666686963 := fixed_predecessor_not_image n

#print axioms Direct196Nongrowth.TwoEntryFullGuardCertificates.smallDigit
#print axioms Direct196Nongrowth.TwoEntryFullGuardCertificates.largeDigit
#print axioms Direct196Nongrowth.TwoEntryFullGuardCertificates.predecessorDigit
#print axioms Direct196Nongrowth.TwoEntryFullGuardCertificates.small_certificate
#print axioms Direct196Nongrowth.TwoEntryFullGuardCertificates.large_certificate_with_predecessor
#print axioms Direct196Nongrowth.TwoEntryFullGuardCertificates.fixed_predecessor_not_image

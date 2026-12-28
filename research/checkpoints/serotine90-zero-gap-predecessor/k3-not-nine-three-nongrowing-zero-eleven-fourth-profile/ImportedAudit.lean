import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroElevenFourthProfile

open Lychrel196 DecimalDigits FoldedDecimal
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open Direct196Nongrowth.K3NotNineThreeNongrowingZeroElevenFourthProfile
set_option autoImplicit false
set_option Elab.async false

/-! Literal full8 result and complete conditional full17 application.
SOURCE_ONLY_UNCOMPILED; no source occurrence or native admission. -/

example
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    (
    ((ExistingHeadRefinement t ell W d e g ∧
      ∃ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum g W 2≠9 ∧
        (columnSum p L 2=10 ∨ columnSum p L 2=11)) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      (columnSum p L 2=10 → columnSum g W 2=4 ∨ columnSum g W 2=5 ∨
        columnSum g W 2=6 ∨ columnSum g W 2=7 ∨ columnSum g W 2=10) ∧
      (columnSum p L 2=11 → columnSum g W 2=11 ∨ columnSum g W 2=13 ∨
        columnSum g W 2=14 ∨ columnSum g W 2=15 ∨ columnSum g W 2=16) ∧
      (columnSum e ell 2=1 ∨ columnSum e ell 2=2 ∨
        columnSum e ell 2=4 ∨ columnSum e ell 2=5 ∨
        columnSum e ell 2=6 ∨ columnSum e ell 2=7)
    ) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum p L 2=11 →
      (4≤columnSum p L 3 ∧ columnSum p L 3≤15) ∧
      columnSum g W 2≠11 ∧
      (columnSum g W 2=13 ∨ columnSum g W 2=14 ∨
        columnSum g W 2=15 ∨ columnSum g W 2=16) :=
  global_not_nine_three_nongrowing_zero_eleven_fourth_profile t ell W d e g hCommon hK3

example
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g)
    (p : Nat → Nat) (L : Nat) (hHistory : EarlierHistory t W g p L)
    (hEleven : columnSum g W 0=11)
    (hcU : carry (columnSum p L) L=0)
    (hcT : carry (T (columnSum p L) L) L=0)
    (hcR : carry (R (columnSum p L) L) L=0)
    (hZero : columnSum g W 1=0)
    (hUEleven : columnSum p L 2=11) :
      (4≤columnSum p L 3 ∧ columnSum p L 3≤15) ∧
      columnSum g W 2≠11 ∧
      (columnSum g W 2=13 ∨ columnSum g W 2=14 ∨
        columnSum g W 2=15 ∨ columnSum g W 2=16) :=
  (global_not_nine_three_nongrowing_zero_eleven_fourth_profile t ell W d e g hCommon hK3).2
    p L hHistory hEleven hcU hcT hcR hZero hUEleven

#print axioms Direct196Nongrowth.K3NotNineThreeNongrowingZeroElevenFourthProfile.global_not_nine_three_nongrowing_zero_eleven_fourth_profile

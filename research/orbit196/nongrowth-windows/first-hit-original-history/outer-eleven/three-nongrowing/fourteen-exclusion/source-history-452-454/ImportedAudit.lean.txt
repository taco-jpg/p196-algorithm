import P196.Direct196Nongrowth.K3NotNineThreeNongrowingFourteenExclusion

/-! Complete imported application of the original eight-argument global
endpoint, followed by the explicitly supplied seven-inlet consequent.
SOURCE_ONLY_UNCOMPILED; no native admission is asserted. -/
open Lychrel196 DecimalDigits FoldedDecimal
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open Direct196Nongrowth.K3NotNineThreeNongrowingFourteenExclusion
set_option autoImplicit false
set_option Elab.async false

example (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    (ExistingHeadRefinement t ell W d e g ∧
      ∃ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1∈[0,2,3,9,11] :=
  global_not_nine_three_nongrowing_without_fourteen
    t ell W d e g hCommon hK3

example (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g)
    (p : Nat → Nat) (L : Nat) (hHistory : EarlierHistory t W g p L)
    (hEleven : columnSum g W 0=11)
    (hcU : carry (columnSum p L) L=0)
    (hcT : carry (T (columnSum p L) L) L=0)
    (hcR : carry (R (columnSum p L) L) L=0) :
    columnSum g W 1∈[0,2,3,9,11] :=
  (global_not_nine_three_nongrowing_without_fourteen
    t ell W d e g hCommon hK3).2 p L hHistory hEleven hcU hcT hcR

#print axioms global_not_nine_three_nongrowing_without_fourteen

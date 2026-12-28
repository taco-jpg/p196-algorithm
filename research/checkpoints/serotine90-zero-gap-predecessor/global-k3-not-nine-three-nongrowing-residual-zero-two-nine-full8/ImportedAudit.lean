import P196.Direct196Nongrowth.K3NotNineThreeNongrowingResidualZeroTwoNine
open Lychrel196 DecimalDigits FoldedDecimal
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Direct196Nongrowth.K3NotNineThreeExclusion

example (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      RetainedEarlierFifteen t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 ≠ 3) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 ∈ [0,2,9]) :=
  Direct196Nongrowth.K3NotNineThreeNongrowingResidualZeroTwoNine.global_not_nine_three_nongrowing_residual_zero_two_nine
    t ell W d e g hCommon hK3

#print axioms Direct196Nongrowth.K3NotNineThreeNongrowingResidualZeroTwoNine.global_not_nine_three_nongrowing_residual_zero_two_nine

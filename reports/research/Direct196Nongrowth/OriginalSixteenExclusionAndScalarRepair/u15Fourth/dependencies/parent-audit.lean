import P196.Direct196Nongrowth.K3NotNineEarlierHistoryResidual

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineHeadRefinement
open Direct196Nongrowth.K3NotNinePredecessorRefinement
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport
open P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn
open P196.Actual196NongrowthAdjacency.OuterElevenConsequence
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual

set_option autoImplicit false

example
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 3 ≤ L)
    (hcU : carry u L = 0)
    (hcT : carry (T u L) L = 0)
    (hcR : carry (R u L) L = 0)
    (hQ0 : Q u L 0 = 11) (hQ1 : Q u L 1 = 2)
    (hQ2 : Q u L 2 = 7 ∨ Q u L 2 = 16) :
    ThreeZeroPrefix u L := by
  exact Direct196Nongrowth.K3NotNineEarlierHistoryResidual.three_nongrowing_eleven_two_prefix u L hu hL hcU hcT hcR hQ0 hQ1 hQ2

#print axioms Direct196Nongrowth.K3NotNineEarlierHistoryResidual.three_nongrowing_eleven_two_prefix

example
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L := by
  exact Direct196Nongrowth.K3NotNineEarlierHistoryResidual.global_not_nine_earlier_history t ell W d e g hCommon hK3

#print axioms Direct196Nongrowth.K3NotNineEarlierHistoryResidual.global_not_nine_earlier_history


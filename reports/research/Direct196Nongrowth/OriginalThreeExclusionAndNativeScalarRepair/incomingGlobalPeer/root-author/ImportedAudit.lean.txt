import P196.Direct196Nongrowth.K3NotNineSixteenExclusion
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Direct196Nongrowth.K3NotNineSixteenExclusion

example (t : Nat) (p : Nat → Nat) (L : Nat)
    (hp : Canonical (orbit 196 t) p L)
    (hL : 4 ≤ L)
    (hUNg : carry (columnSum p L) L = 0)
    (hVNg : carry (T (columnSum p L) L) L = 0)
    (hPrefix : ThreeZeroPrefix (columnSum p L) L) :
    FifteenThirdRow (columnSum p L) L :=
  actual_three_zero_fifteen t p L hp hL hUNg hVNg hPrefix

example (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      EarlierHistory t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 →
        FifteenThirdRow (columnSum p L) L) :=
  global_not_nine_three_zero_fifteen t ell W d e g hCommon hK3

#print axioms P196.Direct196Nongrowth.K3NotNineSixteenExclusion.actual_three_zero_fifteen
#print axioms P196.Direct196Nongrowth.K3NotNineSixteenExclusion.global_not_nine_three_zero_fifteen

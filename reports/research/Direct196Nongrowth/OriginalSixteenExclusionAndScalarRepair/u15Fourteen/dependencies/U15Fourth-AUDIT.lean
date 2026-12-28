import P196.Direct196Nongrowth.K3NotNineFifteenFourthProfiles

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open Direct196Nongrowth.K3NotNineFifteenFourthProfiles

set_option autoImplicit false

example
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 5 ≤ L)
    (hcU : carry u L = 0)
    (hcT : carry (T u L) L = 0)
    (hcR : carry (R u L) L = 0)
    (hQ0 : Q u L 0 = 11)
    (hPrefix : ThreeZeroPrefix u L) (hFifteen : u 2 = 15) :
    FifteenContinuation u L := by
  exact Direct196Nongrowth.K3NotNineFifteenFourthProfiles.fifteen_fourth_fifth_profiles u L hu hL hcU hcT hcR hQ0 hPrefix hFifteen

#print axioms Direct196Nongrowth.K3NotNineFifteenFourthProfiles.fifteen_fourth_fifth_profiles

example
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      EarlierHistory t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        FifteenContinuation (columnSum p L) L ∧
        (columnSum p L 3 = 14 → columnSum p L 4 ≤ 1)) := by
  exact Direct196Nongrowth.K3NotNineFifteenFourthProfiles.global_not_nine_fifteen_fourth_profiles t ell W d e g hCommon hK3

#print axioms Direct196Nongrowth.K3NotNineFifteenFourthProfiles.global_not_nine_fifteen_fourth_profiles


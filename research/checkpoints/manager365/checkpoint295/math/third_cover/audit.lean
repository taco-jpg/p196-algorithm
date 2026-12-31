import P196.Direct196Nongrowth.TwoEntryGrowingThirdCover

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryGrowingThirdCover
set_option autoImplicit false
set_option Elab.async false

example
    (W P : Nat) (q h p g : Nat → Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hW : 4 ≤ W)
    (q0 : q 0 = 12) (q1 : q 1 = 1) (q2 : q 2 = 17)
    (oldThird : Third349CarryCases P P h p g)
    (g3 : g 3 = 9) :
    (((q 3 = 1 ∨ q 3 = 10) ∧ h 3 = 9) ∨
      ((q 3 = 6 ∨ q 3 = 15) ∧ h 3 = 14) ∨
      (q 3 = 18 ∧ h 3 = 17)) :=
  same_third_cover W P q h p g ctx hW q0 q1 q2 oldThird g3

#print axioms same_third_cover

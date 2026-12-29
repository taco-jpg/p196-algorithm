import P196.Direct196Nongrowth.KFourUnitFourExitSixCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourExitSixCore

set_option autoImplicit false
set_option Elab.async false

example (B G E : Nat → Nat) (U i : Nat)
    (hC : SameEdges B G E U) (hroom : i + 1 < U)
    (hcut : NineCut B G U i) (hexit : NineExit B G E U i) :
    E i ≤ E (i + 1) + 1 := by
  exact @Direct196Nongrowth.KFourUnitFourExitSixCore.exit_successor_lower B G E U i hC hroom hcut hexit

#print axioms Direct196Nongrowth.KFourUnitFourExitSixCore.exit_successor_lower

example (B G E : Nat → Nat) (U i : Nat)
    (hC : SameEdges B G E U) (hLow : LowWordContext E (U + 1))
    (hroom : i + 1 < U) (hcut : NineCut B G U i)
    (hexit : NineExit B G E U i) (hzero : TripleLowCut E (U + 1) i) :
    E i ≠ 6 := by
  exact @Direct196Nongrowth.KFourUnitFourExitSixCore.exit_ne_six B G E U i hC hLow hroom hcut hexit hzero

#print axioms Direct196Nongrowth.KFourUnitFourExitSixCore.exit_ne_six


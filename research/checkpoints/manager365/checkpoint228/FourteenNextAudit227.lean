import P196.Direct196Nongrowth.KFourUnitFourFourteenNextCore

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourPositiveInteriorCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourFourteenNextCore

set_option autoImplicit false

/- Full original20-input application; no specialization or omitted field.
   SOURCE_ONLY_UNCOMPILED. -/
example
    (P A B G E : Nat → Nat) (K V U : Nat)
    (hFirst : FirstHighCut P K 3 4) (hVK : V = K + 1)
    (hC : CoupledRows A B G E V U)
    (hIncoming : IncomingNineCut A V 3) (hNine : NineCut B G U 3)
    (hA7 : A 3 = 7) (hBBack : backCarry B U 4 = 0)
    (hTriple : TripleLowCut E (U + 1) 3) (hE3 : E 3 = 5)
    (hG9 : G 4 = 9) (hE4 : E 4 = 4) (hE5 : E 5 = 14) :
    backCarry E (U + 1) 6 = 1 ∧ (E 6 = 11 ∨ E 6 = 12 ∨ E 6 = 14) := by
  exact zero_third_eleven_fourteen_next P A B G E K V U hFirst hVK hC hIncoming hNine hA7 hBBack hTriple hE3 hG9 hE4 hE5

#print axioms Direct196Nongrowth.KFourUnitFourFourteenNextCore.zero_third_eleven_fourteen_next

import P196.Direct196Nongrowth.KFourUnitFourZeroThirdElevenBoundaryCore

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourZeroThirdElevenBoundaryCore

set_option autoImplicit false
set_option Elab.async false

example
    (P Q Z Y A : Nat → Nat) (K i : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hi0 : 0 < i) (hiNext : i + 1 < K)
    (hPrevious : Q (i - 1) = 9)
    (hCurrent : Q i = 9) (hNext : Q (i + 1) = 9)
    (hQLow : carry Q i = 1) (hQBack : carry Q (K - i) = 1)
    (hZLow : carry Z i = 1) (hYLow : carry Y i = 1) :
    Z i = 0 ∧ Z (i + 1) = 0 ∧
    carry Z (i + 1) = 0 ∧ carry Z (K + 1 - (i + 1)) = 0 ∧
    Y i = 1 ∧ Y (i + 1) ≤ 1 ∧
    carry Y (i + 1) = 0 ∧ carry Y (K + 1 - (i + 1)) = 0 ∧
    A i = 3 := by
  exact eleven_zero_boundary P Q Z Y A K i hRows hi0 hiNext
    hPrevious hCurrent hNext hQLow hQBack hZLow hYLow

#print axioms eleven_zero_boundary


import P196.Direct196Nongrowth.KFourUnitFourEighteenUpperNineCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore

set_option autoImplicit false
set_option Elab.async false

-- Complete public proposition, all 25 explicit arguments.
example
    (P Q Z Y A B G E : Nat → Nat) (K U : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hC : CoupledRows A B G E (K + 1) U) (hK : 28 ≤ K)
    (hModes :
      (Q 5 = 9 ∧ carry Q 6 = 0 ∧ backCarry Q K 5 = 0 ∧
        backCarry Q K 6 = 0) ∨
      (Q 5 = 18 ∧ carry Q 6 = 1 ∧ backCarry Q K 5 = 1))
    (hQ6 : Q 6 = 0 ∨ Q 6 = 9)
    (hZ5 : Z 5 = 10) (hZ6 : Z 6 = 9)
    (hY5 : Y 5 = 0) (hY6 : Y 6 = 9)
    (hZB7 : backCarry Z (K + 1) 7 = 0)
    (hYB7 : backCarry Y (K + 1) 7 = 0)
    (hA6 : A 6 = 18) (hB6 : B 6 = 10)
    (hG7 : G 7 ≤ 17) (hZ7 : Z 7 = 9) :
    False := by
  exact Direct196Nongrowth.KFourUnitFourEighteenUpperNineCore.lower_eighteen_z_seven_nine_impossible
    P Q Z Y A B G E K U hR hC hK hModes hQ6 hZ5 hZ6 hY5 hY6 hZB7 hYB7 hA6 hB6 hG7 hZ7

#print axioms Direct196Nongrowth.KFourUnitFourEighteenUpperNineCore.lower_eighteen_z_seven_nine_impossible

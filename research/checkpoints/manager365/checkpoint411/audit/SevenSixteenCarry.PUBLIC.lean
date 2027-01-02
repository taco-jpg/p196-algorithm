import P196.Direct196Nongrowth.ThreeEntryElevenReturnSevenSixteenCarry

set_option autoImplicit false
set_option Elab.async false

namespace Direct196Nongrowth.ThreeEntryElevenReturnSevenSixteenCarry
open DecimalDigits FoldedDecimal NormalizationBridge
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Direct196Nongrowth.ThreeEntryElevenReturnSevenSixteenGuard

example (K W L : Nat) (S P R Q B : Nat → Nat) (i : Nat)
    (rows : ReturnRows K W L S P R Q B)
    (interior : ReturnInteriorAt K W S P R Q i)
    (pSecond : P 2=14) (pCases : P 3=14 ∨ P 3=15) : i=2 ∧ P 3=14+carry P (W-4) ∧
      ((P 3=14 ∧ carry P (W-4)=0 ∧ R 3=9 ∧
          carry R (W-4)=1 ∧ Q 3=9) ∨
       (P 3=15 ∧ carry P (W-4)=1 ∧ R 3=12 ∧
          Q 3=4+carry R (W-4))) :=
  @Direct196Nongrowth.ThreeEntryElevenReturnSevenSixteenCarry.same_fourteen_third_carry K W L S P R Q B i rows interior pSecond pCases

#print axioms Direct196Nongrowth.ThreeEntryElevenReturnSevenSixteenCarry.same_fourteen_third_carry

end Direct196Nongrowth.ThreeEntryElevenReturnSevenSixteenCarry

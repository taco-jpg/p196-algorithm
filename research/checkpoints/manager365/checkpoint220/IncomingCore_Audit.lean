import P196.Direct196Nongrowth.KFourUnitFourIncomingCore

open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumnKernel.PalindromeBridge

set_option autoImplicit false
set_option Elab.async false

example
    (X B L W : Nat) (x b : Nat → Nat)
    (hX : Canonical X x L) (hB : Canonical B b W)
    (hStep : step X = B)
    (h0 : columnSum b W 0 = 5) (h1 : columnSum b W 1 = 4)
    (h2 : columnSum b W 2 = 9) (hUnit : b 0 = 4) :
    W = L + 1 ∧ 3 ≤ L ∧
    carry (columnSum x L) L = 1 ∧
    columnSum x L 0 = 14 ∧ columnSum x L 1 = 9 ∧ columnSum x L 2 = 9 ∧
    carry (columnSum x L) 1 = 1 ∧ carry (columnSum x L) 2 = 1 ∧
    carry (columnSum x L) 3 = 1 ∧
    carry (columnSum x L) (L - 1) = 0 ∧
    carry (columnSum x L) (L - 2) = 0 ∧
    carry (columnSum x L) (L - 3) = 0 ∧
    b (W - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (W - 2) = 4 ∧ b (W - 3) = 9 ∧ b (W - 4) = 9 := by
  exact @Direct196Nongrowth.KFourUnitFourIncomingCore.unit_four_incoming_prefix X B L W x b hX hB hStep h0 h1 h2 hUnit

#print axioms Direct196Nongrowth.KFourUnitFourIncomingCore.unit_four_incoming_prefix


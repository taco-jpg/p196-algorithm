import P196.Direct196Nongrowth.KFourUnitFourFourteenAncestorCore

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourFourteenAncestorCore

set_option autoImplicit false
set_option Elab.async false

example
    (P Q Z Y A : Nat → Nat) (K : Nat)
    (hRows : FourStepRows P Q Z Y A K) (hRoom : 7 < K)
    (hQ4 : Q 4 = 1 ∨ Q 4 = 10)
    (hZ5 : Z 5 = 9) (zL6 : carry Z 6 = 0)
    (zB6 : backCarry Z (K + 1) 6 = 1)
    (yL6 : carry Y 6 = 1) (yB6 : backCarry Y (K + 1) 6 = 0)
    (hA6 : A 6 = 4 ∨ A 6 = 8) : False := by
  exact fourteen_four_eight_ancestor_impossible P Q Z Y A K hRows hRoom hQ4 hZ5 zL6 zB6 yL6 yB6 hA6

example
    (P Q Z Y A : Nat → Nat) (K : Nat)
    (hRows : FourStepRows P Q Z Y A K) (hRoom : 7 < K)
    (hQ4 : Q 4 = 1 ∨ Q 4 = 10)
    (hZ5 : Z 5 = 9) (zL6 : carry Z 6 = 0)
    (zB6 : backCarry Z (K + 1) 6 = 1)
    (yL6 : carry Y 6 = 1) (yB6 : backCarry Y (K + 1) 6 = 0)
    (hA6 : A 6 = 9) (aB6 : backCarry A (K + 1) 6 = 0)
    (hY6 : Y 6 = 4) : False := by
  exact fourteen_y_four_ancestor_impossible P Q Z Y A K hRows hRoom hQ4 hZ5 zL6 zB6 yL6 yB6 hA6 aB6 hY6

example (P Q Z Y A : Nat → Nat) (K : Nat) : Prop :=
  FourStepRows P Q Z Y A K

#check @FourStepRows
#print axioms FourStepRows
#print axioms fourteen_four_eight_ancestor_impossible
#print axioms fourteen_y_four_ancestor_impossible

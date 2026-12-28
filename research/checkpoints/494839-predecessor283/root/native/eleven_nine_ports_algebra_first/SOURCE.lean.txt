import P196.W20ScalarT240.Terminal17HighSixthAlgebra

namespace W20ScalarT240.Terminal17ElevenNinePorts
open Terminal76Boundary Terminal17HighSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row23 (b c d e f : Fin 2) : List Nat :=
  (step 22 (Terminal17HighSixth.row22 1 9 0 b c d e) f.val).take 5

theorem nine_gate : ∀ b c d e f g : Fin 2,
    (((row21 1 9 0 b c d).getD 4 0+e.val)/10=1) →
    (((row23 b c d e f).getD 4 0+g.val)/10=0) →
    b.val=0 ∧ ((c.val=0 ∧ e.val=1) ∨ (c.val=1 ∧ e.val=0)) := by
  decide +kernel

theorem nine_rows : ∀ d f : Fin 2,
    row18 1 9 0=[1,15,17,3,3,9] ∧
    row19 1 9 0 0=[6,7,14,11,6,12] ∧
    row20 1 9 0 0 1=[12,15,9,3,14,5] ∧
    row21 1 9 0 0 1 d=[9,5,13,8,10] ∧
    Terminal17HighSixth.row22 1 9 0 0 1 d 0=[18,11,6,18,0] ∧
    row23 0 1 d 0 f=[16,11,8,15,9] := by
  decide +kernel

theorem row19_inner_one : ∀ b c : Fin 2,
    ((row19 1 9 0 b).getD 5 0+c.val)/10=1 := by
  decide +kernel

#print axioms nine_gate
#print axioms nine_rows
#print axioms row19_inner_one
end W20ScalarT240.Terminal17ElevenNinePorts

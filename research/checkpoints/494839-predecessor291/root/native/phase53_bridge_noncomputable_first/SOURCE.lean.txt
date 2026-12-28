import P196.W20ScalarT240.Terminal53TwoFourthAlgebra

namespace W20ScalarT240.Terminal53SevenTrapBridge
open Terminal53TwoFourth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def Gate (x : Fin 19) (a b c d : Fin 2) : Prop :=
  x.val∈[2,4,6,7,9] →
  ((row55 x a b).getD 3 0+c.val)/10=1 →
  (row55 x a b).take 2=[7,6] →
  (row56 x a b c).take 2=[14,12] →
  (row57 x a b c d).getD 1 0=7 →
  (row57 x a b c d).getD 2 0∈[0,4] →
  row57 x a b c d=[8,7,4] ∧
    (row56 x a b c=[14,12,13,0] ∨ row56 x a b c=[14,12,13,9])

private noncomputable instance (x : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate x a b c d) := by
  unfold Gate
  infer_instance

theorem certificate : ∀ x : Fin 19, ∀ a b c d : Fin 2, Gate x a b c d := by
  decide +kernel

#print axioms certificate
end W20ScalarT240.Terminal53SevenTrapBridge

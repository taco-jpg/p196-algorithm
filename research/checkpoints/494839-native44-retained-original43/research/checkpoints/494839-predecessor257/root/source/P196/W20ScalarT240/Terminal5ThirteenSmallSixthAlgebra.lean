import P196.W20ScalarT240.Terminal5ThreeNineSixthAlgebra

namespace W20ScalarT240.Terminal5ThirteenSmallSixth
open ExceptionalPrefix Terminal76Boundary Terminal5ThreeNineSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def BridgeGate (m : Fin 19) (a b c d e : Fin 2) : Prop :=
  (13+(m.val+a.val)/10)/10=1 →
  ((row6 13 m a).getD 4 0+((row6 13 m a).getD 5 0+b.val)/10)/10=0 →
  ((row7 13 m a b).getD 4 0+((row7 13 m a b).getD 5 0+c.val)/10)/10=1 →
  ((row9 13 m a b c d).getD 3 0+((row9 13 m a b c d).getD 4 0+e.val)/10)/10=1 →
  row9 13 m a b c d=[5,12,14,9,(row9 13 m a b c d).getD 4 0] ∧
  ((row9 13 m a b c d).getD 4 0=9 ∨
   (row9 13 m a b c d).getD 4 0=10 ∨
   (row9 13 m a b c d).getD 4 0=11)
noncomputable instance (m : Fin 19) (a b c d e : Fin 2) :
    Decidable (BridgeGate m a b c d e) := by
  unfold BridgeGate
  infer_instance

theorem bridge_at_2 : ∀ a b c d e : Fin 2, BridgeGate 2 a b c d e := by decide
theorem bridge_at_3 : ∀ a b c d e : Fin 2, BridgeGate 3 a b c d e := by decide
theorem bridge_at_7 : ∀ a b c d e : Fin 2, BridgeGate 7 a b c d e := by decide

theorem bridge_certificate (m : Fin 19) (a b c d e : Fin 2)
    (hm : m.val=2 ∨ m.val=3 ∨ m.val=7) : BridgeGate m a b c d e := by
  rcases hm with h | h | h
  · have eq : m=(2 : Fin 19) := Fin.ext h
    subst m
    exact bridge_at_2 a b c d e
  · have eq : m=(3 : Fin 19) := Fin.ext h
    subst m
    exact bridge_at_3 a b c d e
  · have eq : m=(7 : Fin 19) := Fin.ext h
    subst m
    exact bridge_at_7 a b c d e

#print axioms bridge_at_2
#print axioms bridge_at_3
#print axioms bridge_at_7
#print axioms bridge_certificate
end W20ScalarT240.Terminal5ThirteenSmallSixth

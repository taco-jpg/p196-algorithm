import P196.W20ScalarT240.Terminal5ThreeNineSixthAlgebra

namespace W20ScalarT240.Terminal5ElevenSmallSixth
open ExceptionalPrefix Terminal76Boundary Terminal5ThreeNineSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def BridgeGate (m : Fin 19) (a b c d e : Fin 2) : Prop :=
  (11+(m.val+a.val)/10)/10=1 →
  ((row6 11 m a).getD 4 0+((row6 11 m a).getD 5 0+b.val)/10)/10=0 →
  ((row7 11 m a b).getD 4 0+((row7 11 m a b).getD 5 0+c.val)/10)/10=1 →
  ((row9 11 m a b c d).getD 3 0+((row9 11 m a b c d).getD 4 0+e.val)/10)/10=1 →
  row9 11 m a b c d=[5,12,14,9,(row9 11 m a b c d).getD 4 0] ∧
  ((row9 11 m a b c d).getD 4 0=9 ∨
   (row9 11 m a b c d).getD 4 0=10 ∨
   (row9 11 m a b c d).getD 4 0=11 ∨
   (row9 11 m a b c d).getD 4 0=12 ∨
   (row9 11 m a b c d).getD 4 0=13)
noncomputable instance (m : Fin 19) (a b c d e : Fin 2) :
    Decidable (BridgeGate m a b c d e) := by
  unfold BridgeGate
  infer_instance

theorem bridge_at_0 : ∀ a b c d e : Fin 2, BridgeGate 0 a b c d e := by decide
theorem bridge_at_2 : ∀ a b c d e : Fin 2, BridgeGate 2 a b c d e := by decide
theorem bridge_at_5 : ∀ a b c d e : Fin 2, BridgeGate 5 a b c d e := by decide
theorem bridge_at_6 : ∀ a b c d e : Fin 2, BridgeGate 6 a b c d e := by decide

theorem bridge_certificate (m : Fin 19) (a b c d e : Fin 2)
    (hm : m.val=0 ∨ m.val=2 ∨ m.val=5 ∨ m.val=6) : BridgeGate m a b c d e := by
  rcases hm with h | h | h | h
  · have eq : m=(0 : Fin 19) := Fin.ext h
    subst m
    exact bridge_at_0 a b c d e
  · have eq : m=(2 : Fin 19) := Fin.ext h
    subst m
    exact bridge_at_2 a b c d e
  · have eq : m=(5 : Fin 19) := Fin.ext h
    subst m
    exact bridge_at_5 a b c d e
  · have eq : m=(6 : Fin 19) := Fin.ext h
    subst m
    exact bridge_at_6 a b c d e


/-- Exact omitted p13 image in the rejected m0 finite bridge. -/
theorem missed_zero_image : row9 11 0 1 0 0 1=[5,12,14,9,13] := by decide
/-- Exact omitted p13 image in the rejected m5 finite bridge. -/
theorem missed_five_image : row9 11 5 0 0 0 1=[5,12,14,9,13] := by decide

#print axioms missed_zero_image
#print axioms missed_five_image

#print axioms bridge_at_0
#print axioms bridge_at_2
#print axioms bridge_at_5
#print axioms bridge_at_6
#print axioms bridge_certificate
end W20ScalarT240.Terminal5ElevenSmallSixth

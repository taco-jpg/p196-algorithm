import P196.W20ScalarT240.Terminal5ThreeNineSixthAlgebra

namespace W20ScalarT240.Terminal5TwelveTwoSix
open ExceptionalPrefix Terminal76Boundary Terminal5ThreeNineSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def Image (q : List Nat) : Prop :=
  q.take 4=[5,12,14,13] ∨
  (q=[5,12,14,14,q.getD 4 0] ∧ (q.getD 4 0=8 ∨ q.getD 4 0=9 ∨ q.getD 4 0=10))
def ImageGate (m : Fin 19) (a b c d e : Fin 2) : Prop :=
  (12+(m.val+a.val)/10)/10=1 →
  ((row6 12 m a).getD 4 0+((row6 12 m a).getD 5 0+b.val)/10)/10=0 →
  ((row7 12 m a b).getD 4 0+((row7 12 m a b).getD 5 0+c.val)/10)/10=1 →
  ((row9 12 m a b c d).getD 3 0+((row9 12 m a b c d).getD 4 0+e.val)/10)/10=1 →
  Image (row9 12 m a b c d)
noncomputable instance (m : Fin 19) (a b c d e : Fin 2) : Decidable (ImageGate m a b c d e) := by
  unfold ImageGate Image
  infer_instance

theorem image_at_2 : ∀ a b c d e : Fin 2, ImageGate 2 a b c d e := by decide
theorem image_at_6 : ∀ a b c d e : Fin 2, ImageGate 6 a b c d e := by decide
theorem image_certificate (m : Fin 19) (a b c d e : Fin 2)
    (hm : m.val=2 ∨ m.val=6) : ImageGate m a b c d e := by
  rcases hm with hm | hm
  · have eq : m=(2 : Fin 19) := Fin.ext hm
    subst m
    exact image_at_2 a b c d e
  · have eq : m=(6 : Fin 19) := Fin.ext hm
    subst m
    exact image_at_6 a b c d e

#print axioms image_at_2
#print axioms image_at_6
#print axioms image_certificate
end W20ScalarT240.Terminal5TwelveTwoSix

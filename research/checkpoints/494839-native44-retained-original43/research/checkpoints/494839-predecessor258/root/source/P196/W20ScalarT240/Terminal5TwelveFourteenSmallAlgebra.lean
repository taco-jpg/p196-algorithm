import P196.W20ScalarT240.Terminal5ThreeNineSixthAlgebra

namespace W20ScalarT240.Terminal5TwelveFourteenSmall
open ExceptionalPrefix Terminal76Boundary Terminal5ThreeNineSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def Cases (n m : Nat) : Prop :=
  (n=12 ∧ (m=0 ∨ m=1 ∨ m=5)) ∨
  (n=14 ∧ (m=1 ∨ m=2 ∨ m=3 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8))

def ImageGate (n m : Fin 19) (a b c d e : Fin 2) : Prop :=
  (n.val+(m.val+a.val)/10)/10=1 →
  ((row6 n m a).getD 4 0+((row6 n m a).getD 5 0+b.val)/10)/10=0 →
  ((row7 n m a b).getD 4 0+((row7 n m a b).getD 5 0+c.val)/10)/10=1 →
  ((row9 n m a b c d).getD 3 0+((row9 n m a b c d).getD 4 0+e.val)/10)/10=1 →
  (row9 n m a b c d).take 4=[5,12,14,13]
noncomputable instance (n m : Fin 19) (a b c d e : Fin 2) :
    Decidable (ImageGate n m a b c d e) := by
  unfold ImageGate
  infer_instance

theorem image_12_0 : ∀ a b c d e : Fin 2, ImageGate 12 0 a b c d e := by decide
theorem image_12_1 : ∀ a b c d e : Fin 2, ImageGate 12 1 a b c d e := by decide
theorem image_12_5 : ∀ a b c d e : Fin 2, ImageGate 12 5 a b c d e := by decide
theorem image_14_1 : ∀ a b c d e : Fin 2, ImageGate 14 1 a b c d e := by decide
theorem image_14_2 : ∀ a b c d e : Fin 2, ImageGate 14 2 a b c d e := by decide
theorem image_14_3 : ∀ a b c d e : Fin 2, ImageGate 14 3 a b c d e := by decide
theorem image_14_5 : ∀ a b c d e : Fin 2, ImageGate 14 5 a b c d e := by decide
theorem image_14_6 : ∀ a b c d e : Fin 2, ImageGate 14 6 a b c d e := by decide
theorem image_14_7 : ∀ a b c d e : Fin 2, ImageGate 14 7 a b c d e := by decide
theorem image_14_8 : ∀ a b c d e : Fin 2, ImageGate 14 8 a b c d e := by decide

theorem image_certificate (n m : Fin 19) (a b c d e : Fin 2)
    (hcase : Cases n.val m.val) : ImageGate n m a b c d e := by
  rcases hcase with ⟨hn,hm⟩ | ⟨hn,hm⟩
  · have eqn : n=(12 : Fin 19) := Fin.ext hn
    subst n
    rcases hm with h | h | h
    · have eqm : m=(0 : Fin 19) := Fin.ext h
      subst m
      exact image_12_0 a b c d e
    · have eqm : m=(1 : Fin 19) := Fin.ext h
      subst m
      exact image_12_1 a b c d e
    · have eqm : m=(5 : Fin 19) := Fin.ext h
      subst m
      exact image_12_5 a b c d e
  · have eqn : n=(14 : Fin 19) := Fin.ext hn
    subst n
    rcases hm with h | h | h | h | h | h | h
    · have eqm : m=(1 : Fin 19) := Fin.ext h
      subst m
      exact image_14_1 a b c d e
    · have eqm : m=(2 : Fin 19) := Fin.ext h
      subst m
      exact image_14_2 a b c d e
    · have eqm : m=(3 : Fin 19) := Fin.ext h
      subst m
      exact image_14_3 a b c d e
    · have eqm : m=(5 : Fin 19) := Fin.ext h
      subst m
      exact image_14_5 a b c d e
    · have eqm : m=(6 : Fin 19) := Fin.ext h
      subst m
      exact image_14_6 a b c d e
    · have eqm : m=(7 : Fin 19) := Fin.ext h
      subst m
      exact image_14_7 a b c d e
    · have eqm : m=(8 : Fin 19) := Fin.ext h
      subst m
      exact image_14_8 a b c d e

#print axioms image_12_0
#print axioms image_12_1
#print axioms image_12_5
#print axioms image_14_1
#print axioms image_14_2
#print axioms image_14_3
#print axioms image_14_5
#print axioms image_14_6
#print axioms image_14_7
#print axioms image_14_8
#print axioms image_certificate
end W20ScalarT240.Terminal5TwelveFourteenSmall

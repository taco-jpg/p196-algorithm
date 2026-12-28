import P196.W20ScalarT240.Terminal5ThreeNineSixthAlgebra
import P196.W20ScalarT240.Terminal9FourElevenProfileAlgebra

namespace W20ScalarT240.Terminal5ThirteenMovingDual
open ExceptionalPrefix Terminal76Boundary Terminal5ThreeNineSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def FifthChoices (p : Nat) : Prop :=
  p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=12 ∨ p=13

def Image (m : Fin 19) (a b c d : Fin 2) : Prop :=
  let q := row9 13 m a b c d
  q=[5,12,14,11,q.getD 4 0] ∧ FifthChoices (q.getD 4 0)

def DualTuple (m : Fin 19) (a b c d e : Fin 2) : Prop :=
  row8 13 m a b c=[1,13,17,15,14,9] ∧ d.val=0 ∧ e.val=0

def After (m : Fin 19) (a b c d e : Fin 2) : Prop :=
  Terminal9FourElevenProfile.ElevenResult ((row9 13 m a b c d).getD 4 0) e.val →
    DualTuple m a b c d e ∨ (m.val=13 ∧ a.val=1 ∧ e.val=1)

noncomputable instance (m : Fin 19) (a b c d : Fin 2) : Decidable (Image m a b c d) := by
  unfold Image FifthChoices
  infer_instance
noncomputable instance (m : Fin 19) (a b c d e : Fin 2) : Decidable (After m a b c d e) := by
  unfold After DualTuple Terminal9FourElevenProfile.ElevenResult
  infer_instance

theorem image_13 : ∀ a b c d : Fin 2, Image 13 a b c d := by decide +kernel
theorem image_17 : ∀ a b c d : Fin 2, Image 17 a b c d := by decide +kernel
theorem after_13 : ∀ a b c d e : Fin 2, After 13 a b c d e := by decide +kernel
theorem after_17 : ∀ a b c d e : Fin 2, After 17 a b c d e := by decide +kernel

theorem image_certificate (m : Fin 19) (a b c d : Fin 2) (hm : m.val=13 ∨ m.val=17) :
    Image m a b c d := by
  rcases hm with hm | hm
  · have eq : m=(13 : Fin 19) := Fin.ext hm
    subst m
    exact image_13 a b c d
  · have eq : m=(17 : Fin 19) := Fin.ext hm
    subst m
    exact image_17 a b c d

theorem after_certificate (m : Fin 19) (a b c d e : Fin 2) (hm : m.val=13 ∨ m.val=17) :
    After m a b c d e := by
  rcases hm with hm | hm
  · have eq : m=(13 : Fin 19) := Fin.ext hm
    subst m
    exact after_13 a b c d e
  · have eq : m=(17 : Fin 19) := Fin.ext hm
    subst m
    exact after_17 a b c d e

/-- The preliminary four-cut shortcut fails even before an actual-row claim. -/
theorem four_cuts_alone_counterexample :
    Terminal9FourNineSmall.highTwo [7,10,3,9,13,13] 4 0=1 ∧
    Terminal9FourNineSmall.highTwo (row6 13 13 0) 4 0=0 ∧
    Terminal9FourNineSmall.highTwo (row7 13 13 0 0) 4 0=1 ∧
    Terminal9FourNineSmall.highTwo (row9 13 13 0 0 0 0) 3 1=1 ∧
    ¬ DualTuple 13 0 0 0 0 1 := by
  unfold DualTuple
  decide +kernel

#print axioms image_13
#print axioms image_17
#print axioms after_13
#print axioms after_17
#print axioms image_certificate
#print axioms after_certificate
#print axioms four_cuts_alone_counterexample
end W20ScalarT240.Terminal5ThirteenMovingDual

import P196.W20ScalarT240.Terminal9FourFourteenSmallAlgebra

namespace W20ScalarT240.Terminal9FourElevenProfile
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row10 (p : Fin 19) (a : Fin 2) : List Nat :=
  (step 9 [5,12,14,11,p.val] a.val).take 5
def row11 (p : Fin 19) (a b : Fin 2) : List Nat :=
  (step 10 (row10 p a) b.val).take 5
def row12 (p : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 11 (row11 p a b) c.val).take 5
def row13 (p : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 12 (row12 p a b c) d.val).take 4
def row14 (p : Fin 19) (a b c d e : Fin 2) : List Nat :=
  (step 13 (row13 p a b c d) e.val).take 4
def row15 (p : Fin 19) (a b c d e f : Fin 2) : List Nat :=
  (step 14 (row14 p a b c d e) f.val).take 4
def row16 (p : Fin 19) (a b c d e f g : Fin 2) : List Nat :=
  (step 15 (row15 p a b c d e f) g.val).take 4
def row17 (p : Fin 19) (a b c d e f g h : Fin 2) : List Nat :=
  (step 16 (row16 p a b c d e f g) h.val).take 3

def ElevenResult (p a : Nat) : Prop :=
  (p=4 ∧ a=0) ∨ ((p=7 ∨ p=8) ∧ a=1)

def ElevenGate (p : Fin 19) (a b c d e f g h i : Fin 2) : Prop :=
  Terminal9FourNineSmall.highTwo (row11 p a b) 3 c.val=0 →
  Terminal9FourNineSmall.highTwo (row13 p a b c d) 2 e.val=0 →
  Terminal9FourNineSmall.highTwo (row15 p a b c d e f) 2 g.val=1 →
  Terminal9FourFourteenSmall.Selection ((row17 p a b c d e f g h).getD 1 0)
    (((row17 p a b c d e f g h).getD 2 0+i.val)/10) → ElevenResult p.val a.val

noncomputable instance (p : Fin 19) (a b c d e f g h i : Fin 2) :
    Decidable (ElevenGate p a b c d e f g h i) := by
  unfold ElevenGate ElevenResult Terminal9FourFourteenSmall.Selection
  infer_instance

theorem at_4 : ∀ a b c d e f g h i : Fin 2, ElevenGate 4 a b c d e f g h i := by decide +kernel
theorem at_5 : ∀ a b c d e f g h i : Fin 2, ElevenGate 5 a b c d e f g h i := by decide +kernel
theorem at_6 : ∀ a b c d e f g h i : Fin 2, ElevenGate 6 a b c d e f g h i := by decide +kernel
theorem at_7 : ∀ a b c d e f g h i : Fin 2, ElevenGate 7 a b c d e f g h i := by decide +kernel
theorem at_8 : ∀ a b c d e f g h i : Fin 2, ElevenGate 8 a b c d e f g h i := by decide +kernel
theorem at_12 : ∀ a b c d e f g h i : Fin 2, ElevenGate 12 a b c d e f g h i := by decide +kernel
theorem at_13 : ∀ a b c d e f g h i : Fin 2, ElevenGate 13 a b c d e f g h i := by decide +kernel

theorem eleven_certificate (p : Fin 19) (a b c d e f g h i : Fin 2)
    (hp : p.val=4 ∨ p.val=5 ∨ p.val=6 ∨ p.val=7 ∨ p.val=8 ∨ p.val=12 ∨ p.val=13) : ElevenGate p a b c d e f g h i := by
  rcases hp with hp | hp | hp | hp | hp | hp | hp
  · have eq : p=(4 : Fin 19) := Fin.ext hp
    subst p
    exact at_4 a b c d e f g h i
  · have eq : p=(5 : Fin 19) := Fin.ext hp
    subst p
    exact at_5 a b c d e f g h i
  · have eq : p=(6 : Fin 19) := Fin.ext hp
    subst p
    exact at_6 a b c d e f g h i
  · have eq : p=(7 : Fin 19) := Fin.ext hp
    subst p
    exact at_7 a b c d e f g h i
  · have eq : p=(8 : Fin 19) := Fin.ext hp
    subst p
    exact at_8 a b c d e f g h i
  · have eq : p=(12 : Fin 19) := Fin.ext hp
    subst p
    exact at_12 a b c d e f g h i
  · have eq : p=(13 : Fin 19) := Fin.ext hp
    subst p
    exact at_13 a b c d e f g h i

#print axioms at_4
#print axioms at_5
#print axioms at_6
#print axioms at_7
#print axioms at_8
#print axioms at_12
#print axioms at_13
#print axioms eleven_certificate
end W20ScalarT240.Terminal9FourElevenProfile

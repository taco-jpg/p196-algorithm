import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal9FourNineSmall
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row10 (p : Fin 19) (a : Fin 2) : List Nat :=
  (step 9 [5,12,14,9,p.val] a.val).take 5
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

def highTwo (q : List Nat) (i c : Nat) : Nat :=
  (q.getD i 0+(q.getD (i+1) 0+c)/10)/10

def SmallGate (p : Fin 19) (a b c d e f g : Fin 2) : Prop :=
  (9+(p.val+a.val)/10)/10=1 →
  highTwo (row11 p a b) 3 c.val=0 →
  highTwo (row13 p a b c d) 2 e.val=0 →
  highTwo (row15 p a b c d e f) 2 g.val=1 → False
noncomputable instance (p : Fin 19) (a b c d e f g : Fin 2) :
    Decidable (SmallGate p a b c d e f g) := by
  unfold SmallGate
  infer_instance

theorem small_at_9 : ∀ a b c d e f g : Fin 2,
    SmallGate (9 : Fin 19) a b c d e f g := by decide
theorem small_at_10 : ∀ a b c d e f g : Fin 2,
    SmallGate (10 : Fin 19) a b c d e f g := by decide
theorem small_at_11 : ∀ a b c d e f g : Fin 2,
    SmallGate (11 : Fin 19) a b c d e f g := by decide

theorem small_certificate (p : Fin 19) (a b c d e f g : Fin 2)
    (hp : p.val=9 ∨ p.val=10 ∨ p.val=11) : SmallGate p a b c d e f g := by
  rcases hp with h | h | h
  · have eq : p=(9 : Fin 19) := Fin.ext h
    subst p
    exact small_at_9 a b c d e f g
  · have eq : p=(10 : Fin 19) := Fin.ext h
    subst p
    exact small_at_10 a b c d e f g
  · have eq : p=(11 : Fin 19) := Fin.ext h
    subst p
    exact small_at_11 a b c d e f g

#print axioms small_at_9
#print axioms small_at_10
#print axioms small_at_11
#print axioms small_certificate
end W20ScalarT240.Terminal9FourNineSmall

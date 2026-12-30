import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal5ThreeNineSixth
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row6 (n m : Fin 19) (a : Fin 2) : List Nat :=
  (step 5 [7,10,3,9,n.val,m.val] a.val).take 6
def row7 (n m : Fin 19) (a b : Fin 2) : List Nat :=
  (step 6 (row6 n m a) b.val).take 6
def row8 (n m : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 7 (row7 n m a b) c.val).take 6
def row9 (n m : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 8 (row8 n m a b c) d.val).take 5

def AllowedFifth (n : Nat) : Prop := n=9 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14
def SixthResult (n m : Nat) : Prop :=
  (n=9 → 9≤m ∧ m≤14) ∧
  (n=11 → m≠1) ∧
  (n=12 → m≤9) ∧
  (n=13 → m=2 ∨ m=3 ∨ m=7 ∨ 9≤m) ∧
  (n=14 → m≤14)

def SixthGate (n m : Fin 19) (a b c d e : Fin 2) : Prop :=
  AllowedFifth n.val →
  (n.val+(m.val+a.val)/10)/10=1 →
  ((row6 n m a).getD 4 0+((row6 n m a).getD 5 0+b.val)/10)/10=0 →
  ((row7 n m a b).getD 4 0+((row7 n m a b).getD 5 0+c.val)/10)/10=1 →
  ((row9 n m a b c d).getD 3 0+((row9 n m a b c d).getD 4 0+e.val)/10)/10=1 →
  SixthResult n.val m.val
noncomputable instance (n m : Fin 19) (a b c d e : Fin 2) :
    Decidable (SixthGate n m a b c d e) := by
  unfold SixthGate AllowedFifth SixthResult
  infer_instance

theorem sixth_at_9 : ∀ m : Fin 19, ∀ a b c d e : Fin 2,
    SixthGate (9 : Fin 19) m a b c d e := by decide

theorem sixth_at_11 : ∀ m : Fin 19, ∀ a b c d e : Fin 2,
    SixthGate (11 : Fin 19) m a b c d e := by decide

theorem sixth_at_12 : ∀ m : Fin 19, ∀ a b c d e : Fin 2,
    SixthGate (12 : Fin 19) m a b c d e := by decide

theorem sixth_at_13 : ∀ m : Fin 19, ∀ a b c d e : Fin 2,
    SixthGate (13 : Fin 19) m a b c d e := by decide

theorem sixth_at_14 : ∀ m : Fin 19, ∀ a b c d e : Fin 2,
    SixthGate (14 : Fin 19) m a b c d e := by decide

theorem sixth_certificate (n m : Fin 19) (a b c d e : Fin 2) :
    SixthGate n m a b c d e := by
  intro hn
  rcases hn with h | h | h | h | h
  · have eq : n=(9 : Fin 19) := Fin.ext h
    subst n
    exact sixth_at_9 m a b c d e (by unfold AllowedFifth; decide)
  · have eq : n=(11 : Fin 19) := Fin.ext h
    subst n
    exact sixth_at_11 m a b c d e (by unfold AllowedFifth; decide)
  · have eq : n=(12 : Fin 19) := Fin.ext h
    subst n
    exact sixth_at_12 m a b c d e (by unfold AllowedFifth; decide)
  · have eq : n=(13 : Fin 19) := Fin.ext h
    subst n
    exact sixth_at_13 m a b c d e (by unfold AllowedFifth; decide)
  · have eq : n=(14 : Fin 19) := Fin.ext h
    subst n
    exact sixth_at_14 m a b c d e (by unfold AllowedFifth; decide)

#print axioms sixth_at_9
#print axioms sixth_at_11
#print axioms sixth_at_12
#print axioms sixth_at_13
#print axioms sixth_at_14
#print axioms sixth_certificate
end W20ScalarT240.Terminal5ThreeNineSixth

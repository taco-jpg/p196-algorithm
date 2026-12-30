import P196.W20ScalarT240.Terminal76BoundaryAlgebra
import P196.W20ScalarT240.Terminal21ThirteenLowFourthReduced

namespace W20ScalarT240.Terminal13SevenTenFuture
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option synthInstance.maxSize 8192

def row14 (a : Fin 2) : List Nat :=
  (step 13 [8,6,6,8,7,10] a.val).take 6
def row15 (a b : Fin 2) : List Nat :=
  (step 14 (row14 a) b.val).take 6
def row16 (a b c : Fin 2) : List Nat :=
  (step 15 (row15 a b) c.val).take 6
def row17 (a b c d : Fin 2) : List Nat :=
  (step 16 (row16 a b c) d.val).take 5

theorem early_trace : ∀ a b c d : Fin 2,
    row14 a=[17,12,12,16,15,a.val] ∧
    row15 a b=[8,11,6,10,13,6+a.val] ∧
    row16 a b c=[17,2,14,1,7,13+2*a.val+c.val] ∧
    row17 a b c d=[10,7,6,8,11+2*a.val+c.val] := by
  decide +kernel

def row18 (a c e : Fin 2) : List Nat :=
  (step 17 [10,7,6,8,11+2*a.val+c.val] e.val).take 5
def row19 (a c e f : Fin 2) : List Nat :=
  (step 18 (row18 a c e) f.val).take 5
def row20 (a c e f g : Fin 2) : List Nat :=
  (step 19 (row19 a c e f) g.val).take 5
def row21 (a c e f g h : Fin 2) : List Nat :=
  (step 20 (row20 a c e f g) h.val).take 4

theorem late_triples : ∀ a c e f g h : Fin 2,
    (row21 a c e f g h).take 3=[9,5,12] ∨
    (row21 a c e f g h).take 3=[9,5,13] := by
  decide +kernel

def Ports (a c e g v z : Nat) : Prop :=
  (a=0 ∧ c=0 ∧ e=1 ∧ g=0 ∧ v=6 ∧ z=0) ∨
  (a=0 ∧ c=0 ∧ e=1 ∧ g=1 ∧ v=7 ∧ z=0) ∨
  (a=0 ∧ c=1 ∧ e=0 ∧ g=0 ∧ v=8 ∧ z=1) ∨
  (a=1 ∧ c=0 ∧ e=1 ∧ g=1 ∧ v=6 ∧ z=0) ∨
  (a=1 ∧ c=1 ∧ e=0 ∧ g=0 ∧ v=7 ∧ z=0) ∨
  (a=1 ∧ c=1 ∧ e=0 ∧ g=1 ∧ v=8 ∧ z=1)

def LateGate (a c e f g h z : Fin 2) : Prop :=
  (row21 a c e f g h).take 3=[9,5,13] →
  Terminal21ThirteenLowFourth.ReducedFourthCover
    ((row21 a c e f g h).getD 3 0) z.val →
  row21 a c e f g h≠[9,5,13,9] →
  (a.val=0 → c.val=0 → e.val=1) →
  (row20 a c e f g=[12,15,9,3,10] → row21 a c e f g h≠[9,5,13,4]) →
  Ports a.val c.val e.val g.val ((row21 a c e f g h).getD 3 0) z.val

private theorem cell00 : ∀ e f g h z : Fin 2, LateGate 0 0 e f g h z := by
  unfold LateGate Ports Terminal21ThirteenLowFourth.ReducedFourthCover
  decide +kernel

private theorem cell01 : ∀ e f g h z : Fin 2, LateGate 0 1 e f g h z := by
  unfold LateGate Ports Terminal21ThirteenLowFourth.ReducedFourthCover
  decide +kernel

private theorem cell10 : ∀ e f g h z : Fin 2, LateGate 1 0 e f g h z := by
  unfold LateGate Ports Terminal21ThirteenLowFourth.ReducedFourthCover
  decide +kernel

private theorem cell11 : ∀ e f g h z : Fin 2, LateGate 1 1 e f g h z := by
  unfold LateGate Ports Terminal21ThirteenLowFourth.ReducedFourthCover
  decide +kernel

private theorem two_cases (a : Fin 2) : a=0 ∨ a=1 := by
  have small : a.val=0 ∨ a.val=1 := by omega
  rcases small with ha | ha
  · exact Or.inl (Fin.ext ha)
  · exact Or.inr (Fin.ext ha)

theorem certificate (a c e f g h z : Fin 2) : LateGate a c e f g h z := by
  rcases two_cases a with rfl | rfl
  · rcases two_cases c with rfl | rfl
    · exact cell00 e f g h z
    · exact cell01 e f g h z
  · rcases two_cases c with rfl | rfl
    · exact cell10 e f g h z
    · exact cell11 e f g h z

theorem ports_carry (a c e g v z : Nat) (p : Ports a c e g v z) : e+c=1 := by
  rcases p with p | p | p | p | p | p <;> omega

theorem ports_values (a c e g v z : Nat) (p : Ports a c e g v z) :
    (v=6 ∧ z=0) ∨ (v=7 ∧ z=0) ∨ (v=8 ∧ z=1) := by
  rcases p with p | p | p | p | p | p <;> omega

#print axioms early_trace
#print axioms late_triples
#print axioms certificate
#print axioms ports_carry
#print axioms ports_values
end W20ScalarT240.Terminal13SevenTenFuture

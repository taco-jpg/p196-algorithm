import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal17SixteenSeventh
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row18 (z : Fin 19) (a : Fin 2) : List Nat :=
  (step 17 [10,7,6,8,16,16,z.val] a.val).take 7
def row19 (z : Fin 19) (a b : Fin 2) : List Nat :=
  (step 18 (row18 z a) b.val).take 7
def row20 (z : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 19 (row19 z a b) c.val).take 7
def row21 (z : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 20 (row20 z a b c) d.val).take 6

def PairCover (z a : Nat) : Prop :=
  (z=8 ∧ a=1) ∨ (z=11 ∧ a=1) ∨ (z=14 ∧ a=0) ∨ (z=16 ∧ a=0)

def Profile (r z a b c d : Nat) (q18 q19 q20 q21 : List Nat) : Prop :=
  (r=0 ∧ z=8 ∧ a=1 ∧ c=1 ∧
    q18=[1,15,12,17,13,13,18] ∧ q19=[6,7,9,11,12,8,13] ∧
    q20=[12,15,9,3,5,18,7] ∧ q21=[9,5,13,8,14,16]) ∨
  (r=1 ∧ c=0 ∧ d=0 ∧ q20=[12,15,9,3,5,9,9] ∧ q21=[9,5,13,8,14,18] ∧
    ((z=11 ∧ a=1 ∧ q18=[1,15,12,17,13,14,4] ∧ q19=[6,7,9,11,12,9,9]) ∨
     (z=14 ∧ a=0 ∧ b=0 ∧ q18=[1,15,12,17,13,14,9] ∧ q19=[6,7,9,11,12,9,4]) ∨
     (z=16 ∧ a=0 ∧ q18=[1,15,12,17,13,14,13] ∧ q19=[6,7,9,11,12,9,9])))

set_option synthInstance.maxSize 8192 in
private instance (r z a b c d : Nat) (q18 q19 q20 q21 : List Nat) :
    Decidable (Profile r z a b c d q18 q19 q20 q21) := by
  unfold Profile
  infer_instance

def LowGate (z : Fin 19) (a b c d : Fin 2) : Prop :=
  (z.val+a.val)/10=0 →
  ((row19 z a b).getD 6 0+c.val)/10=1 →
  16≤(row21 z a b c d).getD 5 0 →
  Profile 0 z.val a.val b.val c.val d.val
    (row18 z a) (row19 z a b) (row20 z a b c) (row21 z a b c d)

private instance (z : Fin 19) (a b c d : Fin 2) : Decidable (LowGate z a b c d) := by
  unfold LowGate
  infer_instance

def HighGate (z : Fin 19) (a b c d : Fin 2) : Prop :=
  (z.val+a.val)/10=1 →
  ((row19 z a b).getD 6 0+c.val)/10=0 →
  ((row20 z a b c).getD 6 0+d.val)/10=0 →
  16≤(row21 z a b c d).getD 5 0 →
  Profile 1 z.val a.val b.val c.val d.val
    (row18 z a) (row19 z a b) (row20 z a b c) (row21 z a b c d)

private instance (z : Fin 19) (a b c d : Fin 2) : Decidable (HighGate z a b c d) := by
  unfold HighGate
  infer_instance

theorem low_certificate : ∀ z : Fin 19, ∀ a b c d : Fin 2, LowGate z a b c d := by
  decide +kernel

theorem high_certificate : ∀ z : Fin 19, ∀ a b c d : Fin 2, HighGate z a b c d := by
  decide +kernel

theorem profile_seventh_cover (r z a b c d : Nat) (q18 q19 q20 q21 : List Nat)
    (h : Profile r z a b c d q18 q19 q20 q21) : PairCover z a := by
  rcases h with h | h
  · exact Or.inl ⟨h.2.1,h.2.2.1⟩
  · rcases h.2.2.2.2.2 with h | h | h
    · exact Or.inr (Or.inl ⟨h.1,h.2.1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1,h.2.1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h.1,h.2.1⟩))

#print axioms low_certificate
#print axioms high_certificate
#print axioms profile_seventh_cover
end W20ScalarT240.Terminal17SixteenSeventh

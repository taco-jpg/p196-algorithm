import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal15TripleFuture
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row16 (k : Fin 2) (r : Fin 19) (a : Fin 2) : List Nat :=
  (step 15 [8,11+4*k.val,r.val] a.val).take 3
def row17 (k : Fin 2) (r : Fin 19) (a b : Fin 2) : List Nat :=
  (step 16 (row16 k r a) b.val).take 2

def TripleProfile (k r a b : Nat) (q16 q17 : List Nat) : Prop :=
  (k=0 ∧ r=2 ∧ a=0 ∧ q16=[17,2,5] ∧ q17=[10,7]) ∨
  (k=0 ∧ r=6 ∧ a=1 ∧ q16=[17,2,14] ∧ q17=[10,7]) ∨
  (k=1 ∧ r=9 ∧ a=1 ∧ q16=[17,11,0] ∧ q17=[10,2]) ∨
  (k=1 ∧ r=12 ∧ a=0 ∧ q16=[17,11,5] ∧ q17=[10,7]) ∨
  (k=1 ∧ r=14 ∧ a=0 ∧ b=1 ∧ q16=[17,11,9] ∧ q17=[10,2]) ∨
  (k=1 ∧ r=16 ∧ a=1 ∧ q16=[17,11,14] ∧ q17=[10,7])

private instance (k r a b : Nat) (q16 q17 : List Nat) :
    Decidable (TripleProfile k r a b q16 q17) := by
  unfold TripleProfile
  infer_instance

def Gate (k : Fin 2) (r : Fin 19) (a b : Fin 2) : Prop :=
  (r.val+a.val)/10=k.val →
  (row17 k r a b=[10,2] ∨ row17 k r a b=[10,7]) →
  TripleProfile k.val r.val a.val b.val (row16 k r a) (row17 k r a b)

private instance (k : Fin 2) (r : Fin 19) (a b : Fin 2) :
    Decidable (Gate k r a b) := by
  unfold Gate
  infer_instance

theorem certificate : ∀ k : Fin 2, ∀ r : Fin 19, ∀ a b : Fin 2,
    Gate k r a b := by
  decide +kernel

theorem profile_low_pair (k r a b : Nat) (q16 q17 : List Nat)
    (h : TripleProfile k r a b q16 q17) (hk : k=0) :
    q17=[10,7] ∧ ((r=2 ∧ a=0) ∨ (r=6 ∧ a=1)) := by
  rcases h with h | h | h | h | h | h <;> simp_all

theorem profile_third_cover (k r a b : Nat) (q16 q17 : List Nat)
    (h : TripleProfile k r a b q16 q17) :
    r=2 ∨ r=6 ∨ r=9 ∨ r=12 ∨ r=14 ∨ r=16 := by
  rcases h with h | h | h | h | h | h <;> omega

#print axioms certificate
#print axioms profile_low_pair
#print axioms profile_third_cover
end W20ScalarT240.Terminal15TripleFuture

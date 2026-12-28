import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal13LowFourth
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row14 (k : Fin 2) (v : Fin 19) (c : Fin 2) : List Nat :=
  (step 13 [8,6,1+5*k.val,v.val] c.val).take 4

def row15 (k : Fin 2) (v : Fin 19) (c d : Fin 2) : List Nat :=
  (step 14 (row14 k v c) d.val).take 4

def Profile (k v c d : Nat) (q14 q15 : List Nat) : Prop :=
  (k=0 ∧ v=13 ∧ c=1 ∧ q14=[17,12,3,7] ∧ q15=[8,11,6,10] ∧
    (q14.getD 3 0+d)/10=0) ∨
  (k=0 ∧ v=14 ∧ c=0 ∧ q14=[17,12,3,8] ∧ q15=[8,11,6,11] ∧
    (q14.getD 3 0+d)/10=0) ∨
  (k=0 ∧ v=18 ∧ c=0 ∧ q14=[17,12,3,16] ∧ q15=[8,11,6,10] ∧
    (q14.getD 3 0+d)/10=1) ∨
  (k=0 ∧ v=18 ∧ c=1 ∧ q14=[17,12,3,17] ∧ q15=[8,11,6,11] ∧
    (q14.getD 3 0+d)/10=1) ∨
  (k=1 ∧ v=3 ∧ c=1 ∧ q14=[17,12,12,7] ∧ q15=[8,11,6,10] ∧
    (q14.getD 3 0+d)/10=0) ∨
  (k=1 ∧ v=4 ∧ c=0 ∧ q14=[17,12,12,8] ∧ q15=[8,11,6,11] ∧
    (q14.getD 3 0+d)/10=0) ∨
  (k=1 ∧ v=8 ∧ c=0 ∧ q14=[17,12,12,16] ∧ q15=[8,11,6,10] ∧
    (q14.getD 3 0+d)/10=1) ∨
  (k=1 ∧ v=8 ∧ c=1 ∧ q14=[17,12,12,17] ∧ q15=[8,11,6,11] ∧
    (q14.getD 3 0+d)/10=1)

private instance (k v c d : Nat) (q14 q15 : List Nat) :
    Decidable (Profile k v c d q14 q15) := by
  unfold Profile
  infer_instance

def Gate (k : Fin 2) (v : Fin 19) (c d : Fin 2) : Prop :=
  (v.val+c.val)/10=1-k.val →
  ((row15 k v c d).getD 3 0=10 ∨ (row15 k v c d).getD 3 0=11 ∨
    (row15 k v c d).getD 3 0=15 ∨ (row15 k v c d).getD 3 0=16) →
  Profile k.val v.val c.val d.val (row14 k v c) (row15 k v c d)

private instance (k : Fin 2) (v : Fin 19) (c d : Fin 2) :
    Decidable (Gate k v c d) := by
  unfold Gate
  infer_instance

private theorem closed_certificate :
    ∀ k : Fin 2, ∀ v : Fin 19, ∀ c d : Fin 2, Gate k v c d := by
  decide +kernel

theorem certificate (k : Fin 2) (v : Fin 19) (c d : Fin 2)
    (cut : (v.val+c.val)/10=1-k.val)
    (fifteen : (row15 k v c d).getD 3 0=10 ∨ (row15 k v c d).getD 3 0=11 ∨
      (row15 k v c d).getD 3 0=15 ∨ (row15 k v c d).getD 3 0=16) :
    Profile k.val v.val c.val d.val (row14 k v c) (row15 k v c d) := by
  exact closed_certificate k v c d cut fifteen

theorem profile_fifteen_fourth (k v c d : Nat) (q14 q15 : List Nat)
    (profile : Profile k v c d q14 q15) :
    q15.getD 3 0=10 ∨ q15.getD 3 0=11 := by
  rcases profile with p | p | p | p | p | p | p | p <;>
    rcases p with ⟨_,_,_,_,h15,_⟩ <;> rw [h15] <;> decide

#print axioms certificate
#print axioms profile_fifteen_fourth
end W20ScalarT240.Terminal13LowFourth

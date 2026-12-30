import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal11ZeroFiveFifth
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def offset (j : Fin 3) : Nat := [0,2,7].getD j.val 0

def row12 (k : Fin 2) (j : Fin 3) (y : Fin 19) (a : Fin 2) : List Nat :=
  (step 11 [1,7,5*k.val,10*(1-k.val)+offset j,y.val] a.val).take 5

def row13 (k : Fin 2) (j : Fin 3) (y : Fin 19) (a b : Fin 2) : List Nat :=
  (step 12 (row12 k j y a) b.val).take 4

def row14 (k : Fin 2) (j : Fin 3) (y : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 13 (row13 k j y a b) c.val).take 4

def row15 (k : Fin 2) (j : Fin 3) (y : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 14 (row14 k j y a b c) d.val).take 4

def Profile (k j y a b c d : Nat) (q12 q13 q14 q15 : List Nat) : Prop :=
  (j=1 ∧ y=11 ∧ a=k ∧ q12=[3,14,1+9*k,5,3] ∧
    q13=[8,6,6,8] ∧ q14=[17,12,12,16+c] ∧ q15=[8,11,6,10+c] ∧
    (q14.getD 3 0+d)/10=1) ∨
  (j=1 ∧ y=15+k ∧ a=1-k ∧ q12=[3,14,1+9*k,5,12] ∧
    q13=[8,6,6,8] ∧ q14=[17,12,12,16+c] ∧ q15=[8,11,6,10+c] ∧
    (q14.getD 3 0+d)/10=1) ∨
  (j=2 ∧ y=1 ∧ a=k ∧ q12=[3,14,1+9*k,14,3] ∧
    q13=[8,6,6,8] ∧ q14=[17,12,12,16+c] ∧ q15=[8,11,6,10+c] ∧
    (q14.getD 3 0+d)/10=1) ∨
  (j=2 ∧ y=5+k ∧ a=1-k ∧ q12=[3,14,1+9*k,14,12] ∧
    q13=[8,6,6,8] ∧ q14=[17,12,12,16+c] ∧ q15=[8,11,6,10+c] ∧
    (q14.getD 3 0+d)/10=1) ∨
  (j=2 ∧ ((k=0 ∧ (y=4 ∨ y=9) ∧ a=0) ∨ (k=1 ∧ y=4 ∧ a=1)) ∧
    b=0 ∧ c=0 ∧ q12=[3,14,1+9*k,14,9] ∧
    q13=[8,6,6,4] ∧ q14=[17,12,12,8] ∧ q15=[8,11,6,11] ∧
    (q14.getD 3 0+d)/10=0)

private instance (k j y a b c d : Nat) (q12 q13 q14 q15 : List Nat) :
    Decidable (Profile k j y a b c d q12 q13 q14 q15) := by
  unfold Profile
  infer_instance

def Gate (k : Fin 2) (j : Fin 3) (y : Fin 19) (a b c d : Fin 2) : Prop :=
  (y.val+a.val)/10=(if j.val=1 then 1 else 0) →
  (row13 k j y a b).getD 2 0=(if j.val=0 then 1 else 6) →
  ((row13 k j y a b).getD 3 0+c.val)/10=(if j.val=0 then 1 else 0) →
  (row15 k j y a b c d=[8,11,6,10] ∨ row15 k j y a b c d=[8,11,6,11]) →
  Profile k.val j.val y.val a.val b.val c.val d.val
    (row12 k j y a) (row13 k j y a b) (row14 k j y a b c) (row15 k j y a b c d)

private instance (k : Fin 2) (j : Fin 3) (y : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate k j y a b c d) := by
  unfold Gate
  infer_instance

private theorem gate00 : ∀ y : Fin 19, ∀ a b c d : Fin 2, Gate 0 0 y a b c d := by
  decide +kernel
private theorem gate01 : ∀ y : Fin 19, ∀ a b c d : Fin 2, Gate 0 1 y a b c d := by
  decide +kernel
private theorem gate02 : ∀ y : Fin 19, ∀ a b c d : Fin 2, Gate 0 2 y a b c d := by
  decide +kernel
private theorem gate10 : ∀ y : Fin 19, ∀ a b c d : Fin 2, Gate 1 0 y a b c d := by
  decide +kernel
private theorem gate11 : ∀ y : Fin 19, ∀ a b c d : Fin 2, Gate 1 1 y a b c d := by
  decide +kernel
private theorem gate12 : ∀ y : Fin 19, ∀ a b c d : Fin 2, Gate 1 2 y a b c d := by
  decide +kernel

private theorem bit_cases : ∀ k : Fin 2, k=0 ∨ k=1 := by
  decide +kernel

private theorem index_cases : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by
  decide +kernel

theorem certificate (k : Fin 2) (j : Fin 3) (y : Fin 19) (a b c d : Fin 2)
    (cut11 : (y.val+a.val)/10=(if j.val=1 then 1 else 0))
    (third13 : (row13 k j y a b).getD 2 0=(if j.val=0 then 1 else 6))
    (cut13 : ((row13 k j y a b).getD 3 0+c.val)/10=(if j.val=0 then 1 else 0))
    (target15 : row15 k j y a b c d=[8,11,6,10] ∨
      row15 k j y a b c d=[8,11,6,11]) :
    Profile k.val j.val y.val a.val b.val c.val d.val
      (row12 k j y a) (row13 k j y a b) (row14 k j y a b c) (row15 k j y a b c d) := by
  rcases bit_cases k with rfl | rfl
  · rcases index_cases j with rfl | rfl | rfl
    · exact gate00 y a b c d cut11 third13 cut13 target15
    · exact gate01 y a b c d cut11 third13 cut13 target15
    · exact gate02 y a b c d cut11 third13 cut13 target15
  · rcases index_cases j with rfl | rfl | rfl
    · exact gate10 y a b c d cut11 third13 cut13 target15
    · exact gate11 y a b c d cut11 third13 cut13 target15
    · exact gate12 y a b c d cut11 third13 cut13 target15

theorem profile_offset_nonzero (k j y a b c d : Nat) (q12 q13 q14 q15 : List Nat)
    (profile : Profile k j y a b c d q12 q13 q14 q15) :
    j=1 ∨ j=2 := by
  rcases profile with p | p | p | p | p
  · exact Or.inl p.1
  · exact Or.inl p.1
  · exact Or.inr p.1
  · exact Or.inr p.1
  · exact Or.inr p.1

theorem profile_thirteen_fourth (k j y a b c d : Nat) (q12 q13 q14 q15 : List Nat)
    (profile : Profile k j y a b c d q12 q13 q14 q15) :
    q13.getD 3 0=8 ∨ q13.getD 3 0=4 := by
  rcases profile with p | p | p | p | p
  · rcases p with ⟨_,_,_,_,h13,_,_,_⟩
    rw [h13]
    decide
  · rcases p with ⟨_,_,_,_,h13,_,_,_⟩
    rw [h13]
    decide
  · rcases p with ⟨_,_,_,_,h13,_,_,_⟩
    rw [h13]
    decide
  · rcases p with ⟨_,_,_,_,h13,_,_,_⟩
    rw [h13]
    decide
  · rcases p with ⟨_,_,_,_,_,h13,_,_,_⟩
    rw [h13]
    decide

#print axioms certificate
#print axioms profile_offset_nonzero
#print axioms profile_thirteen_fourth
end W20ScalarT240.Terminal11ZeroFiveFifth

import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal21ThirteenLowFourth
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row22 (v : Fin 19) (a : Fin 2) : List Nat :=
  (step 21 [9,5,13,v.val] a.val).take 4
def row23 (v : Fin 19) (a b : Fin 2) : List Nat :=
  (step 22 (row22 v a) b.val).take 4
def row24 (v : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 23 (row23 v a b) c.val).take 4
def row25 (v : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 24 (row24 v a b c) d.val).take 3

def FourthCover (v a : Nat) : Prop :=
  (v=1 ∧ a=1) ∨ (v=2 ∧ a=0) ∨ (v=2 ∧ a=1) ∨
  (v=3 ∧ a=0) ∨ (v=4 ∧ a=0) ∨ (v=6 ∧ a=0) ∨
  (v=6 ∧ a=1) ∨ (v=7 ∧ a=0) ∨ (v=7 ∧ a=1) ∨
  (v=8 ∧ a=1) ∨ (v=9 ∧ a=0)

def Profile (v a b c d : Nat) (q22 q23 q24 q25 : List Nat) : Prop :=
  b≤1 ∧ c≤1 ∧ d≤1 ∧
  ((((v=1 ∧ a=1 ∧ q22=[18,11,6,4]) ∨
     (v=6 ∧ a=0 ∧ q22=[18,11,6,13])) ∧ c=1 ∧
      q23=[16,11,8,10] ∧ q24=[14,3,18,1] ∧ q25=[8,12,10]) ∨
   (((v=2 ∧ a=0 ∧ q22=[18,11,6,5]) ∨
     (v=6 ∧ a=1 ∧ q22=[18,11,6,14])) ∧ c=0 ∧
      q23=[16,11,8,11] ∧ q24=[14,3,18,2] ∧ q25=[8,12,11]) ∨
   (((v=2 ∧ a=1 ∧ q22=[18,11,6,6]) ∨
     (v=7 ∧ a=0 ∧ q22=[18,11,6,15])) ∧ c=1 ∧
      q23=[16,11,8,12] ∧ q24=[14,3,18,5] ∧ q25=[8,12,14]) ∨
   (((v=3 ∧ a=0 ∧ q22=[18,11,6,7]) ∨
     (v=7 ∧ a=1 ∧ q22=[18,11,6,16])) ∧
      q23=[16,11,8,13] ∧ q24=[14,3,18,6+c] ∧ q25=[8,12,15+c]) ∨
   (((v=4 ∧ a=0 ∧ b=0 ∧ q22=[18,11,6,9]) ∨
     (v=9 ∧ a=0 ∧ b=0 ∧ q22=[18,11,6,9]) ∨
     (v=8 ∧ a=1 ∧ q22=[18,11,6,18])) ∧
      q23=[16,11,8,15] ∧ q24=[14,3,18,10+c] ∧ q25=[8,12,10+c]))

set_option synthInstance.maxSize 4096 in
private noncomputable instance (v a b c d : Nat) (q22 q23 q24 q25 : List Nat) :
    Decidable (Profile v a b c d q22 q23 q24 q25) := by
  unfold Profile
  infer_instance

def Gate (v : Fin 19) (a b c d : Fin 2) : Prop :=
  (v.val+a.val)/10=0 →
  ((row23 v a b).getD 3 0+c.val)/10=1 →
  ((row25 v a b c d).getD 2 0=10 ∨
   (row25 v a b c d).getD 2 0=11 ∨
   (row25 v a b c d).getD 2 0=14 ∨
   (row25 v a b c d).getD 2 0=15 ∨
   (row25 v a b c d).getD 2 0=16) →
  Profile v.val a.val b.val c.val d.val
    (row22 v a) (row23 v a b) (row24 v a b c) (row25 v a b c d)

private noncomputable instance (v : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate v a b c d) := by
  unfold Gate
  infer_instance

theorem certificate : ∀ v : Fin 19, ∀ a b c d : Fin 2, Gate v a b c d := by
  decide +kernel

theorem step22_six : ∀ b : Fin 2,
    (step 22 [18,11,6] b.val).take 3=[16,11,8] := by
  decide +kernel

theorem profile_fourth_cover (v a b c d : Nat) (q22 q23 q24 q25 : List Nat)
    (h : Profile v a b c d q22 q23 q24 q25) : FourthCover v a := by
  unfold FourthCover
  rcases h.2.2.2 with p | p | p | p | p
  · rcases p.1 with s | s <;> omega
  · rcases p.1 with s | s <;> omega
  · rcases p.1 with s | s <;> omega
  · rcases p.1 with s | s <;> omega
  · rcases p.1 with s | s | s <;> omega

#print axioms certificate
#print axioms step22_six
#print axioms profile_fourth_cover
end W20ScalarT240.Terminal21ThirteenLowFourth

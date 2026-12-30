import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal21ElevenFourth
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row22 (v : Fin 19) (a : Fin 2) : List Nat :=
  (step 21 [9,5,11,v.val] a.val).take 4
def row23 (v : Fin 19) (a b : Fin 2) : List Nat :=
  (step 22 (row22 v a) b.val).take 4
def row24 (v : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 23 (row23 v a b) c.val).take 4
def row25 (v : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 24 (row24 v a b c) d.val).take 3

def FourthCover (v a : Nat) : Prop := (v=0 ∧ a=0) ∨ (v=4 ∧ a=1)

def Profile (v a b c d : Nat) (q22 q23 q24 q25 : List Nat) : Prop :=
  b≤1 ∧ c≤1 ∧ d≤1 ∧
  ((v=0 ∧ a=0 ∧ q22=[18,11,2,1]) ∨
   (v=4 ∧ a=1 ∧ q22=[18,11,2,10])) ∧
  q23=[16,11,4,3] ∧ q24=[14,3,9,6+c] ∧ q25=[8,12,15+c]

private instance (v a b c d : Nat) (q22 q23 q24 q25 : List Nat) :
    Decidable (Profile v a b c d q22 q23 q24 q25) := by
  unfold Profile
  infer_instance

def Gate (v : Fin 19) (a b c d : Fin 2) : Prop :=
  (v.val+a.val)/10=0 →
  ((row23 v a b).getD 3 0+c.val)/10=0 →
  ((row24 v a b c).getD 3 0+d.val)/10=0 →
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

theorem step22_two : ∀ b : Fin 2,
    (step 22 [18,11,2] b.val).take 3=[16,11,4] := by
  decide +kernel

theorem profile_fourth_cover (v a b c d : Nat) (q22 q23 q24 q25 : List Nat)
    (h : Profile v a b c d q22 q23 q24 q25) : FourthCover v a := by
  rcases h.2.2.2.1 with p | p
  · exact Or.inl ⟨p.1,p.2.1⟩
  · exact Or.inr ⟨p.1,p.2.1⟩

theorem profile_target_cover (v a b c d : Nat) (q22 q23 q24 q25 : List Nat)
    (h : Profile v a b c d q22 q23 q24 q25) :
    q25.getD 2 0=15 ∨ q25.getD 2 0=16 := by
  have cb : c≤1 := h.2.1
  have value : q25.getD 2 0=15+c :=
    congrArg (fun q : List Nat => q.getD 2 0) h.2.2.2.2.2.2
  omega

#print axioms certificate
#print axioms step22_two
#print axioms profile_fourth_cover
#print axioms profile_target_cover
end W20ScalarT240.Terminal21ElevenFourth

import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal57SevenFourthFifth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row58 (z : Fin 19) (a : Fin 2) : List Nat :=
  (step 57 [8,9,7,7,z.val] a.val).take 5
def row59 (z : Fin 19) (a b : Fin 2) : List Nat :=
  (step 58 (row58 z a) b.val).take 5
def row60 (z : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 59 (row59 z a b) c.val).take 5
def row61 (z : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 60 (row60 z a b c) d.val).take 4

private def Arm0 (z a b c : Nat) (q58 q59 q60 q61 : List Nat) : Prop :=
  (z=9 ∨ z=14) ∧ a=1 ∧
  q58=[16,18,14,15,9] ∧ q59=[15,16,14,11,5+b] ∧
  q60=[11,14,10,3,11+2*b+c] ∧ q61=[7,6,4,4+2*b+c]
private def Arm1 (z a b c : Nat) (q58 q59 q60 q61 : List Nat) : Prop :=
  z=10 ∧ a=0 ∧
  q58=[16,18,14,15,0] ∧ q59=[15,16,14,11,6] ∧
  q60=[11,14,10,3,13+c] ∧ q61=[7,6,4,6+c]
private def Arm2 (z a b c : Nat) (q58 q59 q60 q61 : List Nat) : Prop :=
  ((z=10 ∧ a=1) ∨ (z=15 ∧ a=0)) ∧ c=0 ∧
  q58=[16,18,14,15,10-9*a] ∧ q59=[15,16,14,11,7] ∧
  q60=[11,14,10,3,15] ∧ q61=[7,6,4,8]

/-- Complete correlated rows; the source57 and source58/59 inlets remain
separate, and the source60 inlet has no additional restriction. -/
def Profile (z a b c : Nat) (q58 q59 q60 q61 : List Nat) : Prop :=
  Arm0 z a b c q58 q59 q60 q61 ∨
  Arm1 z a b c q58 q59 q60 q61 ∨
  Arm2 z a b c q58 q59 q60 q61

set_option synthInstance.maxSize 4096 in
private noncomputable instance (z a b c : Nat) (q58 q59 q60 q61 : List Nat) :
    Decidable (Arm0 z a b c q58 q59 q60 q61) := by unfold Arm0; infer_instance
set_option synthInstance.maxSize 4096 in
private noncomputable instance (z a b c : Nat) (q58 q59 q60 q61 : List Nat) :
    Decidable (Arm1 z a b c q58 q59 q60 q61) := by unfold Arm1; infer_instance
set_option synthInstance.maxSize 4096 in
private noncomputable instance (z a b c : Nat) (q58 q59 q60 q61 : List Nat) :
    Decidable (Arm2 z a b c q58 q59 q60 q61) := by unfold Arm2; infer_instance
set_option synthInstance.maxSize 4096 in
private noncomputable instance (z a b c : Nat) (q58 q59 q60 q61 : List Nat) :
    Decidable (Profile z a b c q58 q59 q60 q61) := by unfold Profile; infer_instance

private def Gate (z : Fin 19) (a b c d : Fin 2) : Prop :=
  (z.val+a.val)/10=1 →
  (row61 z a b c d).take 3=[7,6,4] →
  (row61 z a b c d).getD 3 0≤8 →
  ((row59 z a b).getD 4 0+c.val)/10=0 ∧
  ((row60 z a b c).getD 4 0+d.val)/10=1 ∧
  Profile z.val a.val b.val c.val
    (row58 z a) (row59 z a b) (row60 z a b c) (row61 z a b c d)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (z : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate z a b c d) := by unfold Gate; infer_instance

/-- This new implication has 19*2^4 closed inputs. -/
private theorem checked : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate z a b c d := by
  decide +kernel

theorem certificate (z : Fin 19) (a b c d : Fin 2)
    (cut57 : (z.val+a.val)/10=1)
    (entry61 : (row61 z a b c d).take 3=[7,6,4])
    (upper61 : (row61 z a b c d).getD 3 0≤8) :
    ((row59 z a b).getD 4 0+c.val)/10=0 ∧
    ((row60 z a b c).getD 4 0+d.val)/10=1 ∧
    Profile z.val a.val b.val c.val
      (row58 z a) (row59 z a b) (row60 z a b c) (row61 z a b c d) :=
  checked z a b c d cut57 entry61 upper61

theorem profile_pairs (z a b c : Nat) (q58 q59 q60 q61 : List Nat)
    (p : Profile z a b c q58 q59 q60 q61) :
    (z,a)∈[(9,1),(10,0),(10,1),(14,1),(15,0)] := by
  rcases p with p | p | p
  · have aa := p.2.1
    rcases p.1 with rfl | rfl <;> rw [aa] <;> decide
  · rcases p with ⟨rfl,rfl,_⟩
    decide
  · rcases p.1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

theorem profile_nine_rows (z a b c : Nat) (q58 q59 q60 q61 : List Nat)
    (p : Profile z a b c q58 q59 q60 q61) (hz : z=9) :
    a=1 ∧ q58=[16,18,14,15,9] ∧ q59=[15,16,14,11,5+b] ∧
      q60=[11,14,10,3,11+2*b+c] ∧ q61=[7,6,4,4+2*b+c] := by
  rcases p with p | p | p
  · exact p.2
  · have zz := p.1
    omega
  · rcases p.1 with ⟨zz,_⟩ | ⟨zz,_⟩ <;> omega

#print axioms certificate
#print axioms profile_pairs
#print axioms profile_nine_rows
end W20ScalarT240.Terminal57SevenFourthFifth

import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal61SixFourFourth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row62 (r : Fin 19) (a : Fin 2) : List Nat :=
  (step 61 [7,6,4,r.val] a.val).take 4
def row63 (r : Fin 19) (a b : Fin 2) : List Nat :=
  (step 62 (row62 r a) b.val).take 4
def row64 (r : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 63 (row63 r a b) c.val).take 4
def row65 (r : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 64 (row64 r a b c) d.val).take 3

private def Arm0 (r a c h : Nat) (q62 q63 q64 q65 : List Nat) : Prop :=
  ((r=1 ∧ a=0) ∨ (r=5 ∧ a=1)) ∧ c=0 ∧ h=0 ∧
  q62=[15,12,8,2+9*a] ∧ q63=[7,9,11,10] ∧
  q64=[15,9,3,1] ∧ q65=[5,13,4]
private def Arm1 (r a c h : Nat) (q62 q63 q64 q65 : List Nat) : Prop :=
  ((r=1 ∧ a=1) ∨ (r=6 ∧ a=0)) ∧ c≤1 ∧ h=0 ∧
  q62=[15,12,8,12-9*a] ∧ q63=[7,9,11,11] ∧
  q64=[15,9,3,3+c] ∧ q65=[5,13,6+c]
private def Arm2 (r a c h : Nat) (q62 q63 q64 q65 : List Nat) : Prop :=
  ((r=2 ∧ a=0) ∨ (r=6 ∧ a=1)) ∧ c=0 ∧ h=0 ∧
  q62=[15,12,8,4+9*a] ∧ q63=[7,9,11,12] ∧
  q64=[15,9,3,5] ∧ q65=[5,13,8]
private def Arm3 (r a c h : Nat) (q62 q63 q64 q65 : List Nat) : Prop :=
  ((r=3 ∧ a=0) ∨ (r=7 ∧ a=1)) ∧ c=1 ∧ h=1 ∧
  q62=[15,12,8,6+9*a] ∧ q63=[7,9,11,14] ∧
  q64=[15,9,3,10] ∧ q65=[5,13,4]
private def Arm4 (r a c h : Nat) (q62 q63 q64 q65 : List Nat) : Prop :=
  ((r=3 ∧ a=1) ∨ (r=8 ∧ a=0)) ∧ c=1 ∧ h=1 ∧
  q62=[15,12,8,16-9*a] ∧ q63=[7,9,11,15] ∧
  q64=[15,9,3,12] ∧ q65=[5,13,6]
private def Arm5 (r a c h : Nat) (q62 q63 q64 q65 : List Nat) : Prop :=
  ((r=4 ∧ a=0) ∨ (r=8 ∧ a=1)) ∧ c≤1 ∧ h=1 ∧
  q62=[15,12,8,8+9*a] ∧ q63=[7,9,11,16] ∧
  q64=[15,9,3,13+c] ∧ q65=[5,13,7+c]

/-- The cut64-three alternatives remain correlated with every complete row.
The four cut4 inputs are separate; b and d receive no extra restriction. -/
def Profile (r a c h : Nat) (q62 q63 q64 q65 : List Nat) : Prop :=
  Arm0 r a c h q62 q63 q64 q65 ∨ Arm1 r a c h q62 q63 q64 q65 ∨
  Arm2 r a c h q62 q63 q64 q65 ∨ Arm3 r a c h q62 q63 q64 q65 ∨
  Arm4 r a c h q62 q63 q64 q65 ∨ Arm5 r a c h q62 q63 q64 q65

set_option synthInstance.maxSize 4096 in
private noncomputable instance (r a c h : Nat) (q62 q63 q64 q65 : List Nat) :
    Decidable (Arm0 r a c h q62 q63 q64 q65) := by unfold Arm0; infer_instance
set_option synthInstance.maxSize 4096 in
private noncomputable instance (r a c h : Nat) (q62 q63 q64 q65 : List Nat) :
    Decidable (Arm1 r a c h q62 q63 q64 q65) := by unfold Arm1; infer_instance
set_option synthInstance.maxSize 4096 in
private noncomputable instance (r a c h : Nat) (q62 q63 q64 q65 : List Nat) :
    Decidable (Arm2 r a c h q62 q63 q64 q65) := by unfold Arm2; infer_instance
set_option synthInstance.maxSize 4096 in
private noncomputable instance (r a c h : Nat) (q62 q63 q64 q65 : List Nat) :
    Decidable (Arm3 r a c h q62 q63 q64 q65) := by unfold Arm3; infer_instance
set_option synthInstance.maxSize 4096 in
private noncomputable instance (r a c h : Nat) (q62 q63 q64 q65 : List Nat) :
    Decidable (Arm4 r a c h q62 q63 q64 q65) := by unfold Arm4; infer_instance
set_option synthInstance.maxSize 4096 in
private noncomputable instance (r a c h : Nat) (q62 q63 q64 q65 : List Nat) :
    Decidable (Arm5 r a c h q62 q63 q64 q65) := by unfold Arm5; infer_instance
set_option synthInstance.maxSize 4096 in
private noncomputable instance (r a c h : Nat) (q62 q63 q64 q65 : List Nat) :
    Decidable (Profile r a c h q62 q63 q64 q65) := by unfold Profile; infer_instance

private def Gate (r : Fin 19) (a b c d : Fin 2) : Prop :=
  (r.val+a.val)/10=0 →
  (row65 r a b c d).take 2=[5,13] →
  (row65 r a b c d).getD 2 0∈[1,2,4,6,7,8] →
  ((row63 r a b).getD 3 0+c.val)/10=1 ∧
    Profile r.val a.val c.val (((row64 r a b c).getD 3 0+d.val)/10)
      (row62 r a) (row63 r a b) (row64 r a b c) (row65 r a b c d)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (r : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate r a b c d) := by unfold Gate; infer_instance

/-- Only this new 19*2^4 finite implication is decided. -/
private theorem checked : ∀ r : Fin 19, ∀ a b c d : Fin 2, Gate r a b c d := by
  decide +kernel

theorem certificate (r : Fin 19) (a b c d : Fin 2)
    (cut61 : (r.val+a.val)/10=0)
    (pair65 : (row65 r a b c d).take 2=[5,13])
    (third65 : (row65 r a b c d).getD 2 0∈[1,2,4,6,7,8]) :
    ((row63 r a b).getD 3 0+c.val)/10=1 ∧
      Profile r.val a.val c.val (((row64 r a b c).getD 3 0+d.val)/10)
        (row62 r a) (row63 r a b) (row64 r a b c) (row65 r a b c d) :=
  checked r a b c d cut61 pair65 third65

theorem profile_pairs (r a c h : Nat) (q62 q63 q64 q65 : List Nat)
    (p : Profile r a c h q62 q63 q64 q65) :
    (r,a)∈[(1,0),(1,1),(2,0),(3,0),(3,1),(4,0),
      (5,1),(6,0),(6,1),(7,1),(8,0),(8,1)] := by
  rcases p with p | p | p | p | p | p
  all_goals rcases p.1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

theorem profile_cut_pairs (r a c h : Nat) (q62 q63 q64 q65 : List Nat)
    (p : Profile r a c h q62 q63 q64 q65) :
    (h=0 → (r,a)∈[(1,0),(1,1),(2,0),(5,1),(6,0),(6,1)]) ∧
    (h=1 → (r,a)∈[(3,0),(3,1),(4,0),(7,1),(8,0),(8,1)]) := by
  rcases p with p | p | p | p | p | p
  all_goals
    have hh := p.2.2.1
    rcases p.1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals simp [hh]

/-- The preliminary cut64-three-zero-only cover would omit this local
image. This is a finite transport example, not an actual caps witness. -/
theorem higher_cut_example :
    row62 3 0=[15,12,8,6] ∧ row63 3 0 0=[7,9,11,14] ∧
    row64 3 0 0 1=[15,9,3,10] ∧ row65 3 0 0 1 0=[5,13,4] ∧
    ((row64 3 0 0 1).getD 3 0+0)/10=1 := by
  decide +kernel

#print axioms certificate
#print axioms profile_pairs
#print axioms profile_cut_pairs
#print axioms higher_cut_example
end W20ScalarT240.Terminal61SixFourFourth

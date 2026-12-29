import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal69Third
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row70 (u : Fin 2) (z : Fin 19) (a : Fin 2) : List Nat :=
  (step 69 [12,10+4*u.val,z.val] a.val).take 3
def row71 (u : Fin 2) (z : Fin 19) (a b : Fin 2) : List Nat :=
  (step 70 (row70 u z a) b.val).take 3
def row72 (u : Fin 2) (z : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 71 (row71 u z a b) c.val).take 3
def row73 (u : Fin 2) (z : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 72 (row72 u z a b c) d.val).take 2

/-- Full three-cell rows, their actual two-cell return, and the two
intermediate cut2 values remain correlated with the four separate cut3s. -/
def Profile (u z a b c d : Nat) (q70 q71 q72 q73 : List Nat) : Prop :=
  z=1+10*u+4*a+2*c ∧
  q70=[5,1+9*u,3+9*a+4*c] ∧
  q71=[13,6,4+4*c] ∧
  q72=[7,13,8+9*c] ∧
  q73=[11,12] ∧
  (q70.getD 2 0+b)/10=a ∧
  (q72.getD 2 0+d)/10=c

private instance (u z a b c d : Nat) (q70 q71 q72 q73 : List Nat) :
    Decidable (Profile u z a b c d q70 q71 q72 q73) := by
  unfold Profile
  infer_instance

def Gate (u : Fin 2) (z : Fin 19) (a b c d : Fin 2) : Prop :=
  (z.val+a.val)/10=u.val →
  ((row71 u z a b).getD 2 0+c.val)/10=0 →
  row73 u z a b c d=[11,12] →
  Profile u.val z.val a.val b.val c.val d.val
    (row70 u z a) (row71 u z a b) (row72 u z a b c) (row73 u z a b c d)

private noncomputable instance (u : Fin 2) (z : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate u z a b c d) := by
  unfold Gate
  infer_instance

private theorem checked_zero : ∀ z : Fin 19, ∀ a b c d : Fin 2,
    Gate 0 z a b c d := by
  decide +kernel

private theorem checked_one : ∀ z : Fin 19, ∀ a b c d : Fin 2,
    Gate 1 z a b c d := by
  decide +kernel

/-- Two new304-cell implications consume the established source cut2,
phase71 cut2zero, and the SAME destination73 pair. -/
theorem certificate (u : Fin 2) (z : Fin 19) (a b c d : Fin 2) :
    Gate u z a b c d := by
  have hu : u.val=0 ∨ u.val=1 := by have h := u.isLt; omega
  rcases hu with hu | hu
  · have h : u=(0 : Fin 2) := Fin.ext hu
    rw [h]
    exact checked_zero z a b c d
  · have h : u=(1 : Fin 2) := Fin.ext hu
    rw [h]
    exact checked_one z a b c d

theorem selected_values (u a c : Fin 2) (z : Nat)
    (h : z=1+10*u.val+4*a.val+2*c.val) :
    z∈[1,3,5,7,11,13,15,17] := by
  have check : ∀ u a c : Fin 2,
      1+10*u.val+4*a.val+2*c.val∈[1,3,5,7,11,13,15,17] := by
    decide +kernel
  rw [h]
  exact check u a c

#print axioms certificate
#print axioms selected_values
end W20ScalarT240.Terminal69Third

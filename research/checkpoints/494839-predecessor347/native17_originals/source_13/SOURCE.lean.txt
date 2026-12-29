import P196.W20ScalarT240.Terminal49HighTenElevenAlgebra

namespace W20ScalarT240.Terminal49HighTenElevenSixth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

def row50 (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 49 [10,3,9,13,9,x.val] a.val).take 6
def row51 (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 50 (row50 x a) b.val).take 6
def row52 (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 51 (row51 x a b) c.val).take 6
def row53 (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 52 (row52 x a b c) 0).take 5

def Port (x a b c : Nat) : Prop :=
  (x=14 ∧ a=0 ∧ b=0 ∧ c=1) ∨ (x=18 ∧ a=1 ∧ c=1)
def Profile (x : Fin 19) (a b c : Fin 2) : Prop :=
  Port x.val a.val b.val c.val ∧
  row51 x a b=[6,8,17,16,7,9] ∧
  row52 x a b c=[13,17,15,13,16,9] ∧
  row53 x a b c=[12,14,10,11,6]

private def Gate (x : Fin 19) (a b c : Fin 2) : Prop :=
  (x.val+a.val)/10=1 →
  ((row51 x a b).getD 5 0+c.val)/10=1 →
  (row50 x a).take 5=[0,8,9,7,0] →
  (row51 x a b).take 5=[6,8,17,16,7] →
  (row52 x a b c).take 5=[13,17,15,13,16] →
  (row52 x a b c).getD 5 0=9 →
  Profile x a b c

set_option synthInstance.maxSize 4096 in
private instance (x : Fin 19) (a b c : Fin 2) : Decidable (Gate x a b c) := by
  unfold Gate Profile Port
  infer_instance

/-- A new sixth-column lift, with the same actual52 cut6 fixed to zero.
No global existence claim is made by this finite implication. -/
theorem certificate : ∀ x : Fin 19, ∀ a b c : Fin 2, Gate x a b c := by
  decide +kernel

theorem port_cut51 (x a b c : Nat) (h : Port x a b c) : c=1 := by
  rcases h with h | h
  · exact h.2.2.2
  · exact h.2.2

#print axioms certificate
#print axioms port_cut51
end W20ScalarT240.Terminal49HighTenElevenSixth

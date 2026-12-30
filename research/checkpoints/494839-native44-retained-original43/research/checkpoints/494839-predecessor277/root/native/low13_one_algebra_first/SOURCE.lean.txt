import P196.W20ScalarT240.Terminal76BoundaryAlgebra

/-! New bounded column identities for the low13 fifth-one branch.
Each suffix bit remains separate. No saved query is evaluated. -/
namespace W20ScalarT240.Terminal13LowOne
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def middle15 (z : Fin 19) (a : Fin 2) : List Nat :=
  (step 14 [17,12,12,16,3,z.val] a.val).take 6
def middle16 (z : Fin 19) (a b : Fin 2) : List Nat :=
  (step 15 (middle15 z a) b.val).take 6
def middle17 (z : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 16 (middle16 z a b) c.val).take 5

def Gate (z : Fin 19) (a b c d : Fin 2) : Prop :=
  ((middle15 z a).getD 5 0+b.val)/10=1 →
  ((middle17 z a b c).getD 4 0+d.val)/10=1 →
  z.val=9 ∧ a.val=1

private instance (z : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate z a b c d) := by
  unfold Gate
  infer_instance

theorem sixth_necessity : ∀ z : Fin 19, ∀ a b c d : Fin 2,
    Gate z a b c d := by
  decide +kernel

theorem middle_zero_trace : ∀ c : Fin 2,
    middle15 9 1=[8,11,6,10,10,13] ∧
    middle16 9 1 0=[17,2,14,1,2,7] ∧
    middle17 9 1 0 c=[10,7,6,3,9] := by
  decide +kernel

def row18 : List Nat :=
  (step 17 [10,7,6,3,9] 1).take 5
def row19 (b : Fin 2) : List Nat :=
  (step 18 row18 b.val).take 5
def row20 (b c : Fin 2) : List Nat :=
  (step 19 (row19 b) c.val).take 5
def row21 (b c d : Fin 2) : List Nat :=
  (step 20 (row20 b c) d.val).take 4

theorem seventeen_trace : ∀ b c d : Fin 2,
    row18=[1,15,12,7,9] ∧
    row19 b=[6,7,9,10,16+b.val] ∧
    row20 b c=[12,15,9,1,13+2*b.val+c.val] ∧
    row21 b c d=[9,5,11,5+2*b.val+c.val] := by
  decide +kernel

#print axioms sixth_necessity
#print axioms middle_zero_trace
#print axioms seventeen_trace
end W20ScalarT240.Terminal13LowOne

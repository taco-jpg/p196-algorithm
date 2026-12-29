import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal69OneFourth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row70 (w : Fin 19) (a : Fin 2) : List Nat :=
  (step 69 [12,10,1,w.val] a.val).take 4
def row71 (w : Fin 19) (a b : Fin 2) : List Nat :=
  (step 70 (row70 w a) b.val).take 4
def row72 (w : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 71 (row71 w a b) c.val).take 4
def row73 (w : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 72 (row72 w a b c) d.val).take 3

def Selected (w z : Nat) : Prop :=
  (w=0 ∧ z∈[14,15,16,17,18]) ∨
  (w=1 ∧ z∈[9,10,11,12]) ∨
  (w=2 ∧ z∈[13,14,15,16]) ∨
  (w=3 ∧ z=17) ∨
  (w=5 ∧ z∈[9,10,16,17,18]) ∨
  (w=6 ∧ z∈[11,12,13,14]) ∨
  (w=7 ∧ z∈[15,16,17])

private def Gate (w : Fin 19) (a b c d : Fin 2) : Prop :=
  (w.val+a.val)/10=0 →
  ((row71 w a b).getD 3 0+c.val)/10=0 →
  (row73 w a b c d).take 2=[11,12] →
  Selected w.val ((row73 w a b c d).getD 2 0)

private noncomputable instance (w : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate w a b c d) := by
  unfold Gate Selected
  infer_instance

private theorem checked : ∀ w : Fin 19, ∀ a b c d : Fin 2, Gate w a b c d := by
  decide +kernel

theorem certificate (w : Fin 19) (a b c d : Fin 2)
    (first : (w.val+a.val)/10=0)
    (third : ((row71 w a b).getD 3 0+c.val)/10=0)
    (future : (row73 w a b c d).take 2=[11,12]) :
    Selected w.val ((row73 w a b c d).getD 2 0) :=
  checked w a b c d first third future

theorem source_values (w z : Nat) (h : Selected w z) :
    w∈[0,1,2,3,5,6,7] := by
  rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ |
    ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp

theorem independent_even_port_counterexample :
    row70 2 0=[5,1,3,4] ∧ row71 2 0 0=[13,6,4,7] ∧
    row72 2 0 0 0=[7,13,8,14] ∧ row73 2 0 0 0 0=[11,12,13] ∧
    ((row71 2 0 0).getD 3 0+0)/10=0 ∧
    ((row72 2 0 0 0).getD 3 0+0)/10=1 := by
  decide +kernel

#print axioms certificate
#print axioms source_values
#print axioms independent_even_port_counterexample
end W20ScalarT240.Terminal69OneFourth

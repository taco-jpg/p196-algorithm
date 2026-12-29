import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal33TwoElevenFifth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row34 (w : Fin 19) (a : Fin 2) : List Nat :=
  (step 33 [10,1,2,11,w.val] a.val).take 5
def row35 (w : Fin 19) (a b : Fin 2) : List Nat :=
  (step 34 (row34 w a) b.val).take 5
def row36 (w : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 35 (row35 w a b) c.val).take 5
def row37 (w : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 36 (row36 w a b c) d.val).take 4

def Selected (w a z e : Nat) : Prop :=
  ((w=4 ∧ a=0) ∨ (w=8 ∧ a=1) ∨ (w=9 ∧ a=0)) ∧
  z∈[9,10,11] ∧ (z=9 → e=1) ∧ (w=8 → z=9)

private def Gate (w : Fin 19) (a b c d e : Fin 2) : Prop :=
  (w.val+a.val)/10=0 →
  ((row35 w a b).getD 4 0+c.val)/10=1 →
  ((row37 w a b c d).getD 3 0+e.val)/10=1 →
  (row37 w a b c d).take 3=[12,15,13] →
  Selected w.val a.val ((row37 w a b c d).getD 3 0) e.val

private noncomputable instance (w : Fin 19) (a b c d e : Fin 2) :
    Decidable (Gate w a b c d e) := by
  unfold Gate Selected
  infer_instance

private theorem checked : ∀ w : Fin 19, ∀ a b c d e : Fin 2, Gate w a b c d e := by
  decide +kernel

theorem certificate (w : Fin 19) (a b c d e : Fin 2)
    (first : (w.val+a.val)/10=0)
    (third : ((row35 w a b).getD 4 0+c.val)/10=1)
    (bridge : ((row37 w a b c d).getD 3 0+e.val)/10=1)
    (future : (row37 w a b c d).take 3=[12,15,13]) :
    Selected w.val a.val ((row37 w a b c d).getD 3 0) e.val :=
  checked w a b c d e first third bridge future

theorem source_values (w a z e : Nat) (p : Selected w a z e) : w∈[4,8,9] := by
  rcases p.1 with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp

theorem eight_bridge (w a z e : Nat) (p : Selected w a z e) (hw : w=8) :
    z=9 ∧ e=1 := by
  have hz := p.2.2.2 hw
  exact ⟨hz,p.2.2.1 hz⟩

#print axioms certificate
#print axioms source_values
#print axioms eight_bridge
end W20ScalarT240.Terminal33TwoElevenFifth

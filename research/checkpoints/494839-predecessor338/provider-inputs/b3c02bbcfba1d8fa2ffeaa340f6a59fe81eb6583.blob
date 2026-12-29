import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal53SevenReturn
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row54 (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 53 [12,10,7,x.val] a.val).take 4
def row55 (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 54 (row54 x a) b.val).take 4
def row56 (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 55 (row55 x a b) c.val).take 4
def row57 (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 56 (row56 x a b c) d.val).take 3

/-- Source fourth/cut4, phase55 cut4, phase56 fourth, phase57 third. -/
def Selection (x a c w z : Nat) : Prop :=
  (x,a,c,w,z) ∈ [(1,1,1,9,5),(2,0,1,1,7),(4,0,1,9,5),
    (6,0,1,9,5),(6,1,1,1,7),(8,1,1,9,5),(9,0,0,10,7)]

private def Gate (x : Fin 19) (a b c d : Fin 2) : Prop :=
  (x.val+a.val)/10=0 →
  ((row55 x a b).getD 3 0+c.val)/10=1 →
  (row57 x a b c d).getD 2 0∈[0,1,2,3,5,7] →
  Selection x.val a.val c.val ((row56 x a b c).getD 3 0)
    ((row57 x a b c d).getD 2 0) ∧
  ((row56 x a b c).getD 3 0=9 → d.val=0) ∧
  (row54 x a).take 3=[5,1,15] ∧
  (row55 x a b).take 3=[7,6,7] ∧
  (row56 x a b c).take 3=[14,12,15] ∧
  (row57 x a b c d).take 2=[8,9]

set_option synthInstance.maxSize 8192 in
private noncomputable instance (x : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate x a b c d) := by
  unfold Gate Selection
  infer_instance

private theorem finite_gate : ∀ x : Fin 19, ∀ a b c d : Fin 2, Gate x a b c d := by
  decide +kernel

theorem certificate (x : Fin 19) (a b c d : Fin 2)
    (first : (x.val+a.val)/10=0)
    (middle : ((row55 x a b).getD 3 0+c.val)/10=1)
    (later : (row57 x a b c d).getD 2 0∈[0,1,2,3,5,7]) :
    Selection x.val a.val c.val ((row56 x a b c).getD 3 0)
      ((row57 x a b c d).getD 2 0) ∧
    ((row56 x a b c).getD 3 0=9 → d.val=0) ∧
    (row54 x a).take 3=[5,1,15] ∧
    (row55 x a b).take 3=[7,6,7] ∧
    (row56 x a b c).take 3=[14,12,15] ∧
    (row57 x a b c d).take 2=[8,9] :=
  finite_gate x a b c d first middle later

theorem selected_values (x a c w z : Nat) (h : Selection x a c w z) :
    x∈[1,2,4,6,8,9] ∧ w∈[1,9,10] ∧ (z=5 ∨ z=7) := by
  simp only [Selection,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  all_goals decide

theorem nine_of_selection (x a c w z : Nat) (h : Selection x a c w z)
    (hw : w=9) : c=1 ∧ z=5 := by
  simp only [Selection,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  all_goals simp_all

#print axioms certificate
#print axioms selected_values
#print axioms nine_of_selection
end W20ScalarT240.Terminal53SevenReturn

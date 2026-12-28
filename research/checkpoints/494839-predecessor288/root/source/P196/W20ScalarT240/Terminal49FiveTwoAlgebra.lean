import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal49FiveTwo
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row50 (y : Nat) (z : Fin 19) (e : Fin 2) : List Nat :=
  (step 49 [10,6,5,y,z.val] e.val).take 5
def row51 (y : Nat) (z : Fin 19) (e f : Fin 2) : List Nat :=
  (step 50 (row50 y z e) f.val).take 5
def row52 (y : Nat) (z : Fin 19) (e f g : Fin 2) : List Nat :=
  (step 51 (row51 y z e f) g.val).take 5
def row53 (y : Nat) (z : Fin 19) (e f g h : Fin 2) : List Nat :=
  (step 52 (row52 y z e f g) h.val).take 4

def Selection (y z r : Nat) : Prop :=
  (y=4 ∧ z=3 ∧ r=2) ∨
  (y=4 ∧ z=4 ∧ r∈[3,4,6,7,8]) ∨
  (y=4 ∧ z=8 ∧ r∈[2,3,4]) ∨
  (y=4 ∧ z=9 ∧ r=6) ∨
  (y=8 ∧ z=13 ∧ r=2) ∨
  (y=8 ∧ z=14 ∧ r∈[3,4]) ∨
  (y=8 ∧ z=18 ∧ r∈[2,3,4]) ∨
  (y=9 ∧ z=0 ∧ r=9) ∨
  (y=9 ∧ z=4 ∧ r∈[8,9])

private instance (y z r : Nat) : Decidable (Selection y z r) := by
  unfold Selection
  infer_instance

def Gate (y a : Nat) (z : Fin 19) (e f g h : Fin 2) : Prop :=
  (z.val+e.val)/10=a →
  (row50 y z e).take 2=[0,13] →
  (row51 y z e f).take 2=[6,4] →
  (row52 y z e f g).take 2=[13,8] →
  (row53 y z e f g h).take 3=[12,10,2] →
  (row53 y z e f g h).getD 3 0≤10 ∧
    ((row53 y z e f g h).getD 3 0∉[0,1,5,10] →
      Selection y z.val ((row53 y z e f g h).getD 3 0))

private noncomputable instance (y a : Nat) (z : Fin 19) (e f g h : Fin 2) :
    Decidable (Gate y a z e f g h) := by
  unfold Gate
  infer_instance

private theorem four_case : ∀ z : Fin 19, ∀ e f g h : Fin 2,
    Gate 4 0 z e f g h := by
  decide +kernel
private theorem eight_case : ∀ z : Fin 19, ∀ e f g h : Fin 2,
    Gate 8 1 z e f g h := by
  decide +kernel
private theorem nine_case : ∀ z : Fin 19, ∀ e f g h : Fin 2,
    Gate 9 0 z e f g h := by
  decide +kernel

theorem certificate (y a : Nat) (z : Fin 19) (e f g h : Fin 2)
    (prior : (y,a)∈[(4,0),(8,1),(9,0)]) : Gate y a z e f g h := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at prior
  rcases prior with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact four_case z e f g h
  · exact eight_case z e f g h
  · exact nine_case z e f g h

theorem selected_fifth_range (y z r : Nat) (h : Selection y z r) :
    z∈[0,3,4,8,9,13,14,18] := by
  rcases h with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ |
    ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ |
    ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ <;> decide

theorem selected_fourth_range (y z r : Nat) (h : Selection y z r) :
    r∈[2,3,4,6,7,8,9] := by
  unfold Selection at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
  omega

#print axioms certificate
#print axioms selected_fifth_range
#print axioms selected_fourth_range
end W20ScalarT240.Terminal49FiveTwo

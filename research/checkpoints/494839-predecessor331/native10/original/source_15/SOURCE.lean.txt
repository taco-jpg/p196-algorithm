import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal37HighFourthFuture
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row38 (z : Fin 19) (a : Fin 2) : List Nat :=
  (step 37 [12,15,13,z.val] a.val).take 4
def row39 (z : Fin 19) (a b : Fin 2) : List Nat :=
  (step 38 (row38 z a) b.val).take 4
def row40 (z : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 39 (row39 z a b) c.val).take 4
def row41 (z : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 40 (row40 z a b c) d.val).take 3

def Selected (z a k x e : Nat) : Prop :=
  k=1 ∧ ((z=10 ∧ a=0 ∧ x=4) ∨
    (z=10 ∧ a=1 ∧ x∈[5,6]) ∨
    (z=11 ∧ a=0 ∧ x∈[7,8]) ∨
    (z=11 ∧ a=1 ∧ x=9 ∧ e=0))

private def Gate (z : Fin 19) (a b c d e k : Fin 2) : Prop :=
  z.val∈[9,10,11] →
  (z.val+a.val)/10=1 →
  ((row39 z a b).getD 3 0+c.val)/10=k.val →
  ((row41 z a b c d).getD 2 0+e.val)/10=0 →
  (row41 z a b c d).take 2=[2,3+k.val] →
  Selected z.val a.val k.val ((row41 z a b c d).getD 2 0) e.val

private noncomputable instance (z : Fin 19) (a b c d e k : Fin 2) :
    Decidable (Gate z a b c d e k) := by
  unfold Gate Selected
  infer_instance

private theorem checked : ∀ z : Fin 19, ∀ a b c d e k : Fin 2,
    Gate z a b c d e k := by decide +kernel

theorem certificate (z : Fin 19) (a b c d e k : Fin 2)
    (domain : z.val∈[9,10,11]) (first : (z.val+a.val)/10=1)
    (third : ((row39 z a b).getD 3 0+c.val)/10=k.val)
    (bridge : ((row41 z a b c d).getD 2 0+e.val)/10=0)
    (future : (row41 z a b c d).take 2=[2,3+k.val]) :
    Selected z.val a.val k.val ((row41 z a b c d).getD 2 0) e.val :=
  checked z a b c d e k domain first third bridge future

theorem source_ports (z a k x e : Nat) (p : Selected z a k x e) :
    z∈[10,11] ∧ k=1 := by
  refine ⟨?_,p.1⟩
  rcases p.2 with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_,_⟩ <;> simp

theorem future_values (z a k x e : Nat) (p : Selected z a k x e) :
    x∈[4,5,6,7,8,9] := by
  rcases p.2 with ⟨_,_,rfl⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,rfl,_⟩
  · simp
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
    rcases h with rfl | rfl <;> simp
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
    rcases h with rfl | rfl <;> simp
  · simp

#print axioms certificate
#print axioms source_ports
#print axioms future_values
end W20ScalarT240.Terminal37HighFourthFuture

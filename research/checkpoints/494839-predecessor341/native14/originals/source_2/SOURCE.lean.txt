import P196.W20ScalarT240.Terminal25ZeroZeroFutureAlgebra
import P196.W20ScalarT240.Terminal37TripleFutureAlgebra

namespace W20ScalarT240.Terminal25ZeroZeroFourthFuture
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem tail33_ports (c h : Nat) (q35 q36 q37 : List Nat)
    (p : Terminal33TripleFuture.TailProfile 0 1 6 1 c h q35 q36 q37) :
    c=1 ∧ h=0 ∧ q35=[6,8,11] ∧ q36=[13,17,3] ∧ q37=[12,11] := by
  rcases p with p | p | p | p | p | p
  · exact False.elim (Nat.one_ne_zero p.1)
  · exact False.elim (Nat.one_ne_zero p.1)
  · exact False.elim (Nat.one_ne_zero p.1)
  · exact ⟨p.2.1,p.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2.1,p.2.2.2.2.2.2⟩
  · rcases p.2.2.2.1 with p | p <;> omega
  · rcases p.2.2.2.2.1 with p | p <;> omega

def ThirdPort (x a : Nat) : Prop :=
  (x=3 ∧ a=1) ∨ (x=8 ∧ a=0) ∨ ((x=4 ∨ x=9) ∧ a=0)

theorem late37_ports (x a b c v w : Nat) (q38 q39 q40 q41 : List Nat)
    (p : Terminal37TripleFuture.Profile 0 x a b c v w q38 q39 q40 q41) :
    ThirdPort x a := by
  rcases p.2.2 with low | high
  · rcases low.2.1 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨high.2.2.1,high.2.2.2.1⟩)

theorem source_bounds (p a z e : Nat)
    (h : Terminal25ZeroZeroFuture.Selected p a z e) : 9≤z ∧ z≤13 := by
  rcases h with ⟨_,_,hz⟩ | ⟨_,_,hz,_⟩ | ⟨_,_,hz⟩ | ⟨_,_,hz⟩
  · simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hz
    omega
  · omega
  · simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hz
    omega
  · simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hz
    omega

def row34 (j : Fin 5) (a : Fin 2) : List Nat :=
  (step 33 [10,3,6,9+j.val] a.val).take 4
def row35 (j : Fin 5) (a b : Fin 2) : List Nat :=
  (step 34 (row34 j a) b.val).take 4
def row36 (j : Fin 5) (a b c : Fin 2) : List Nat :=
  (step 35 (row35 j a b) c.val).take 4
def row37 (j : Fin 5) (a b c d : Fin 2) : List Nat :=
  (step 36 (row36 j a b c) d.val).take 3

def Refined (z a c e : Nat) (q34 q35 q36 q37 : List Nat) : Prop :=
  (z=12 ∧ a=1 ∧ c=1 ∧ e=1 ∧ q34=[1,7,13,5] ∧
    q35=[6,8,11,9] ∧ q36=[13,17,3,0] ∧ q37=[12,11,3]) ∨
  (z=13 ∧ a=0 ∧ c=0 ∧ e=0 ∧ q34=[1,7,13,6] ∧
    q35=[6,8,11,10] ∧ q36=[13,17,3,1] ∧ q37=[12,11,4])

private def Gate (j : Fin 5) (a b c d e : Fin 2) : Prop :=
  (9+j.val+a.val)/10=1 →
  ((row35 j a b).getD 3 0+c.val)/10=1 →
  (row35 j a b).take 3=[6,8,11] →
  (row36 j a b c).take 3=[13,17,3] →
  (row37 j a b c d).take 2=[12,11] →
  ThirdPort ((row37 j a b c d).getD 2 0) e.val →
  Refined (9+j.val) a.val c.val e.val
    (row34 j a) (row35 j a b) (row36 j a b c) (row37 j a b c d)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (j : Fin 5) (a b c d e : Fin 2) :
    Decidable (Gate j a b c d e) := by
  unfold Gate ThirdPort Refined
  infer_instance

private theorem checked : ∀ j : Fin 5, ∀ a b c d e : Fin 2, Gate j a b c d e := by
  decide +kernel

theorem certificate (j : Fin 5) (a b c d e : Fin 2) : Gate j a b c d e :=
  checked j a b c d e

theorem source_refined (p r z a c e : Nat) (q34 q35 q36 q37 : List Nat)
    (prior : Terminal25ZeroZeroFuture.Selected p r z a)
    (later : Refined z a c e q34 q35 q36 q37) :
    (p=6 ∧ r=0) ∨ (p=8 ∧ r=1) := by
  rcases later with later | later
  · rcases prior with ⟨hp,hr,hz⟩ | ⟨hp,hr,hz,ha⟩ | ⟨hp,hr,hz⟩ | ⟨hp,hr,hz⟩
    · exact Or.inl ⟨hp,hr⟩
    · omega
    · simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hz
      omega
    · exact Or.inr ⟨hp,hr⟩
  · rcases prior with ⟨hp,hr,hz⟩ | ⟨hp,hr,hz,ha⟩ | ⟨hp,hr,hz⟩ | ⟨hp,hr,hz⟩
    · simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hz
      omega
    · omega
    · simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hz
      omega
    · exact Or.inr ⟨hp,hr⟩

#print axioms tail33_ports
#print axioms late37_ports
#print axioms source_bounds
#print axioms certificate
#print axioms source_refined
end W20ScalarT240.Terminal25ZeroZeroFourthFuture

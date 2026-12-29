import P196.W20ScalarT240.Terminal61EightFourthAlgebra

namespace W20ScalarT240.Terminal59EightSixth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

def Ports (z r a : Nat) : Prop :=
  (z,r,a)∈[(11,10,0),(11,10,1),(11,11,0),(11,14,1),(11,15,0),(11,15,1),
    (12,10,0),(12,11,0),(12,11,1),(12,14,1),(12,15,1),(12,16,0)]

private noncomputable instance (z r a : Nat) : Decidable (Ports z r a) := by
  unfold Ports
  infer_instance

theorem selected_ports (z r a c d y : Nat)
    (h : Terminal61EightFourth.Selection z r a c d y)
    (hcut : (r+a)/10=1) (hnine : z=11 → y≠9) : Ports z r a := by
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · rcases h with ⟨h,_,_⟩ | ⟨h,_,_⟩ | ⟨h,_⟩ | ⟨h,_,hy⟩
    · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
    · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
    · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
    · exact False.elim (hnine rfl hy)
  · rcases h with h | h
    · rcases h with ⟨h,_,_⟩ | ⟨h,_,_⟩ | ⟨h,_,_,_⟩
      all_goals rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      all_goals simp at hcut
    · rcases h with ⟨h,_⟩ | ⟨h,_,_⟩ | ⟨h,_,_⟩
      all_goals rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      all_goals decide

#print axioms selected_ports

def modes : List (Nat × Nat × Nat × Nat) :=
  [(5,1,11,10),(6,0,11,11),(7,1,11,14),(8,0,11,15),
    (10,1,12,10),(11,0,12,11),(12,1,12,14),(13,0,12,15),(13,1,12,16),
    (15,0,12,10),(15,1,12,11)]

def value (i : Fin 11) : Nat := (modes.getD i.val (0,0,0,0)).1
def inlet (i : Fin 11) : Nat := (modes.getD i.val (0,0,0,0)).2.1
def third (i : Fin 11) : Nat := (modes.getD i.val (0,0,0,0)).2.2.1
def fourth (i : Fin 11) : Nat := (modes.getD i.val (0,0,0,0)).2.2.2

theorem mode_cover (v c z r : Nat) (h : (v,c,z,r)∈modes) :
    ∃ i : Fin 11, v=value i ∧ c=inlet i ∧ z=third i ∧ r=fourth i := by
  simp only [modes,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨0,rfl,rfl,rfl,rfl⟩
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨1,rfl,rfl,rfl,rfl⟩
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨2,rfl,rfl,rfl,rfl⟩
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨3,rfl,rfl,rfl,rfl⟩
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨4,rfl,rfl,rfl,rfl⟩
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨5,rfl,rfl,rfl,rfl⟩
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨6,rfl,rfl,rfl,rfl⟩
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨7,rfl,rfl,rfl,rfl⟩
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨8,rfl,rfl,rfl,rfl⟩
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨9,rfl,rfl,rfl,rfl⟩
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨10,rfl,rfl,rfl,rfl⟩

#print axioms mode_cover

def row60 (i : Fin 11) (u : Fin 19) (a : Fin 2) : List Nat :=
  (step 59 [15,16,11,8,value i,u.val] a.val).take 6
def row61 (i : Fin 11) (u : Fin 19) (a b : Fin 2) : List Nat :=
  (step 60 (row60 i u a) b.val).take 5

def Restrictions (v c u a : Nat) : Prop :=
  (v=6 → u≤7 ∧ (u=3 → a=0) ∧ (u=4 → a=1)) ∧
  ((v=7 ∨ v=12) → u∈[11,12,13,14,16,17,18] ∧ (u=11 → a=1) ∧ (u=14 → a=0)) ∧
  (v=10 → (u=14 → a=1) ∧ (u=18 → a=0)) ∧
  (v=13 ∧ c=0 → 1≤u ∧ u≤9 ∧ (u=4 → a=0) ∧ (u=5 → a=1)) ∧
  (v=13 ∧ c=1 → (u=9 ∧ a=1) ∨ u=10 ∨ (u=14 ∧ a=1) ∨ (u=15 ∧ a=0)) ∧
  (v=15 ∧ c=0 ∧ u=8 → a=0)

private def Gate (i : Fin 11) (u : Fin 19) (a b e : Fin 2) : Prop :=
  (u.val+a.val)/10=inlet i →
  (row61 i u a b).take 4=[7,8,third i,fourth i] →
  Ports (third i) (fourth i) (((row61 i u a b).getD 4 0+e.val)/10) →
  Restrictions (value i) (inlet i) u.val a.val

set_option synthInstance.maxSize 4096 in
private noncomputable instance (i : Fin 11) (u : Fin 19) (a b e : Fin 2) :
    Decidable (Gate i u a b e) := by
  unfold Gate Ports Restrictions
  infer_instance

private theorem new_sixth_cells :
    ∀ i : Fin 11, ∀ u : Fin 19, ∀ a b e : Fin 2, Gate i u a b e := by
  decide +kernel

theorem certificate (i : Fin 11) (u : Fin 19) (a b e : Fin 2)
    (cut : (u.val+a.val)/10=inlet i)
    (hprefix : (row61 i u a b).take 4=[7,8,third i,fourth i])
    (ports : Ports (third i) (fourth i) (((row61 i u a b).getD 4 0+e.val)/10)) :
    Restrictions (value i) (inlet i) u.val a.val :=
  new_sixth_cells i u a b e cut hprefix ports

#print axioms certificate
end W20ScalarT240.Terminal59EightSixth

import P196.W20ScalarT240.Terminal56SixFifteenEightHighClosedAlgebra

namespace W20ScalarT240.Terminal56SixFifteenEightLowFuture
open Terminal76Boundary Terminal56SixFifteenEightSeventh
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def tail59 (t a b : Nat) : Nat := sixth59 (sixth58 t a) b
def row60 (t : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 59 [15,16,14,11,5,tail59 t.val a.val b.val] c.val).take 6
def row61 (t : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 60 (row60 t a b c) d.val).take 5

def Selection (t a c v x : Nat) : Prop :=
  (t,a,c,v,x)∈[
    (9,1,1,1,4),
    (10,0,0,2,5),
    (10,0,1,3,6),
    (10,1,1,5,8),
    (11,0,0,6,9),
    (11,0,1,7,10),
    (11,1,0,8,11),
    (12,0,0,10,4),
    (12,0,1,11,5),
    (12,1,0,12,6),
    (13,0,0,14,8),
    (13,0,1,15,9),
    (13,1,0,16,10),
    (13,1,1,17,11)]
private noncomputable instance (t a c v x : Nat) :
    Decidable (Selection t a c v x) := by
  unfold Selection
  infer_instance

def Profile (t a c : Nat) (q60 q61 : List Nat) : Prop :=
  Selection t a c (q60.getD 5 0) (q61.getD 4 0) ∧
  q60=[11,14,10,3,12,q60.getD 5 0] ∧
  q61=[7,6,4,6,q61.getD 4 0]
private noncomputable instance (t a c : Nat) (q60 q61 : List Nat) :
    Decidable (Profile t a c q60 q61) := by
  unfold Profile
  infer_instance

private def Gate (t : Fin 19) (a b c d : Fin 2) : Prop :=
  LateProfile t.val a.val b.val c.val 0 1 →
  (row61 t a b c d).getD 4 0∈[0,1,4,5,6,8,9,10,11,12,14,15,16,17] →
  Profile t.val a.val c.val (row60 t a b c) (row61 t a b c d)
private noncomputable instance (t : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate t a b c d) := by
  unfold Gate
  infer_instance

private theorem checked_9 : ∀ a b c d : Fin 2, Gate 9 a b c d := by
  decide +kernel
private theorem checked_10 : ∀ a b c d : Fin 2, Gate 10 a b c d := by
  decide +kernel
private theorem checked_11 : ∀ a b c d : Fin 2, Gate 11 a b c d := by
  decide +kernel
private theorem checked_12 : ∀ a b c d : Fin 2, Gate 12 a b c d := by
  decide +kernel
private theorem checked_13 : ∀ a b c d : Fin 2, Gate 13 a b c d := by
  decide +kernel
private theorem checked_14 : ∀ a b c d : Fin 2, Gate 14 a b c d := by
  decide +kernel

/-- Only the96 new59-to61 cells are decided. The accepted low-values
projection supplies the source dispatch; no earlier classifier is replayed. -/
theorem certificate (t : Fin 19) (a b c d : Fin 2)
    (late : LateProfile t.val a.val b.val c.val 0 1)
    (future : (row61 t a b c d).getD 4 0∈[0,1,4,5,6,8,9,10,11,12,14,15,16,17]) :
    Profile t.val a.val c.val (row60 t a b c) (row61 t a b c d) := by
  have values := (Terminal56SixFifteenEightHighClosed.low_values
    t.val a.val b.val c.val 0 1 late rfl).1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at values
  rcases values with ht | ht | ht | ht | ht | ht
  · have he : t=(9 : Fin 19) := Fin.ext ht
    subst t
    exact checked_9 a b c d late future
  · have he : t=(10 : Fin 19) := Fin.ext ht
    subst t
    exact checked_10 a b c d late future
  · have he : t=(11 : Fin 19) := Fin.ext ht
    subst t
    exact checked_11 a b c d late future
  · have he : t=(12 : Fin 19) := Fin.ext ht
    subst t
    exact checked_12 a b c d late future
  · have he : t=(13 : Fin 19) := Fin.ext ht
    subst t
    exact checked_13 a b c d late future
  · have he : t=(14 : Fin 19) := Fin.ext ht
    subst t
    exact checked_14 a b c d late future

theorem selection_values (t a c v x : Nat) (h : Selection t a c v x) :
    t∈[9,10,11,12,13] ∧ x∈[4,5,6,8,9,10,11] := by
  simp only [Selection,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩ <;> decide

#print axioms certificate
#print axioms selection_values
end W20ScalarT240.Terminal56SixFifteenEightLowFuture

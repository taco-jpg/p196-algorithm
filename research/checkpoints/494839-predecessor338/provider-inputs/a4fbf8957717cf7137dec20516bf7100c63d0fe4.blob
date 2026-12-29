import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal25TripleFuture
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row26 (r : Fin 19) (a : Fin 2) : List Nat :=
  (step 25 [8,12,r.val] a.val).take 3
def row27 (r : Fin 19) (a b : Fin 2) : List Nat :=
  (step 26 (row26 r a) b.val).take 3
def row28 (r : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 27 (row27 r a b) c.val).take 3
def row29 (r : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 28 (row28 r a b c) d.val).take 2

def TripleProfile (r a c d u : Nat) : Prop :=
  (r=10 ∧ a=0 ∧ c=0 ∧ u=1) ∨
  (r=11 ∧ a=0 ∧ c=1 ∧ u=0) ∨
  (r=11 ∧ a=1 ∧ c=0 ∧ d=0 ∧ u=0) ∨
  (r=14 ∧ a=1 ∧ c=0 ∧ u=1) ∨
  (r=15 ∧ a=1 ∧ c=1 ∧ u=0) ∨
  (r=16 ∧ a=0 ∧ c=0 ∧ d=0 ∧ u=0)

def Entry (r a v u : Nat) : Prop :=
  (r=10 ∧ a=0 ∧ v=11 ∧ u=1) ∨
  (r=11 ∧ a=0 ∧ v=16 ∧ u=0) ∨
  (r=11 ∧ a=1 ∧ v=16 ∧ u=0) ∨
  (r=14 ∧ a=1 ∧ v=11 ∧ u=1) ∨
  (r=15 ∧ a=1 ∧ v=16 ∧ u=0) ∨
  (r=16 ∧ a=0 ∧ v=16 ∧ u=0)

def RowsProfile (q26 q27 q28 q29 : List Nat) (r a c d u : Nat) : Prop :=
  TripleProfile r a c d u ∧ q26=[17,5,(r+1)%10+(r+a)%10] ∧
  ((q27=[14,13,6] ∧ c=0 ∧ q28=[9,7,13] ∧ u=1) ∨
   (q27=[14,13,8] ∧ c=1 ∧ q28=[9,7,18] ∧ u=0) ∨
   (q27=[14,13,9] ∧ c=0 ∧ d=0 ∧ q28=[9,7,9] ∧ u=0)) ∧
  q29=[17,16-5*u]

private instance (r a c d u : Nat) : Decidable (TripleProfile r a c d u) := by
  unfold TripleProfile
  infer_instance
private instance (r a v u : Nat) : Decidable (Entry r a v u) := by
  unfold Entry
  infer_instance
private instance (q26 q27 q28 q29 : List Nat) (r a c d u : Nat) :
    Decidable (RowsProfile q26 q27 q28 q29 r a c d u) := by
  unfold RowsProfile
  infer_instance

def Gate (r : Fin 19) (a b c d u : Fin 2) : Prop :=
  (r.val+a.val)/10=1 →
  ((row27 r a b).getD 2 0+c.val)/10=0 →
  row29 r a b c d=[17,16-5*u.val] →
  RowsProfile (row26 r a) (row27 r a b) (row28 r a b c)
    (row29 r a b c d) r.val a.val c.val d.val u.val

private instance (r : Fin 19) (a b c d u : Fin 2) :
    Decidable (Gate r a b c d u) := by
  unfold Gate
  infer_instance

theorem certificate : ∀ r : Fin 19, ∀ a b c d u : Fin 2,
    Gate r a b c d u := by
  decide +kernel

theorem profile_entry (r a c d u : Nat) (h : TripleProfile r a c d u) :
    Entry r a (16-5*u) u := by
  rcases h with ⟨rfl,rfl,_,rfl⟩ | ⟨rfl,rfl,_,rfl⟩ |
    ⟨rfl,rfl,_,_,rfl⟩ | ⟨rfl,rfl,_,rfl⟩ | ⟨rfl,rfl,_,rfl⟩ |
    ⟨rfl,rfl,_,_,rfl⟩ <;> decide

theorem entry_third_cover (r a v u : Nat) (h : Entry r a v u) :
    r=10 ∨ r=11 ∨ r=14 ∨ r=15 ∨ r=16 := by
  rcases h with h | h | h | h | h | h <;> omega

#print axioms certificate
#print axioms profile_entry
#print axioms entry_third_cover
end W20ScalarT240.Terminal25TripleFuture

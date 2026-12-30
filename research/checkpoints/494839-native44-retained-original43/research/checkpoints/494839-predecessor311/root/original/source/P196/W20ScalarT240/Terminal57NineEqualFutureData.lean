import P196.W20ScalarT240.Terminal65ThirdCarryPorts
import P196.W20ScalarT240.Terminal55SevenEighthAlgebra
import P196.W20ScalarT240.Terminal55SevenNineEqualFive

namespace W20ScalarT240.Terminal57NineEqualFuture
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def sourceV (i : Fin 5) : Nat := [3,7,3,7,7].getD i.val 0
def sourceU (i : Fin 5) : Nat := [5,4,12,14,16].getD i.val 0
def inlet (i : Fin 5) : Fin 2 := if i.val<2 then 0 else 1
def seed (i : Fin 5) : List Nat :=
  if i.val=0 then [8,9,5,13,8,14,9]
  else if i.val=1 then [8,9,5,17,11,13,9]
  else if i.val=2 then [8,9,5,13,6,3,9]
  else if i.val=3 then [8,9,5,17,12,5,9]
  else [8,9,5,17,14,7,9]
def row58 (i : Fin 5) : List Nat := (step 57 (seed i) (inlet i).val).take 7
def row59 (i : Fin 5) (a : Fin 2) : List Nat :=
  (step 58 (row58 i) a.val).take 7
def row60 (i : Fin 5) (a b : Fin 2) : List Nat :=
  (step 59 (row59 i a) b.val).take 7
def row61 (i : Fin 5) (a b c : Fin 2) : List Nat :=
  (step 60 (row60 i a b) c.val).take 6
def row62 (i : Fin 5) (a b c d : Fin 2) : List Nat :=
  (step 61 (row61 i a b c) d.val).take 6
def row63 (i : Fin 5) (a b c d e : Fin 2) : List Nat :=
  (step 62 (row62 i a b c d) e.val).take 6
def row64 (i : Fin 5) (a b c d e f : Fin 2) : List Nat :=
  (step 63 (row63 i a b c d e) f.val).take 6
def row65 (i : Fin 5) (a b c d e f g : Fin 2) : List Nat :=
  (step 64 (row64 i a b c d e f) g.val).take 5

def expected (i : Fin 5) : List (List Nat) :=
  if i.val=0 then [[5,17,17,0],[5,17,17,9]]
  else if i.val=1 ∨ i.val=2 then [[5,17,11,10],[5,17,11,11],[5,17,11,12]]
  else if i.val=3 then [[5,17,17,3],[5,17,17,4]]
  else [[5,13,8,9],[5,13,8,10]]
def Allowed (i : Fin 5) (q : List Nat) (h : Nat) : Prop :=
  q.take 4 ∈ expected i ∧ (q.getD 3 0=9 → h=(if i.val=4 then 1 else 0))
def cut65 (q : List Nat) (h : Fin 2) : Nat := (q.getD 3 0+h.val)/10
def Gate (i : Fin 5) (a b c d e f g h : Fin 2) : Prop :=
  Terminal65ThirdCarryPorts.Selection ((row65 i a b c d e f g).getD 1 0)
    ((row65 i a b c d e f g).getD 2 0) (cut65 (row65 i a b c d e f g) h) →
      Allowed i (row65 i a b c d e f g) h.val
noncomputable instance (i : Fin 5) (a b c d e f g h : Fin 2) :
    Decidable (Gate i a b c d e f g h) := by
  unfold Gate Allowed Terminal65ThirdCarryPorts.Selection
  infer_instance
theorem cases2 (a : Fin 2) : a=0 ∨ a=1 := by
  have h : a.val=0 ∨ a.val=1 := by omega
  rcases h with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

theorem source_facts (i : Fin 5) : (seed i).length=7 ∧ (seed i).getD 2 0=5 := by
  revert i
  decide +kernel

theorem source_formula (i : Fin 5) : seed i=
    [8,9,5,10+sourceV i,Terminal55SevenSixth.fifth57 (sourceV i) (sourceU i) (inlet i).val,
      Terminal55SevenSeventh.sixth57 (sourceU i) 9 (inlet i).val,9] := by
  revert i
  decide +kernel

theorem index_of_selected (v u b : Nat)
    (selected : Terminal55SevenNineEqualFive.Selected v u b) :
    ∃ i : Fin 5, v=sourceV i ∧ u=sourceU i ∧ b=(inlet i).val := by
  simp [Terminal55SevenNineEqualFive.Selected] at selected
  rcases selected with h | h | h | h | h
  all_goals rcases h with ⟨rfl,rfl,rfl⟩
  · exact ⟨0,rfl,rfl,rfl⟩
  · exact ⟨1,rfl,rfl,rfl⟩
  · exact ⟨2,rfl,rfl,rfl⟩
  · exact ⟨3,rfl,rfl,rfl⟩
  · exact ⟨4,rfl,rfl,rfl⟩

#print axioms source_facts
#print axioms source_formula
#print axioms index_of_selected
end W20ScalarT240.Terminal57NineEqualFuture

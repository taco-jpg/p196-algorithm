import P196.W20ScalarT240.Terminal61EightFourthAlgebra

namespace W20ScalarT240.Terminal57NineZeroReturn
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def seed (i : Fin 2) : List Nat :=
  if i.val=0 then [8,9,5,13,6,12,9] else [8,9,5,17,9,11,9]
def row58 (i : Fin 2) : List Nat := (step 57 (seed i) 0).take 7
def row59 (i : Fin 2) (a : Fin 2) : List Nat :=
  (step 58 (row58 i) a.val).take 7
def row60 (i : Fin 2) (a b : Fin 2) : List Nat :=
  (step 59 (row59 i a) b.val).take 7
def row61 (i : Fin 2) (a b c : Fin 2) : List Nat :=
  (step 60 (row60 i a b) c.val).take 6
def row62 (i : Fin 2) (a b c d : Fin 2) : List Nat :=
  (step 61 (row61 i a b c) d.val).take 6
def row63 (i : Fin 2) (a b c d e : Fin 2) : List Nat :=
  (step 62 (row62 i a b c d) e.val).take 6
def row64 (i : Fin 2) (a b c d e f : Fin 2) : List Nat :=
  (step 63 (row63 i a b c d e) f.val).take 6
def row65 (i : Fin 2) (a b c d e f g : Fin 2) : List Nat :=
  (step 64 (row64 i a b c d e f) g.val).take 5

def Allowed (z w v r : Nat) : Prop :=
  (z=11 ∧ w∈[10,11,14,15] ∧ v=13 ∧ r∈[4,6,7,8]) ∨
  (z=12 ∧ w∈[10,11,14,15,16] ∧ v=17 ∧ r∈[11,12,16,17])
private def Gate (i a b c d e f g : Fin 2) : Prop :=
  Allowed ((row61 i a b c).getD 2 0) ((row61 i a b c).getD 3 0)
    ((row65 i a b c d e f g).getD 1 0) ((row65 i a b c d e f g).getD 2 0) → False
private noncomputable instance (i a b c d e f g : Fin 2) : Decidable (Gate i a b c d e f g) := by
  unfold Gate Allowed
  infer_instance
private theorem zero_cells : ∀ a b c d e f g : Fin 2, Gate 0 a b c d e f g := by
  decide +kernel
private theorem one_cells : ∀ a b c d e f g : Fin 2, Gate 1 a b c d e f g := by
  decide +kernel

theorem source_facts (i : Fin 2) : (seed i).length=7 ∧ (seed i).getD 2 0=5 := by
  have h : i.val=0 ∨ i.val=1 := by omega
  rcases h with h | h
  · have hi : i=0 := Fin.ext h
    rw [hi]
    decide
  · have hi : i=1 := Fin.ext h
    rw [hi]
    decide

theorem certificate (i a b c d e f g : Fin 2)
    (later : Allowed ((row61 i a b c).getD 2 0) ((row61 i a b c).getD 3 0)
      ((row65 i a b c d e f g).getD 1 0) ((row65 i a b c d e f g).getD 2 0)) : False := by
  have h : i.val=0 ∨ i.val=1 := by omega
  rcases h with h | h
  · have hi : i=0 := Fin.ext h
    subst i
    exact zero_cells a b c d e f g later
  · have hi : i=1 := Fin.ext h
    subst i
    exact one_cells a b c d e f g later

#print axioms source_facts
#print axioms certificate
end W20ScalarT240.Terminal57NineZeroReturn

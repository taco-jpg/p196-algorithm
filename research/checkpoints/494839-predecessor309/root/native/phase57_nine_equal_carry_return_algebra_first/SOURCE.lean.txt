import P196.W20ScalarT240.Terminal65ThirdCarryPorts
import P196.W20ScalarT240.Terminal55SevenEighthAlgebra

namespace W20ScalarT240.Terminal57NineEqualCarryReturn
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def sourceV (i : Fin 4) : Nat := [7,3,3,7].getD i.val 0
def sourceU (i : Fin 4) : Nat := [3,11,10,18].getD i.val 0
def inlet (i : Fin 4) : Fin 2 := if i.val=0 then 0 else 1
def seed (i : Fin 4) : List Nat :=
  if i.val=0 then [8,9,5,17,10,12,9]
  else if i.val=1 then [8,9,5,13,5,2,9]
  else if i.val=2 then [8,9,5,13,4,1,9]
  else [8,9,5,17,16,9,9]
def row58 (i : Fin 4) : List Nat := (step 57 (seed i) (inlet i).val).take 7
def row59 (i : Fin 4) (a : Fin 2) : List Nat :=
  (step 58 (row58 i) a.val).take 7
def row60 (i : Fin 4) (a b : Fin 2) : List Nat :=
  (step 59 (row59 i a) b.val).take 7
def row61 (i : Fin 4) (a b c : Fin 2) : List Nat :=
  (step 60 (row60 i a b) c.val).take 6
def row62 (i : Fin 4) (a b c d : Fin 2) : List Nat :=
  (step 61 (row61 i a b c) d.val).take 6
def row63 (i : Fin 4) (a b c d e : Fin 2) : List Nat :=
  (step 62 (row62 i a b c d) e.val).take 6
def row64 (i : Fin 4) (a b c d e f : Fin 2) : List Nat :=
  (step 63 (row63 i a b c d e) f.val).take 6
def row65 (i : Fin 4) (a b c d e f g : Fin 2) : List Nat :=
  (step 64 (row64 i a b c d e f) g.val).take 5

def cut65 (q : List Nat) (h : Fin 2) : Nat :=
  (q.getD 3 0+(q.getD 4 0+h.val)/10)/10
private def Gate (i : Fin 4) (a b c d e f g h : Fin 2) : Prop :=
  Terminal65ThirdCarryPorts.Selection ((row65 i a b c d e f g).getD 1 0)
    ((row65 i a b c d e f g).getD 2 0) (cut65 (row65 i a b c d e f g) h) → False
private noncomputable instance (i : Fin 4) (a b c d e f g h : Fin 2) :
    Decidable (Gate i a b c d e f g h) := by
  unfold Gate Terminal65ThirdCarryPorts.Selection
  infer_instance
private theorem cells_0000 : ∀ d e f g h : Fin 2, Gate 0 0 0 0 d e f g h := by
  decide +kernel
private theorem cells_0001 : ∀ d e f g h : Fin 2, Gate 0 0 0 1 d e f g h := by
  decide +kernel
private theorem cells_0010 : ∀ d e f g h : Fin 2, Gate 0 0 1 0 d e f g h := by
  decide +kernel
private theorem cells_0011 : ∀ d e f g h : Fin 2, Gate 0 0 1 1 d e f g h := by
  decide +kernel
private theorem cells_0100 : ∀ d e f g h : Fin 2, Gate 0 1 0 0 d e f g h := by
  decide +kernel
private theorem cells_0101 : ∀ d e f g h : Fin 2, Gate 0 1 0 1 d e f g h := by
  decide +kernel
private theorem cells_0110 : ∀ d e f g h : Fin 2, Gate 0 1 1 0 d e f g h := by
  decide +kernel
private theorem cells_0111 : ∀ d e f g h : Fin 2, Gate 0 1 1 1 d e f g h := by
  decide +kernel
private theorem cells_1000 : ∀ d e f g h : Fin 2, Gate 1 0 0 0 d e f g h := by
  decide +kernel
private theorem cells_1001 : ∀ d e f g h : Fin 2, Gate 1 0 0 1 d e f g h := by
  decide +kernel
private theorem cells_1010 : ∀ d e f g h : Fin 2, Gate 1 0 1 0 d e f g h := by
  decide +kernel
private theorem cells_1011 : ∀ d e f g h : Fin 2, Gate 1 0 1 1 d e f g h := by
  decide +kernel
private theorem cells_1100 : ∀ d e f g h : Fin 2, Gate 1 1 0 0 d e f g h := by
  decide +kernel
private theorem cells_1101 : ∀ d e f g h : Fin 2, Gate 1 1 0 1 d e f g h := by
  decide +kernel
private theorem cells_1110 : ∀ d e f g h : Fin 2, Gate 1 1 1 0 d e f g h := by
  decide +kernel
private theorem cells_1111 : ∀ d e f g h : Fin 2, Gate 1 1 1 1 d e f g h := by
  decide +kernel
private theorem cells_2000 : ∀ d e f g h : Fin 2, Gate 2 0 0 0 d e f g h := by
  decide +kernel
private theorem cells_2001 : ∀ d e f g h : Fin 2, Gate 2 0 0 1 d e f g h := by
  decide +kernel
private theorem cells_2010 : ∀ d e f g h : Fin 2, Gate 2 0 1 0 d e f g h := by
  decide +kernel
private theorem cells_2011 : ∀ d e f g h : Fin 2, Gate 2 0 1 1 d e f g h := by
  decide +kernel
private theorem cells_2100 : ∀ d e f g h : Fin 2, Gate 2 1 0 0 d e f g h := by
  decide +kernel
private theorem cells_2101 : ∀ d e f g h : Fin 2, Gate 2 1 0 1 d e f g h := by
  decide +kernel
private theorem cells_2110 : ∀ d e f g h : Fin 2, Gate 2 1 1 0 d e f g h := by
  decide +kernel
private theorem cells_2111 : ∀ d e f g h : Fin 2, Gate 2 1 1 1 d e f g h := by
  decide +kernel
private theorem cells_3000 : ∀ d e f g h : Fin 2, Gate 3 0 0 0 d e f g h := by
  decide +kernel
private theorem cells_3001 : ∀ d e f g h : Fin 2, Gate 3 0 0 1 d e f g h := by
  decide +kernel
private theorem cells_3010 : ∀ d e f g h : Fin 2, Gate 3 0 1 0 d e f g h := by
  decide +kernel
private theorem cells_3011 : ∀ d e f g h : Fin 2, Gate 3 0 1 1 d e f g h := by
  decide +kernel
private theorem cells_3100 : ∀ d e f g h : Fin 2, Gate 3 1 0 0 d e f g h := by
  decide +kernel
private theorem cells_3101 : ∀ d e f g h : Fin 2, Gate 3 1 0 1 d e f g h := by
  decide +kernel
private theorem cells_3110 : ∀ d e f g h : Fin 2, Gate 3 1 1 0 d e f g h := by
  decide +kernel
private theorem cells_3111 : ∀ d e f g h : Fin 2, Gate 3 1 1 1 d e f g h := by
  decide +kernel

private theorem cases2 (a : Fin 2) : a=0 ∨ a=1 := by
  have h : a.val=0 ∨ a.val=1 := by omega
  rcases h with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

theorem source_facts (i : Fin 4) : (seed i).length=7 ∧ (seed i).getD 2 0=5 := by
  revert i
  decide +kernel

theorem source_formula (i : Fin 4) : seed i=
    [8,9,5,10+sourceV i,Terminal55SevenSixth.fifth57 (sourceV i) (sourceU i) (inlet i).val,
      Terminal55SevenSeventh.sixth57 (sourceU i) 9 (inlet i).val,9] := by
  revert i
  decide +kernel

theorem certificate (i : Fin 4) (a b c d e f g h : Fin 2)
    (later : Terminal65ThirdCarryPorts.Selection ((row65 i a b c d e f g).getD 1 0)
      ((row65 i a b c d e f g).getD 2 0) (cut65 (row65 i a b c d e f g) h)) : False := by
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
    have hv : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
    rcases hv with h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  rcases hi with rfl | rfl | rfl | rfl
  all_goals rcases cases2 a with rfl | rfl
  all_goals rcases cases2 b with rfl | rfl
  all_goals rcases cases2 c with rfl | rfl
  all_goals first
    | exact cells_0000 d e f g h later
    | exact cells_0001 d e f g h later
    | exact cells_0010 d e f g h later
    | exact cells_0011 d e f g h later
    | exact cells_0100 d e f g h later
    | exact cells_0101 d e f g h later
    | exact cells_0110 d e f g h later
    | exact cells_0111 d e f g h later
    | exact cells_1000 d e f g h later
    | exact cells_1001 d e f g h later
    | exact cells_1010 d e f g h later
    | exact cells_1011 d e f g h later
    | exact cells_1100 d e f g h later
    | exact cells_1101 d e f g h later
    | exact cells_1110 d e f g h later
    | exact cells_1111 d e f g h later
    | exact cells_2000 d e f g h later
    | exact cells_2001 d e f g h later
    | exact cells_2010 d e f g h later
    | exact cells_2011 d e f g h later
    | exact cells_2100 d e f g h later
    | exact cells_2101 d e f g h later
    | exact cells_2110 d e f g h later
    | exact cells_2111 d e f g h later
    | exact cells_3000 d e f g h later
    | exact cells_3001 d e f g h later
    | exact cells_3010 d e f g h later
    | exact cells_3011 d e f g h later
    | exact cells_3100 d e f g h later
    | exact cells_3101 d e f g h later
    | exact cells_3110 d e f g h later
    | exact cells_3111 d e f g h later

#print axioms source_facts
#print axioms source_formula
#print axioms certificate
end W20ScalarT240.Terminal57NineEqualCarryReturn

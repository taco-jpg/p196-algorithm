import P196.OriginalMotifScalarFourColumn
open P196.OriginalMotifScalarFourColumn
example : Type := Cell
example : Nat → Nat → Nat → Nat → Cell := cell
example (A B L H : Nat → Nat → Nat)
    (ha : ∀ i, i<6 → A 0 i<10)
    (hl : ∀ t i, t<4 → i≤6 → L t i≤1)
    (hh : ∀ t i, t<4 → i≤6 → H t i≤1)
    (hl0 : ∀ t, t<4 → L t 0=0)
    (hh0 : H 0 0=0 ∧ H 1 0=0 ∧ H 2 0=0 ∧ H 3 0=1)
    (hb0 : B 0 0=1)
    (hf : ∀ t i, t<3 → i<6 →
      cell (A t i) (B t i) (L t i) (H t (i+1)) =
        ⟨A (t+1) i,B (t+1) i,L t (i+1),H t i⟩)
    (hg : ∀ i, i<6 →
      cell (A 3 i) (B 3 i) (L 3 i) (H 3 (i+1)) =
        ⟨A 0 i,B 0 (i+1),L 3 (i+1),H 3 i⟩) : False :=
  physical_four_columns A B L H ha hl hh hl0 hh0 hb0 hf hg
#print axioms P196.OriginalMotifScalarFourColumn.physical_four_columns

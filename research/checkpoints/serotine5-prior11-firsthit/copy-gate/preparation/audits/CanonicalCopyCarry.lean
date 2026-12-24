import P196.Actual196NongrowthAdjacency.CanonicalCopyCarry

set_option autoImplicit false
set_option Elab.async false

#check (P196.Actual196NongrowthAdjacency.CanonicalCopyCarry.column_copies :
    ∀ (d : Nat → Nat) (L g : Nat), L ≤ g →
      ∀ i : Nat, i < L →
        DecimalDigits.columnSum
          (fun j : Nat => if j < L then d j else if g ≤ j then d (j - g) else 0)
          (g + L) i = DecimalDigits.columnSum d L i ∧
        DecimalDigits.columnSum
          (fun j : Nat => if j < L then d j else if g ≤ j then d (j - g) else 0)
          (g + L) (g + i) = DecimalDigits.columnSum d L i)

#check (P196.Actual196NongrowthAdjacency.CanonicalCopyCarry.carry_copies :
    ∀ (n : Nat) (d : Nat → Nat) (L g : Nat),
      (0 < L ∧ (∀ j : Nat, j < L → d j ≤ 9) ∧
        0 < d (L - 1) ∧ DecimalDigits.value d L = n) →
      L ≤ g →
      (L < g ∨ DecimalDigits.carry (DecimalDigits.columnSum d L) L = 0) →
      ∀ i : Nat, i ≤ L →
        DecimalDigits.carry
          (DecimalDigits.columnSum
            (fun j : Nat => if j < L then d j else if g ≤ j then d (j - g) else 0)
            (g + L)) i =
          DecimalDigits.carry (DecimalDigits.columnSum d L) i ∧
        DecimalDigits.carry
          (DecimalDigits.columnSum
            (fun j : Nat => if j < L then d j else if g ≤ j then d (j - g) else 0)
            (g + L)) (g + i) =
          DecimalDigits.carry (DecimalDigits.columnSum d L) i)

#print axioms P196.Actual196NongrowthAdjacency.CanonicalCopyCarry.column_copies
#print axioms P196.Actual196NongrowthAdjacency.CanonicalCopyCarry.carry_copies

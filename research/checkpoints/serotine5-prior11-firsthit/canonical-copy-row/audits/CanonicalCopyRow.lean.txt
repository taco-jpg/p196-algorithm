import P196.Actual196NongrowthAdjacency.CanonicalCopyRow

set_option autoImplicit false
set_option Elab.async false

#check (P196.Actual196NongrowthAdjacency.CanonicalCopyRow.canonical_copyDigits :
    ∀ (n : Nat) (d : Nat → Nat) (L g : Nat),
      (0 < L ∧ (∀ i : Nat, i < L → d i ≤ 9) ∧
        0 < d (L - 1) ∧ DecimalDigits.value d L = n) →
      L ≤ g →
      (0 < g + L ∧
        (∀ i : Nat, i < g + L →
          (if i < L then d i else if g ≤ i then d (i - g) else 0) ≤ 9) ∧
        0 < (if g + L - 1 < L then d (g + L - 1)
          else if g ≤ g + L - 1 then d (g + L - 1 - g) else 0) ∧
        DecimalDigits.value
          (fun i : Nat => if i < L then d i else if g ≤ i then d (i - g) else 0)
          (g + L) = n * (10 ^ g + 1)))

#print axioms P196.Actual196NongrowthAdjacency.CanonicalCopyRow.canonical_copyDigits

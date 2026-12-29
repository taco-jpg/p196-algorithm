import P5AllTime196Exclusion

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization DecimalZeroGap
open P196.Direct196Nongrowth.P5AllTime196Exclusion

set_option autoImplicit false
set_option Elab.async false

-- Full imported types; Prefix is expanded, and the literal seed196 is explicit.
example : ∀ (t : Nat), t ≤ 4 → ∀ (p : Nat → Nat) (L : Nat),
    Canonical (orbit 196 t) p L →
    ¬ (3 ≤ L ∧ columnSum p L 0 = 5 ∧ columnSum p L 1 = 4 ∧
      columnSum p L 2 = 15) :=
  @early196_no_prefix_five_four_fifteen

example : ∀ (t : Nat) (p : Nat → Nat) (L z : Nat),
    Canonical (orbit 196 t) p L → 5 ≤ L → (z = 13 ∨ z = 14) →
    ¬ (columnSum p L 0 = 5 ∧ columnSum p L 1 = 4 ∧
      columnSum p L 2 = 15 ∧ columnSum p L 3 = 9 ∧ columnSum p L 4 = z) :=
  @decimal196_all_time_no_p5

#print axioms early196_no_prefix_five_four_fifteen
#print axioms decimal196_all_time_no_p5

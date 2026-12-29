import P5AllTimePrefix196

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization DecimalZeroGap
open P196.Direct196Nongrowth.P5AllTimePrefix196

set_option autoImplicit false
set_option Elab.async false

-- Full imported contract: all ages, literal196, arbitrary supplied canonical row,
-- no fourth/fifth-column assumptions, and the Prefix predicate expanded.
example : ∀ (t : Nat) (p : Nat → Nat) (L : Nat),
    Canonical (orbit 196 t) p L →
    ¬ (3 ≤ L ∧ columnSum p L 0 = 5 ∧ columnSum p L 1 = 4 ∧
      columnSum p L 2 = 15) :=
  @decimal196_all_time_no_five_four_fifteen

#print axioms decimal196_all_time_no_five_four_fifteen

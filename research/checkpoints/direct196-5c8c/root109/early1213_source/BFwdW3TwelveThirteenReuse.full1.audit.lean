import P196.Direct196Overflow.BFwdW3TwelveThirteenReuse

open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumnProjection
set_option autoImplicit false

#check (Direct196Overflow.BFwdW3TwelveThirteenReuse.actual_twelve_thirteen_three_family_impossible :
  ∀ (t L j : Nat) (d : Nat → Nat),
    j < 2 →
    Canonical (orbit 196 t) d L →
    wordPrefix (columnSum d L) 3 = [12,13,3+9*j] →
    False)

#print axioms Direct196Overflow.BFwdW3TwelveThirteenReuse.actual_twelve_thirteen_three_family_impossible

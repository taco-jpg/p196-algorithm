import P196.Direct196Overflow.BFwdW3LateTwelveThirteenReuse

open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumnProjection SevenColumn.Certificate

set_option autoImplicit false

#check (Direct196Overflow.BFwdW3LateTwelveThirteenReuse.actual_late_twelve_thirteen_three_family_impossible :
  ∀ (t L j : Nat) (d : Nat → Nat),
    j < 2 →
    Canonical (orbit 196 t) d L →
    100 ≤ t →
    wordPrefix (columnSum d L) 3 = [12,13,3+9*j] →
    False)

#check (Direct196Overflow.BFwdW3LateTwelveThirteenReuse.retained_palindrome_entry_membership :
  Agent124.Forward.Mem Agent124.FwdW3.fset [11,0,11] ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset [11,11,0])

#print axioms Direct196Overflow.BFwdW3LateTwelveThirteenReuse.actual_late_twelve_thirteen_three_family_impossible
#print axioms Direct196Overflow.BFwdW3LateTwelveThirteenReuse.retained_palindrome_entry_membership

import P196.Direct196Overflow.AZeroSevenRetainedLoopHistory
open Lychrel196 DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false

example : ∀ (t L k : Nat) (r p : Nat → Nat)
    (_ht : 110 ≤ t)
    (_hr : Canonical (orbit 196 (t-10)) r (L-4))
    (_hp : Canonical (orbit 196 (t-9)) p (L-3))
    (_hcr : DecimalDigits.carry (columnSum r (L-4)) (L-4) = 1)
    (_hrp : ∀ i, i < L-3 →
      nextColumns (columnSum r (L-4)) (L-4) i = columnSum p (L-3) i)
    (_hk : 23 ≤ k) (_hroom : 2*k < L-2)
    (_hfixed : ∀ i, i < 13 →
      columnSum p (L-3) (k+9+i) = if i%2 = 0 then 5 else 4), False :=
  @Direct196Overflow.AZeroSevenRetainedLoopHistory.selected_history_cannot_follow_fixed_loop

#print axioms Direct196Overflow.AZeroSevenRetainedLoopHistory.selected_history_cannot_follow_fixed_loop

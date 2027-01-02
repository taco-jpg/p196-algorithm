import P196.FoldedCarryTransducer.Definitions
import Mathlib.Tactic

/-! Scalar draft; not compiled in this run. Original physical projection is
given in README.md. -/
namespace Opp9DelayedPulseRelay

theorem first_flat_bound (q r : Nat)
    (hq : q ≤ 18) (hr : r ≤ 1) (hc : 10 ≤ q+r) :
    q%10 + (q+r)%10 ≤ 17 := by
  omega

theorem growth_pair_category (a s : Nat)
    (ha : a ≤ 17) (hs : s ≤ 1) (hc : 10 ≤ a+s) :
    a%10 ≤ 7 ∨ a%10 = 9 := by
  omega

theorem second_growth_bound (b t : Nat)
    (hb : b ≤ 7 ∨ b = 9) (ht : t ≤ 1) :
    (b+1)%10+(b+t)/10 ≤ 8 := by
  rcases hb with h | h <;> omega

theorem forced_head_two (c u : Nat)
    (hc : c ≤ 8) (hu : u ≤ 1) :
    2+(c+u)/10 = 2 := by
  omega

end Opp9DelayedPulseRelay

import Mathlib
import P196.FoldedCarryTransducer.Definitions

/-! Draft only: scalar carry complement and joint spatial ledger.
The hypotheses on the two actual fronts still require the physical
concatenation theorem; this file does not assert an infinite orbit.
Not executed in the author's runtime. -/
namespace Opp9BalancedReturn

theorem complementDigit (q l : Nat) (hq : q ≤ 18) (hl : l ≤ 1) :
    (18 - q + (1 - l)) % 10 = 9 - ((q + l) % 10) := by
  omega

theorem complementCarry (q l : Nat) (hq : q ≤ 18) (hl : l ≤ 1) :
    (18 - q + (1 - l)) / 10 = 1 - ((q + l) / 10) := by
  omega

theorem twoFrontLedger
    (x y m e x0 y0 m0 e0 G RL RR : Int)
    (hx : x = x0 + G - RL)
    (hy : y = y0 + RR)
    (hm : 2*m + e = 2*m0 + e0 + G) :
    2*(m-1-y) + (y-x-1) + e =
      2*(m0-1-y0) + (y0-x0-1) + e0 + RL-RR := by
  omega

theorem symmetricBudget
    (s g e s0 g0 e0 RL RR : Int)
    (h : 2*s + g + e = 2*s0 + g0 + e0 + RL-RR)
    (hs : RL = RR) :
    2*s + g + e = 2*s0 + g0 + e0 := by
  omega

end Opp9BalancedReturn

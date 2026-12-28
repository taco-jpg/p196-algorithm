import P196.Direct196Nongrowth.Original24SevenEightOlderCarry

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open P196.Direct196Nongrowth.Original24SevenEightCorrelations
set_option autoImplicit false

example (tau : Nat) (q : Original24Inputs tau) (hLower : 7 ≤ q.r) :
    (CorrelatedOriginal24History q ∧ SevenEightCorrelation q) ∧
    (columnSum q.f q.U 4 = 9 →
      carry (columnSum q.f q.U) 4 = 0 ∧
      carry (columnSum q.f q.U) 5 = 0 ∧
      carry (columnSum q.f q.U) (q.U - 3) = 0 ∧
      carry (columnSum q.f q.U) (q.U - 4) = q.r - 7 ∧
      carry (columnSum q.f q.U) (q.U - 5) = q.r - 7) := by
  exact P196.Direct196Nongrowth.Original24SevenEightOlderCarry.original24_seven_eight_older_following_carry tau q hLower

#print axioms P196.Direct196Nongrowth.Original24SevenEightOlderCarry.original24_seven_eight_older_following_carry

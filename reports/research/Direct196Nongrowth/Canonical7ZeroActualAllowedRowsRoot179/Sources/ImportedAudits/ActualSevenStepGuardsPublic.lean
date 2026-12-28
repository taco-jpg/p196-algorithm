import P196.Direct196Nongrowth.HighSeventeenZeroActualGuard

set_option autoImplicit false
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (t W : Nat) (f v : Nat → Nat)
    (ht : 3≤t) (hf : Canonical (orbit 196 (t-3)) f W)
    (hSame : iterPairs (columnSum f W) W 7=(W+4,v))
    (hvZero : carry v (W+4)=0)
    (hvOneZero : carry (nextColumns v (W+4)) (W+4)=0)
    (hvTwoZero : carry (nextColumns (nextColumns v (W+4)) (W+4)) (W+4)=0)
    (hPal : Palindrome (orbit 196 (t+7)))
    (i : Nat) (hi : i<W+4) :
    _root_.Direct196Nongrowth.DoubleLowGuard (v i)
      (carry v i+carry v (W+4-1-i))
      (carry (nextColumns v (W+4)) i+
        carry (nextColumns v (W+4)) (W+4-1-i)) := by
  exact P196.Direct196Nongrowth.HighSeventeenZeroActualGuard.actual_seven_step_guards_public
    t W f v ht hf hSame hvZero hvOneZero hvTwoZero hPal i hi

#print axioms P196.Direct196Nongrowth.HighSeventeenZeroActualGuard.actual_seven_step_guards_public

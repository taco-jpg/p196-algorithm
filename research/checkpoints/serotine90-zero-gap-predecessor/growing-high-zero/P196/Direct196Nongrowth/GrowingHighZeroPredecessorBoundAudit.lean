import P196.Direct196Nongrowth.GrowingHighZeroPredecessorBound

open DecimalDigits FoldedDecimal DecimalZeroGap
open P196.Direct196Nongrowth.GrowingHighZeroPredecessorBound

set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hc : carry q L = 1)
    (hIndex : i + 2 < L + 1)
    (hHigh : 11 ≤ nextColumns q L (i + 1))
    (hZero : nextColumns q L (i + 2) = 0) :
    nextColumns q L i ≤ nextColumns q L (i + 1) :=
  growing_high_zero_preceding_le q L i ha hc hIndex hHigh hZero

example
    (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hc : carry q L = 1)
    (hIndex : i + 2 < L + 1) :
    ¬ (nextColumns q L i = 13 ∧
      nextColumns q L (i + 1) = 12 ∧ nextColumns q L (i + 2) = 0) :=
  growing_no_thirteen_twelve_zero q L i ha hc hIndex

example :
    Admissible 12 thresholdTenCounterWord ∧
    carry thresholdTenCounterWord 12 = 1 ∧
    nextColumns thresholdTenCounterWord 12 1 = 18 ∧
    nextColumns thresholdTenCounterWord 12 2 = 10 ∧
    nextColumns thresholdTenCounterWord 12 3 = 0 :=
  threshold_ten_counterexample

#print axioms growing_high_zero_preceding_le
#print axioms growing_no_thirteen_twelve_zero
#print axioms threshold_ten_counterexample

import P196.Direct196Nongrowth.GrowingZeroLowNineTail
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.GrowingZeroLowNineTail
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

example
    (a b x y : Nat) (ha : a ≤ 18) (hx : x ≤ 1) (hy : y ≤ 1)
    (hBackA : 1 = (a + x) / 10)
    (hEmit : b = a % 10) (hBackB : 1 = (b + y) / 10) :
    a = 9 ∧ a / 10 = 0 ∧ x = 1 ∧ y = 1 := by
  exact zero_low_nine_step_core a b x y ha hx hy hBackA hEmit hBackB

example
    (q f : Nat → Nat) (K L start : Nat)
    (hq : Admissible K q) (hf : Admissible L f)
    (hLK : L = K + 1) (hStart : start < K)
    (hGrow : carry q K = 1)
    (hMap : ∀ i, i < L → nextColumns q K i = f i)
    (hNine : q start = 9)
    (hLow : carry q (start + 1) = 0)
    (hBackQ : carry q (K - (start + 1)) = 1)
    (hBackF : carry f (L - (start + 1)) = 1) : False := by
  exact growing_zero_low_nine_tail_impossible q f K L start hq hf hLK hStart hGrow hMap hNine hLow hBackQ hBackF

example
    (q f : Nat → Nat) (K L start : Nat)
    (hq : Admissible K q) (hf : Admissible L f)
    (hLK : L = K + 1) (hStart : start < K)
    (hGrow : carry q K = 1)
    (hMap : ∀ i, i < L → nextColumns q K i = f i)
    (hNine : q start = 9)
    (hLow : carry q (start + 1) = 0)
    (hBackQ : carry q (K - (start + 1)) = 1) :
    carry f (L - (start + 1)) = 0 := by
  exact growing_zero_low_nine_output_reverse_zero q f K L start hq hf hLK hStart hGrow hMap hNine hLow hBackQ

#print axioms P196.Direct196Nongrowth.GrowingZeroLowNineTail.zero_low_nine_step_core
#print axioms P196.Direct196Nongrowth.GrowingZeroLowNineTail.growing_zero_low_nine_tail_impossible
#print axioms P196.Direct196Nongrowth.GrowingZeroLowNineTail.growing_zero_low_nine_output_reverse_zero

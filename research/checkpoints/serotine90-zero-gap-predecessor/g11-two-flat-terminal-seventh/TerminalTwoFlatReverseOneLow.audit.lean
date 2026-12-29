import P196.Direct196Nongrowth.TerminalTwoFlatReverseOneLow

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.TerminalTwoFlatReverseOneLow
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (e b d x y : Nat) (he : e ≤ 18) (hx : x ≤ 1) (hy : y ≤ 1)
    (hEBack : 1 = (e + x) / 10)
    (hEB : b = e % 10 + (e + x) % 10)
    (hBBack : 1 = (b + y) / 10)
    (hBD : d = b % 10 + (b + y) % 10)
    (hLow : d ≤ 9) :
    TwoFlatReverseOneLowCases e b d x y := by
  exact two_flat_reverse_one_low_cases e b d x y he hx hy hEBack hEB hBBack hBD hLow

example
    (e : Nat → Nat) (M i : Nat) (he : Admissible M e) (hi : i < M)
    (hcE : carry e M = 0)
    (hcB : carry (nextColumns e M) M = 0)
    (hLowE : carry e i = 0)
    (hLowB : carry (nextColumns e M) i = 0)
    (hBackE : carry e (M - i) = 1)
    (hBackB : carry (nextColumns e M) (M - i) = 1)
    (hLowD : nextColumns (nextColumns e M) M i ≤ 9) :
    TwoFlatReverseOneLowCases (e i) (nextColumns e M i)
      (nextColumns (nextColumns e M) M i)
      (carry e (M - (i + 1))) (carry (nextColumns e M) (M - (i + 1))) := by
  exact physical_two_flat_reverse_one_low
    e M i he hi hcE hcB hLowE hLowB hBackE hBackB hLowD

#print axioms P196.Direct196Nongrowth.TerminalTwoFlatReverseOneLow.two_flat_reverse_one_low_cases
#print axioms P196.Direct196Nongrowth.TerminalTwoFlatReverseOneLow.physical_two_flat_reverse_one_low

import P196.Direct196Nongrowth.Earlier000GeneralGrowingNineTail

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000GeneralGrowingNineTail
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

example
    (e c : Nat → Nat) (K L start : Nat)
    (he : Admissible K e) (hc : Admissible L c)
    (hLK : L = K + 1) (hStart : start < K)
    (hGrow : carry e K = 1)
    (hMap : ∀ i, i < L → nextColumns e K i = c i)
    (hHead : e 0 ≠ 9) (hNine : e start = 9)
    (hLow : carry e (start + 1) = 1)
    (hBackE : carry e (K - (start + 1)) = 0)
    (hBackC : carry c (L - (start + 1)) = 0) : False := by
  exact growing_nine_tail_from_index e c K L start he hc hLK hStart hGrow hMap hHead hNine hLow hBackE hBackC

example
    (g f : Nat → Nat) (J M : Nat)
    (hg : Admissible J g) (hf : Admissible M f)
    (hJ : 6 ≤ J) (hMJ : M = J + 1)
    (hGrow : carry g J = 1)
    (hMap : ∀ i, i < M → nextColumns g J i = f i)
    (hHead : g 0 ≠ 9) (hG5 : g 5 = 9)
    (hLow6 : carry g 6 = 1) (hBack6 : carry g (J - 6) = 0) :
    carry f (M - 6) = 1 := by
  exact growing_sixth_nine_output_reverse_one g f J M hg hf hJ hMJ hGrow hMap hHead hG5 hLow6 hBack6

#print axioms growing_nine_tail_from_index
#print axioms growing_sixth_nine_output_reverse_one

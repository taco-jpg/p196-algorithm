import P196.Direct196Nongrowth.CorrectedGrowthImage

open DecimalDigits FoldedDecimal
open P196.Direct196Nongrowth.CorrectedGrowthImage
set_option autoImplicit false
set_option Elab.async false

example
    (x w : Nat → Nat) (L r K : Nat)
    (hx : Admissible L x) (hw : Admissible K w)
    (hWidth : K + 2 * r = L) (hK : 2 ≤ K)
    (hShape : w 0 = x r + 1 ∧ w (K - 1) = x r + 1 ∧
      ∀ i, 0 < i → i < K - 1 → w i = x (r + i))
    (hGrow : carry w K = 1) :
    GrowthImageTransport x w L r K := by
  exact corrected_growth_image_transport x w L r K hx hw hWidth hK hShape hGrow

#print axioms P196.Direct196Nongrowth.CorrectedGrowthImage.corrected_growth_image_transport

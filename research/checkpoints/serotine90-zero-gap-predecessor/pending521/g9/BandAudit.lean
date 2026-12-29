import P196.Direct196Nongrowth.Earlier000NineTenLowImage
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000NineTenLowImage
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L : Nat) (hL : 0 < L) (hHead : q 0 = 10)
    (hBand : ∀ i, i < L → q i = 9 ∨ q i = 10) :
    (∀ i, i ≤ L → 0 < i → carry q i = 1) ∧
    (∀ i, i < L → output q i ≤ 1) ∧
    carry q L = 1 ∧ nextWidth q L = L + 1 ∧
    (∀ i, i < L + 1 → nextColumns q L i ≤ 2) ∧
    BadWord (L + 1) (nextColumns q L) := by
  exact nine_ten_growing_image_small q L hL hHead hBand

example (n L : Nat) (d : Nat → Nat) (hcan : Canonical n d L)
    (hHead : columnSum d L 0 = 10)
    (hBand : ∀ i, i < L → columnSum d L i = 9 ∨ columnSum d L i = 10) :
    Palindrome (orbit n 2) := by
  exact canonical_nine_ten_palindrome_after_two n L d hcan hHead hBand

example (T W : Nat) (g : Nat → Nat) (hT : 3 ≤ T)
    (hg : Canonical (orbit 196 (T - 3)) g W)
    (hHead : columnSum g W 0 = 10)
    (hBand : ∀ i, i < W → columnSum g W i = 9 ∨ columnSum g W i = 10) :
    Palindrome (orbit 196 (T - 1)) := by
  exact actual_nine_ten_earlier_palindrome T W g hT hg hHead hBand

#print axioms nine_ten_growing_image_small
#print axioms canonical_nine_ten_palindrome_after_two
#print axioms actual_nine_ten_earlier_palindrome

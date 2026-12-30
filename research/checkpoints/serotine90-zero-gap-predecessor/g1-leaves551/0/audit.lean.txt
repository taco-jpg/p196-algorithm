import P196.Direct196Nongrowth.Earlier000TenOneSixTenAncestorSeventh

open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000TenOneSixTenAncestorSeventh
set_option autoImplicit false
set_option Elab.async false

example
    (q u : Nat → Nat) (K L : Nat)
    (hq : Admissible K q) (hK : 8 ≤ K) (hLK : L = K + 1)
    (hGrow : carry q K = 1)
    (hMap : ∀ i, i < L → nextColumns q K i = u i)
    (hQ5 : q 5 = 4) (hQL6 : carry q 6 = 0)
    (hQB5 : carry q (K - 5) = 0) (hU6 : u 6 = 5) :
    q 6 = 1 + 9 * carry q (K - 6) ∧
    carry q 7 = carry q (K - 6) ∧ u 7 ≤ 11 ∧
    (u 7 = 9 →
      q 7 = 8 + 9 * carry q (K - 7) ∧
      carry q 8 = carry q (K - 7)) :=
  physical_four_five_growing_seventh q u K L hq hK hLK hGrow hMap hQ5 hQL6 hQB5 hU6

#print axioms P196.Direct196Nongrowth.Earlier000TenOneSixTenAncestorSeventh.physical_four_five_growing_seventh

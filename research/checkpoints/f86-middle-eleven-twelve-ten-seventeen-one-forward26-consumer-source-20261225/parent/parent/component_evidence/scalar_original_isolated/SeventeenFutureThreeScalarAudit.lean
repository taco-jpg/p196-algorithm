import SeventeenFutureThreeScalar

open P196.Research.SeventeenSurvivingRows
set_option autoImplicit false
set_option Elab.async false

example
    (q e f g b c : Nat) (he : e ≤ 1) (hf : f ≤ 1) (hg : g ≤ 1)
    (hq : q = 5 ∨ q = 9 ∨ q = 14)
    (hb : b = (q + 1) % 10 + (17 + (q + e) / 10) % 10)
    (hc : c = b % 10 + (b + f) % 10)
    (hLower : 9 ≤ b) (hSmall : (c + 1) % 10 + (c + g) % 10 ≤ 9) :
    False :=
  future_three_values_impossible q e f g b c he hf hg hq hb hc hLower hSmall


#print axioms future_three_values_impossible

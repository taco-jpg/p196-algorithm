import SeventeenSurvivingRows

open DecimalDigits FoldedDecimal Lychrel196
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

example
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hL : 25 ≤ L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (h18 : q 18 = 17) (h19 : q 19 = 16)
    (h20 : q 20 = 12) (h21 : q 21 = 10) (h22 : q 22 = 17) :
    q 23 ≠ 5 ∧ q 23 ≠ 9 ∧ q 23 ≠ 14 :=
  seventeen_future_three_exclusions q L hq hB hL hg hB0 hC0 hsmall h18 h19 h20 h21 h22

#print axioms seventeen_future_three_exclusions

example
    (p u t r q a b c : Nat)
    (hpLo : 2 ≤ p) (hpHi : p ≤ 9)
    (hu : u = (p + 1) % 10 + 9)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (_hU : 1 = (u + a) / 10)
    (hT : 1 = (t + b) / 10)
    (hR : 0 = (r + c) / 10)
    (ht : t = u % 10 + (u + a) % 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hq : q = r % 10 + (r + c) % 10) (hNotZero : q ≠ 0)
    (hNotU14 : u ≠ 14) (hNot3 : q ≠ 3) (hNot4 : q ≠ 4)
    (hNot13 : q ≠ 13) (hNot18 : q ≠ 18)
    (hNot5 : q ≠ 5) (hNot9 : q ≠ 9) (hNot14 : q ≠ 14) :
    (p = 9 ∧ u = 9 ∧ t = 9 ∧ r = 0 ∧ q = 1 ∧ a = 1 ∧ b = 1 ∧ c = 1) ∨
    (p = 5 ∧ u = 15 ∧ t = 10 ∧ r = 1 ∧ q = 2 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
    (p = 5 ∧ u = 15 ∧ t = 11 ∧ r = 3 ∧ q = 6 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
    (p = 5 ∧ u = 15 ∧ t = 11 ∧ r = 3 ∧ q = 7 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
    (p = 5 ∧ u = 15 ∧ t = 11 ∧ r = 4 ∧ q = 8 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
    (p = 6 ∧ u = 16 ∧ t = 12 ∧ r = 5 ∧ q = 10 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
    (p = 6 ∧ u = 16 ∧ t = 12 ∧ r = 5 ∧ q = 11 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
    (p = 6 ∧ u = 16 ∧ t = 12 ∧ r = 6 ∧ q = 12 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
    (p = 6 ∧ u = 16 ∧ t = 13 ∧ r = 7 ∧ q = 15 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
    (p = 6 ∧ u = 16 ∧ t = 13 ∧ r = 8 ∧ q = 16 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
    (p = 6 ∧ u = 16 ∧ t = 13 ∧ r = 8 ∧ q = 17 ∧ a = 1 ∧ b = 1 ∧ c = 1) :=
  surviving_eleven_rows p u t r q a b c hpLo hpHi hu ha hb hc _hU hT hR ht hr hq hNotZero hNotU14 hNot3 hNot4 hNot13 hNot18 hNot5 hNot9 hNot14

#print axioms surviving_eleven_rows

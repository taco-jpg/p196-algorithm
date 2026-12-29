import P196.Direct196Nongrowth.Earlier000NineSevenElevenEighthScalar

open P196.Direct196Nongrowth.Earlier000NineSevenElevenEighthScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

example
    (a b c x y z : Nat) (hx : x ≤ 1) (_hy : y ≤ 1) (_hz : z ≤ 1)
    (hA3 : 3 ≤ a)
    (hAReverse : 0 = (a + x) / 10)
    (hBReverse : 0 = (b + y) / 10)
    (hCReverse : 0 = (c + z) / 10)
    (hAB : b = a % 10 + (a + x) % 10)
    (hBC : c = (b + 1) % 10 + (b + y) % 10) :
    a = 4 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 0 := by
  exact zero_reverse_lower_three a b c x y z hx _hy _hz hA3 hAReverse hBReverse hCReverse hAB hBC

example
    (s q z e : Nat) (hS1 : 1 ≤ s) (hz : z ≤ 1) (he : e ≤ 1)
    (hBack : 0 = (s + e) / 10)
    (hQ : q = 1 + 9 * z)
    (hEmit : q = (s + 1) % 10 + (s + e) % 10) :
    s = 4 ∧ q = 10 ∧ z = 1 ∧ e = 1 := by
  exact eleven_flat_four_source s q z e hS1 hz he hBack hQ hEmit

example
    (s q u x y : Nat) (hS12 : s ≤ 12) (hx : x ≤ 1) (hy : y ≤ 1)
    (hBack : 1 = (s + x) / 10)
    (hSQ : q = s % 10 + (s + x) % 10)
    (hQU : u = (q + 1) % 10 + (10 + y) % 10)
    (hU9 : 9 ≤ u) :
    False := by
  exact small_high_flat_to_ten_growing_impossible s q u x y hS12 hx hy hBack hSQ hQU hU9

#print axioms P196.Direct196Nongrowth.Earlier000NineSevenElevenEighthScalar.zero_reverse_lower_three
#print axioms P196.Direct196Nongrowth.Earlier000NineSevenElevenEighthScalar.eleven_flat_four_source
#print axioms P196.Direct196Nongrowth.Earlier000NineSevenElevenEighthScalar.small_high_flat_to_ten_growing_impossible

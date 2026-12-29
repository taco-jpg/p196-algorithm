import P196.Direct196Nongrowth.Earlier000NineSevenTwelveSuccessorScalar

open P196.Direct196Nongrowth.Earlier000NineSevenTwelveSuccessorScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

example
    (a b c x y z : Nat) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hA2 : 2 ≤ a)
    (hAReverse : 0 = (a + x) / 10)
    (hBReverse : 0 = (b + y) / 10)
    (hCReverse : 0 = (c + z) / 10)
    (hAB : b = a % 10 + (a + x) % 10)
    (hBC : c = (b + 1) % 10 + (b + y) % 10) :
    (a = 2 ∧ b = 4 ∧ c = 9 ∧ x = 0 ∧ y = 0 ∧ z = 0) ∨
    (a = 4 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 0) := by
  exact zero_reverse_lower_two a b c x y z hx hy hz hA2 hAReverse hBReverse hCReverse hAB hBC

example
    (a x y : Nat) (hx : x ≤ 1)
    (hReverse : x = (a + y) / 10)
    (hOutput : 2 = (a + 1) % 10 + (12 + x) % 10) :
    a = 9 ∧ x = 0 ∧ y = 0 ∧ (a + 1) / 10 = 1 := by
  exact twelve_emits_two_nine_seed a x y hx hReverse hOutput

example
    (s q z e : Nat) (hs : s ≤ 18) (hz : z ≤ 1) (he : e ≤ 1)
    (hBack : 1 = (s + e) / 10)
    (hQ : q = 1 + 9 * z)
    (hEmit : q = (s + 1) % 10 + (s + e) % 10) :
    SevenTwelveSuccessorRows q s z e := by
  exact fifteen_flat_one_ten_sources s q z e hs hz he hBack hQ hEmit

example
    (s q z e : Nat) (hs : s ≤ 18) (hz : z ≤ 1) (he : e ≤ 1)
    (hBack : 1 = (s + e) / 10)
    (hQ : q = 1 + 9 * z)
    (hEmit : q = (s + 1) % 10 + (s + e) % 10) :
    (fun (q s z e : Nat) =>
(q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1)) q s z e := by
  exact fifteen_flat_one_ten_sources s q z e hs hz he hBack hQ hEmit

#print axioms P196.Direct196Nongrowth.Earlier000NineSevenTwelveSuccessorScalar.zero_reverse_lower_two
#print axioms P196.Direct196Nongrowth.Earlier000NineSevenTwelveSuccessorScalar.twelve_emits_two_nine_seed
#print axioms P196.Direct196Nongrowth.Earlier000NineSevenTwelveSuccessorScalar.fifteen_flat_one_ten_sources

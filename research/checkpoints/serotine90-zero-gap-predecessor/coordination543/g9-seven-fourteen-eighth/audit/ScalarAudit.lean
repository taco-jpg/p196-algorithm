import P196.Direct196Nongrowth.Earlier000NineSevenFourteenEighthScalar

open P196.Direct196Nongrowth.Earlier000NineSevenFourteenEighthScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (s q u k e t : Nat)
    (hs : s ≤ 18) (hq : q ≤ 18)
    (hk : k ≤ 1) (he : e ≤ 1) (ht : t ≤ 1)
    (hu : 9 ≤ u)
    (hSReverse : 1 = (s + e) / 10)
    (hQReverse : k = (q + t) / 10)
    (hSQ : q = (s + 1) % 10 + (s + e) % 10)
    (hQU : u = (q + 1) % 10 + (10 + k) % 10) :
    SevenFourteenEighthRows s q u k e := by
  exact fourteen_eighth_rows s q u k e t hs hq hk he ht hu hSReverse hQReverse hSQ hQU

example
    (s q u k e t : Nat)
    (hs : s ≤ 18) (hq : q ≤ 18)
    (hk : k ≤ 1) (he : e ≤ 1) (ht : t ≤ 1)
    (hu : 9 ≤ u)
    (hSReverse : 1 = (s + e) / 10)
    (hQReverse : k = (q + t) / 10)
    (hSQ : q = (s + 1) % 10 + (s + e) % 10)
    (hQU : u = (q + 1) % 10 + (10 + k) % 10) :
    ((fun (s q u k e : Nat) =>
(s = 13 ∧ q = 8 ∧ u = 9 ∧ k = 0 ∧ e = 1) ∨
  (s = 18 ∧ q = 17 ∧ u = 9 ∧ k = 1 ∧ e = 0) ∨
  (s = 18 ∧ q = 18 ∧ u = 10 ∧ k = 1 ∧ e = 1)) s q u k e) := by
  exact fourteen_eighth_rows s q u k e t hs hq hk he ht hu hSReverse hQReverse hSQ hQU

example
    (a p z r : Nat) (ha : a ≤ 18) (hp : p ≤ 1)
    (hz : z ≤ 1) (hr : r ≤ 1)
    (hReverse : z = (a + r) / 10)
    (hEmit : 18 = (a + p) % 10 + (8 + 9 * p + z) % 10) :
    a = 9 ∧ p = 0 ∧ z = 1 ∧ r = 1 ∧ (a + p) / 10 = 0 := by
  exact eight_emits_eighteen_nine_seed a p z r ha hp hz hr hReverse hEmit

#print axioms fourteen_eighth_rows
#print axioms eight_emits_eighteen_nine_seed

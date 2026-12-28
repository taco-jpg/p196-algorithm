import SeventeenOneU26OneQ28TwoScalar30
open P196.Research.SeventeenOneU26OneQ28TwoScalar30
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

example : ∀ (x y : Fin 19) (a b c : Fin 2),
    b.val = (nextP30 x.val y.val a.val + c.val) / 10 →
    ((nextU29 x.val y.val a.val b.val = 1 ∨ nextU29 x.val y.val a.val b.val = 2) →
      nextU30 x.val y.val a.val b.val ≤ 12) ∧
    ((nextU29 x.val y.val a.val b.val = 3 ∨ nextU29 x.val y.val a.val b.val = 4) →
      3 ≤ nextU30 x.val y.val a.val b.val) := finite_AP30_port

example (x y a b c u v : Nat)
    (hx : x ≤ 18) (hy : y ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (he : b = (nextP30 x y a + c) / 10)
    (hu : u = nextU29 x y a b) (hv : v = nextU30 x y a b) :
    ((u = 1 ∨ u = 2) → v ≤ 12) ∧ ((u = 3 ∨ u = 4) → 3 ≤ v) := same_ancestor_ten_next_port x y a b c u v hx hy ha hb hc he hu hv

example (u t r a b c : Nat)
    (hu : (u + a) / 10 = 0) (ht : (t + b) / 10 = 0) (hr : (r + c) / 10 = 0)
    (et : t = u % 10 + (u + a) % 10)
    (er : r = t % 10 + (t + b) % 10) : u ≤ 2 := three_zero_back_small u t r a b c hu ht hr et er

example (u t r a b c : Nat)
    (hu12 : u ≤ 12) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hu : (u + a) / 10 = 1) (ht : (t + b) / 10 = 1) (hr : (r + c) / 10 = 1)
    (et : t = u % 10 + (u + a) % 10)
    (er : r = t % 10 + (t + b) % 10) :
    u = 9 ∧ t = 9 ∧ r = 9 ∧ a = 1 ∧ b = 1 ∧ c = 1 := three_one_back_nines u t r a b c hu12 ha hb hc hu ht hr et er

#print axioms finite_AP30_port
#print axioms same_ancestor_ten_next_port
#print axioms three_zero_back_small
#print axioms three_one_back_nines

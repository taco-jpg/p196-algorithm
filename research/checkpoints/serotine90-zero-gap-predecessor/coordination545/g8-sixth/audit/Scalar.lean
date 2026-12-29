import P196.Direct196Nongrowth.Earlier000TenEightEightSixthAncestorScalar

open P196.Direct196Nongrowth.Earlier000TenEightEightSixthAncestorScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

example
    (a p x y : Nat) (ha : a ≤ 18) (hp : p ≤ 1) (hx : x ≤ 1)
    (hBack : x = (a + y) / 10)
    (hEmit : 4 = (a + p) % 10 + (4 + 9 * p + x) % 10) :
    a = 9 * x ∧ (a + p) / 10 = x := by
  exact four_minimum_boundary_source a p x y ha hp hx hBack hEmit

example
    (q u z y : Nat) (hq : q ≤ 18) (hy : y ≤ 1)
    (hBack : z = (q + y) / 10)
    (hEmit : u = (q + 1) % 10 + z) (hSmall : u ≤ 1) :
    (q = 0 ∧ u = 1 ∧ z = 0) ∨ (q = 9 ∧ u = z ∧ y = z) := by
  exact growing_ten_small_sources q u z y hq hy hBack hEmit hSmall

example
    (s5 s6 q6 u6 p x y z : Nat)
    (hSide : (s5 = 4 ∧ p = 0 ∧ s6 ≤ 10) ∨ (s5 = 14 ∧ p = 1))
    (hs : s6 ≤ 18) (hq : q6 ≤ 18) (hx : x ≤ 1) (hy : y ≤ 1)
    (hSBack : 1 = (s6 + x) / 10)
    (hSQ : q6 = (s6 + p) % 10 + (s6 + x) % 10)
    (hQBack : z = (q6 + y) / 10)
    (hQU : u6 = (q6 + 1) % 10 + z) (hSmall : u6 ≤ 1) :
    TenEightEightSixthRows s5 s6 q6 u6 z x y := by
  exact matched_sixth_ancestor_rows s5 s6 q6 u6 p x y z hSide hs hq hx hy hSBack hSQ hQBack hQU hSmall

example
    (s5 s6 q6 u6 p x y z : Nat)
    (hSide : (s5 = 4 ∧ p = 0 ∧ s6 ≤ 10) ∨ (s5 = 14 ∧ p = 1))
    (hs : s6 ≤ 18) (hq : q6 ≤ 18) (hx : x ≤ 1) (hy : y ≤ 1)
    (hSBack : 1 = (s6 + x) / 10)
    (hSQ : q6 = (s6 + p) % 10 + (s6 + x) % 10)
    (hQBack : z = (q6 + y) / 10)
    (hQU : u6 = (q6 + 1) % 10 + z) (hSmall : u6 ≤ 1) :
    (s5 = 4 ∧ s6 = 10 ∧ q6 = 0 ∧ u6 = 1 ∧ z = 0 ∧ x = 0) ∨
  (s5 = 4 ∧ s6 = 9 ∧ q6 = 9 ∧ u6 = z ∧ y = z ∧ x = 1) ∨
  (s5 = 14 ∧ s6 = 9 ∧ q6 = 0 ∧ u6 = 1 ∧ z = 0 ∧ x = 1) ∨
  (s5 = 14 ∧ s6 = 14 ∧ q6 = 9 ∧ u6 = z ∧ y = z ∧ x = 0) := by
  exact matched_sixth_ancestor_rows s5 s6 q6 u6 p x y z hSide hs hq hx hy hSBack hSQ hQBack hQU hSmall

#print axioms four_minimum_boundary_source
#print axioms growing_ten_small_sources
#print axioms matched_sixth_ancestor_rows

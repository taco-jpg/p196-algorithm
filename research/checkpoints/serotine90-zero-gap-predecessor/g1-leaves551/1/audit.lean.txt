import P196.Direct196Nongrowth.Earlier000TenEightEightAncestorScalar

open P196.Direct196Nongrowth.Earlier000TenEightEightAncestorScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

example
    (q4 s4 q5 s5 p x y : Nat)
    (hFourth : (q4 = 7 ∧ s4 = 13 ∧ p = 0) ∨
      (q4 = 16 ∧ s4 = 17 ∧ p = 1))
    (hLower : s4 ≤ s5 + 10) (hx : x ≤ 1) (hy : y ≤ 1)
    (hQ5 : q5 = 1 + 9 * x)
    (hBack : p = (s5 + y) / 10)
    (hEmit : q5 = (s5 + 1) % 10 + (s5 + y) % 10) :
    TenEightEightAncestorFifthCases q4 s4 q5 s5 x y := by
  exact flat_one_ten_ancestor_sources q4 s4 q5 s5 p x y hFourth hLower hx hy hQ5 hBack hEmit

example
    (q4 s4 q5 s5 p x y : Nat)
    (hFourth : (q4 = 7 ∧ s4 = 13 ∧ p = 0) ∨
      (q4 = 16 ∧ s4 = 17 ∧ p = 1))
    (hLower : s4 ≤ s5 + 10) (hx : x ≤ 1) (hy : y ≤ 1)
    (hQ5 : q5 = 1 + 9 * x)
    (hBack : p = (s5 + y) / 10)
    (hEmit : q5 = (s5 + 1) % 10 + (s5 + y) % 10) :
    (q4 = 7 ∧ s4 = 13 ∧ q5 = 10 ∧ s5 = 4 ∧ x = 1 ∧ y = 1) ∨
  (q4 = 16 ∧ s4 = 17 ∧ q5 = 1 ∧ s5 = 10 ∧ x = 0 ∧ y = 0) ∨
  (q4 = 16 ∧ s4 = 17 ∧ q5 = 10 ∧ s5 = 14 ∧ x = 1 ∧ y = 1) := by
  exact flat_one_ten_ancestor_sources q4 s4 q5 s5 p x y hFourth hLower hx hy hQ5 hBack hEmit

example
    (s q u x y : Nat) (hs : 1 ≤ s) (hx : x ≤ 1) (hy : y ≤ 1)
    (hBack : 0 = (s + x) / 10)
    (hSQ : q = (s + 1) % 10 + (s + x) % 10)
    (hQU : u = q % 10 + (1 + (q + y) / 10) % 10) :
    2 ≤ u := by
  exact flat_one_then_growing_one_lower_two s q u x y hs hx hy hBack hSQ hQU

#print axioms flat_one_ten_ancestor_sources
#print axioms flat_one_then_growing_one_lower_two

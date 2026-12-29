import P196.Direct196Nongrowth.Earlier000TenFourthOneScalars

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

example
    (a b c x y z : Nat) (hc : c ≤ 9)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hAB : b + 20 = 2 * a + 1 + x)
    (hBC : c = 2 * b + y)
    (hCG : 1 + 10 * ((c + 1) / 10) = 2 * c + 1 + z) :
    a = 9 ∧ b = 0 ∧ c = 0 ∧ x = 1 ∧ y = 0 ∧ z = 0 := by
  exact P196.Direct196Nongrowth.Earlier000TenFourthOneScalars.ten_one_fifth_ports a b c x y z hc hx hy hz hAB hBC hCG

#print axioms P196.Direct196Nongrowth.Earlier000TenFourthOneScalars.ten_one_fifth_ports

example
    (a b c g x y z : Nat) (ha : a ≤ 18)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hA : 1 = (a + x) / 10)
    (hB : 0 = (b + y) / 10)
    (hC : 0 = (c + z) / 10)
    (hAB : b = (a + 1) % 10 + (a + x) % 10)
    (hBC : c = b % 10 + (b + y) % 10)
    (hCG : g = c % 10 + (c + z) % 10) :
    (a = 9 ∨ a = 10 ∨ a = 11) ∧
    b ≤ 4 ∧ c ≤ 9 ∧
    (a + 1) / 10 = 1 ∧ b / 10 = 0 ∧ c / 10 = 0 ∧
    b + 20 = 2 * a + 1 + x ∧ c = 2 * b + y ∧ g = 2 * c + z ∧
    g + 76 = 8 * a + 4 * x + 2 * y + z ∧ g ≤ 18 := by
  exact P196.Direct196Nongrowth.Earlier000TenFourthOneScalars.one_zero_zero_sixth_range a b c g x y z ha hx hy hz hA hB hC hAB hBC hCG

#print axioms P196.Direct196Nongrowth.Earlier000TenFourthOneScalars.one_zero_zero_sixth_range

example
    (a q s x y z : Nat)
    (ha9 : 9 ≤ a) (ha11 : a ≤ 11) (hs7 : 7 ≤ s)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hSBack : 0 = (s + z) / 10)
    (hSQ : q = (s + 1) % 10 + (s + z) % 10)
    (hQBack : x = (q + y) / 10)
    (hQU : a = (q + 1) % 10 + (15 + x) % 10) :
    False := by
  exact P196.Direct196Nongrowth.Earlier000TenFourthOneScalars.high_seventeen_ancestor_impossible a q s x y z ha9 ha11 hs7 hx hy hz hSBack hSQ hQBack hQU

#print axioms P196.Direct196Nongrowth.Earlier000TenFourthOneScalars.high_seventeen_ancestor_impossible

example
    (a q s y z : Nat)
    (ha9 : 9 ≤ a) (ha11 : a ≤ 11) (hs18 : s ≤ 18)
    (hy : y ≤ 1) (hz : z ≤ 1)
    (hSBack : 1 = (s + z) / 10)
    (hSQ : q = (s + 1) % 10 + (s + z) % 10)
    (hQBack : 0 = (q + y) / 10)
    (hQU : a = q % 10 + 6) :
    (a = 9 ∧ q = 3 ∧ s = 11 ∧ z = 0) ∨
    (a = 10 ∧ q = 4 ∧ s = 11 ∧ z = 1) ∨
    (a = 11 ∧ q = 5 ∧ s = 12 ∧ z = 0) := by
  exact P196.Direct196Nongrowth.Earlier000TenFourthOneScalars.low_twelve_ancestor_sixth_cases a q s y z ha9 ha11 hs18 hy hz hSBack hSQ hQBack hQU

#print axioms P196.Direct196Nongrowth.Earlier000TenFourthOneScalars.low_twelve_ancestor_sixth_cases


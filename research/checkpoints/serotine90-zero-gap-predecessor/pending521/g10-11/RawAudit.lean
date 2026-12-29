import P196.Direct196Nongrowth.Earlier000TenElevenFifth

open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000NineFourthScalar
open P196.Direct196Nongrowth.Earlier000NineFourthPhysical
open P196.Direct196Nongrowth.Earlier000TenElevenFifth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000

/-- Complete imported named contract. -/
example
    (a b c g x y z : Nat)
    (hP : FourthNineProfiles a b c g x y z)
    (hg : g = 10 ∨ g = 11) :
    FourthNineProfiles a b c g x y z ∧
    a = 13 ∧ b = 7 ∧ c = 15 ∧ x = 1 ∧ y = 0 ∧ z = g - 10 :=
  ten_eleven_fourth_ports a b c g x y z hP hg

/-- Complete expanded imported result; no dropped physical port. -/
example
    (a b c g x y z : Nat)
    (hP : FourthNineProfiles a b c g x y z)
    (hg : g = 10 ∨ g = 11) :
    (  a ≤ 18 ∧ x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1 ∧
  1 = (a + x) / 10 ∧
  0 = (b + y) / 10 ∧
  1 = (c + z) / 10 ∧
  b + 10 * (a / 10 + 1) = 2 * a + x ∧
  c + 10 * ((b + 1) / 10) = 2 * b + 1 + y ∧
  g + 10 * (c / 10 + 1) = 2 * c + z) ∧
    a = 13 ∧ b = 7 ∧ c = 15 ∧ x = 1 ∧ y = 0 ∧ z = g - 10 :=
  ten_eleven_fourth_ports a b c g x y z hP hg

/-- Complete imported named contract. -/
example
    (a b c rho x y z : Nat)
    (ha : a ≤ 13) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hA : 1 = (a + x) / 10)
    (hB : 0 = (b + y) / 10)
    (hC : rho = (c + z) / 10)
    (hAB : b + 20 = 2 * a + 1 + x)
    (hBC : c = 2 * b + y) :
    TenElevenFifthScalars a b c rho x y z :=
  ten_eleven_fifth_classification a b c rho x y z ha hx hy hz hA hB hC hAB hBC

/-- Complete expanded imported result; no dropped physical port. -/
example
    (a b c rho x y z : Nat)
    (ha : a ≤ 13) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hA : 1 = (a + x) / 10)
    (hB : 0 = (b + y) / 10)
    (hC : rho = (c + z) / 10)
    (hAB : b + 20 = 2 * a + 1 + x)
    (hBC : c = 2 * b + y) :
    (9 ≤ a ∧ a ≤ 13) ∧ b ≤ 8 ∧ c ≤ 17 ∧
    (a + 1) / 10 = 1 ∧ b / 10 = 0 ∧
    (rho = 0 → (a = 9 ∨ a = 10 ∨ a = 11) ∧ c ≤ 9) ∧
    (rho = 1 → (a = 11 ∨ a = 12 ∨ a = 13) ∧
      9 ≤ c ∧ (c + 1) / 10 = 1) :=
  ten_eleven_fifth_classification a b c rho x y z ha hx hy hz hA hB hC hAB hBC

/-- Complete imported named contract. -/
example
    (u : Nat → Nat) (L g3 : Nat)
    (hu : Admissible L u) (hL : 5 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hFourth : FourthNineResult u L g3)
    (hg : g3 = 10 ∨ g3 = 11) (hUpper : u 4 ≤ 13) :
    FourthNineResult u L g3 ∧
    TenElevenFifthResult u L g3
      (nextColumns (nextColumns (nextColumns u L) L) L 4) :=
  physical000_ten_eleven_fifth u L g3 hu hL hcU hcV hcR hFourth hg hUpper

/-- Complete expanded imported result; no dropped physical port. -/
example
    (u : Nat → Nat) (L g3 : Nat)
    (hu : Admissible L u) (hL : 5 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hFourth : FourthNineResult u L g3)
    (hg : g3 = 10 ∨ g3 = 11) (hUpper : u 4 ≤ 13) :
    (  let v := nextColumns u L
  let r := nextColumns v L
  v 2 = 9 ∧ r 2 = 9 ∧
  carry u (L - 3) = 1 ∧ carry v (L - 3) = 0 ∧ carry r (L - 3) = 1 ∧
  carry u 3 = 0 ∧ carry v 3 = 1 ∧ carry r 3 = 0 ∧
  (  (u 3) ≤ 18 ∧ (carry u (L - 4)) ≤ 1 ∧ (carry v (L - 4)) ≤ 1 ∧ (carry r (L - 4)) ≤ 1 ∧
  1 = ((u 3) + (carry u (L - 4))) / 10 ∧
  0 = ((v 3) + (carry v (L - 4))) / 10 ∧
  1 = ((r 3) + (carry r (L - 4))) / 10 ∧
  (v 3) + 10 * ((u 3) / 10 + 1) = 2 * (u 3) + (carry u (L - 4)) ∧
  (r 3) + 10 * (((v 3) + 1) / 10) = 2 * (v 3) + 1 + (carry v (L - 4)) ∧
  g3 + 10 * ((r 3) / 10 + 1) = 2 * (r 3) + (carry r (L - 4))) ∧
  (u 3 = 9 ∨ u 3 = 12 ∨ u 3 = 13 ∨ u 3 = 14) ∧ g3 ≤ 17 ∧
  (u 3 = 9 →
    v 3 = 9 ∧ r 3 = 9 ∧ g3 = 9 ∧
    carry u (L - 4) = 1 ∧ carry v (L - 4) = 0 ∧ carry r (L - 4) = 1)) ∧
    (let g4 := nextColumns (nextColumns (nextColumns u L) L) L 4
  let v := nextColumns u L
  let r := nextColumns v L
  u 3 = 13 ∧ v 3 = 7 ∧ r 3 = 15 ∧
  carry u (L - 4) = 1 ∧ carry v (L - 4) = 0 ∧
  carry r (L - 4) = g3 - 10 ∧
  carry u 4 = 1 ∧ carry v 4 = 0 ∧ carry r 4 = 1 ∧
  carry u 5 = 1 ∧ carry v 5 = 0 ∧
  (9 ≤ u 4 ∧ u 4 ≤ 13) ∧ v 4 ≤ 8 ∧ r 4 ≤ 17 ∧
  1 = (u 4 + carry u (L - 5)) / 10 ∧
  0 = (v 4 + carry v (L - 5)) / 10 ∧
  g3 - 10 = (r 4 + carry r (L - 5)) / 10 ∧
  v 4 + 20 = 2 * u 4 + 1 + carry u (L - 5) ∧
  r 4 = 2 * v 4 + carry v (L - 5) ∧
  g4 + 10 * (carry r 5 + (g3 - 10)) =
    2 * r 4 + 1 + carry r (L - 5) ∧
  (g3 = 10 → (u 4 = 9 ∨ u 4 = 10 ∨ u 4 = 11) ∧ r 4 ≤ 9) ∧
  (g3 = 11 → (u 4 = 11 ∨ u 4 = 12 ∨ u 4 = 13) ∧
    9 ≤ r 4 ∧ carry r 5 = 1)) :=
  physical000_ten_eleven_fifth u L g3 hu hL hcU hcV hcR hFourth hg hUpper

#print axioms P196.Direct196Nongrowth.Earlier000TenElevenFifth.ten_eleven_fourth_ports
#print axioms P196.Direct196Nongrowth.Earlier000TenElevenFifth.ten_eleven_fifth_classification
#print axioms P196.Direct196Nongrowth.Earlier000TenElevenFifth.physical000_ten_eleven_fifth

import P196.Direct196Nongrowth.TerminalTenOneFifthPhysical

open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.TerminalTenOneFifthScalar
open P196.Direct196Nongrowth.TerminalTenBadFifth
open P196.Direct196Nongrowth.Earlier000TenElevenFifth
open P196.Direct196Nongrowth.Earlier000TenFourthOnePhysical
open P196.Direct196Nongrowth.TerminalTenOneFifthPhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 6 ≤ N)
    (hG2 : g 2 = 9) (hG3 : g 3 = 10) (hG4 : g 4 = 1)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD4 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 4 ≤ 9)
    (hD5 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 5 ≤ 9) :
    TenOneTerminalFifth g N := by
  exact physical_ten_one_terminal_fifth g N hg hN hG2 hG3 hG4 hcG hcE hcB hD4 hD5

example
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 6 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hP : TenElevenFifthResult u L 10 1)
    (g5 e5 : Nat)
    (hMap : nextColumns (nextColumns (nextColumns u L) L) L 5 = g5)
    (hTerminal : OneTerminalFifthCases g5 e5) :
    TenOneMatchedFifth u L g5 e5 := by
  exact physical_ten_one_matched_fifth u L hu hL hcU hcV hcR hP g5 e5 hMap hTerminal

example
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 6 ≤ N)
    (hG2 : g 2 = 9) (hG3 : g 3 = 10) (hG4 : g 4 = 1)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD4 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 4 ≤ 9)
    (hD5 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 5 ≤ 9) :
    ((fun (g : Nat → Nat) (N : Nat) =>
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  let d := nextColumns b (N + 1)
  ((fun (g : Nat → Nat) (N : Nat) =>
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  carry g 4 = 1 ∧ carry g (N - 3) = 1 ∧
  e 3 = carry g 3 ∧ carry e 4 = 0 ∧ carry b 4 = 0) g N) ∧
  carry g (N - 4) = 0 ∧ e 4 = 2 ∧ b 4 = 4 ∧
  carry e ((N + 1) - 5) = 0 ∧
  carry g 5 = 0 ∧ carry e 5 = 0 ∧ carry b 5 = 0 ∧
  d 4 = 8 + carry b ((N + 1) - 5) ∧
  carry g (N - 5) = (g 5 + carry g (N - 6)) / 10 ∧
  e 5 = g 5 % 10 + 1 + (g 5 + carry g (N - 6)) / 10 ∧
  0 = (e 5 + carry e ((N + 1) - 6)) / 10 ∧
  b 5 = e 5 % 10 + (e 5 + carry e ((N + 1) - 6)) % 10 ∧
  d 5 = b 5 % 10 + (b 5 + carry b ((N + 1) - 6)) % 10 ∧
  ((fun (g e : Nat) =>
  (g = 0 ∧ e = 1) ∨ (g = 1 ∧ e = 2) ∨
  (g = 3 ∧ e = 4) ∨ (g = 4 ∧ e = 5) ∨
  (g = 5 ∧ e = 6) ∨ (g = 6 ∧ e = 7) ∨
  (g = 10 ∧ e = 2) ∨ (g = 12 ∧ e = 4) ∨
  (g = 13 ∧ e = 5) ∨ (g = 14 ∧ e = 6) ∨
  (g = 15 ∧ e = 7)) (g 5) (e 5))) g N) := by
  exact physical_ten_one_terminal_fifth g N hg hN hG2 hG3 hG4 hcG hcE hcB hD4 hD5

example
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 6 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hP : ((fun (u : Nat → Nat) (L g3 g4 : Nat) =>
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
    9 ≤ r 4 ∧ carry r 5 = 1)) u L 10 1))
    (g5 e5 : Nat)
    (hMap : nextColumns (nextColumns (nextColumns u L) L) L 5 = g5)
    (hTerminal : ((fun (g e : Nat) =>
  (g = 0 ∧ e = 1) ∨ (g = 1 ∧ e = 2) ∨
  (g = 3 ∧ e = 4) ∨ (g = 4 ∧ e = 5) ∨
  (g = 5 ∧ e = 6) ∨ (g = 6 ∧ e = 7) ∨
  (g = 10 ∧ e = 2) ∨ (g = 12 ∧ e = 4) ∨
  (g = 13 ∧ e = 5) ∨ (g = 14 ∧ e = 6) ∨
  (g = 15 ∧ e = 7)) g5 e5)) :
    ((fun (u : Nat → Nat) (L g5 e5 : Nat) =>
  (
    let v := nextColumns u L
    let r := nextColumns v L
    let g := nextColumns r L
    ((fun (u : Nat → Nat) (L g3 g4 : Nat) =>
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
    9 ≤ r 4 ∧ carry r 5 = 1)) u L 10 1) ∧
    (u 5 = 9 ∨ u 5 = 10 ∨ u 5 = 11) ∧
    v 5 ≤ 4 ∧ r 5 ≤ 9 ∧
    (u 5 + 1) / 10 = 1 ∧ v 5 / 10 = 0 ∧ r 5 / 10 = 0 ∧
    v 5 + 20 = 2 * u 5 + 1 + carry u (L - 6) ∧
    r 5 = 2 * v 5 + carry v (L - 6) ∧
    g 5 = 2 * r 5 + carry r (L - 6) ∧
    g 5 + 76 = 8 * u 5 + 4 * carry u (L - 6) +
      2 * carry v (L - 6) + carry r (L - 6) ∧ g 5 ≤ 18) ∧
  ((fun (g e : Nat) =>
  (g = 0 ∧ e = 1) ∨ (g = 1 ∧ e = 2) ∨
  (g = 3 ∧ e = 4) ∨ (g = 4 ∧ e = 5) ∨
  (g = 5 ∧ e = 6) ∨ (g = 6 ∧ e = 7) ∨
  (g = 10 ∧ e = 2) ∨ (g = 12 ∧ e = 4) ∨
  (g = 13 ∧ e = 5) ∨ (g = 14 ∧ e = 6) ∨
  (g = 15 ∧ e = 7)) g5 e5) ∧
  ((fun (u v r g x y z : Nat) =>
  (u = 9 ∧ v = 0 ∧ r = 0 ∧ g = 0 ∧ x = 1 ∧ y = 0 ∧ z = 0) ∨
  (u = 9 ∧ v = 0 ∧ r = 0 ∧ g = 1 ∧ x = 1 ∧ y = 0 ∧ z = 1) ∨
  (u = 9 ∧ v = 0 ∧ r = 1 ∧ g = 3 ∧ x = 1 ∧ y = 1 ∧ z = 1) ∨
  (u = 10 ∧ v = 1 ∧ r = 2 ∧ g = 4 ∧ x = 0 ∧ y = 0 ∧ z = 0) ∨
  (u = 10 ∧ v = 1 ∧ r = 2 ∧ g = 5 ∧ x = 0 ∧ y = 0 ∧ z = 1) ∨
  (u = 10 ∧ v = 1 ∧ r = 3 ∧ g = 6 ∧ x = 0 ∧ y = 1 ∧ z = 0) ∨
  (u = 10 ∧ v = 2 ∧ r = 5 ∧ g = 10 ∧ x = 1 ∧ y = 1 ∧ z = 0) ∨
  (u = 11 ∧ v = 3 ∧ r = 6 ∧ g = 12 ∧ x = 0 ∧ y = 0 ∧ z = 0) ∨
  (u = 11 ∧ v = 3 ∧ r = 6 ∧ g = 13 ∧ x = 0 ∧ y = 0 ∧ z = 1) ∨
  (u = 11 ∧ v = 3 ∧ r = 7 ∧ g = 14 ∧ x = 0 ∧ y = 1 ∧ z = 0) ∨
  (u = 11 ∧ v = 3 ∧ r = 7 ∧ g = 15 ∧ x = 0 ∧ y = 1 ∧ z = 1)) (u 5) (nextColumns u L 5) (nextColumns (nextColumns u L) L 5) g5 (carry u (L - 6)) (carry (nextColumns u L) (L - 6)) (carry (nextColumns (nextColumns u L) L) (L - 6)))) u L g5 e5) := by
  exact physical_ten_one_matched_fifth u L hu hL hcU hcV hcR hP g5 e5 hMap hTerminal

#print axioms P196.Direct196Nongrowth.TerminalTenOneFifthPhysical.physical_ten_one_terminal_fifth

#print axioms P196.Direct196Nongrowth.TerminalTenOneFifthPhysical.physical_ten_one_matched_fifth

import P196.Direct196Nongrowth.Earlier000TenEightEightPhysical

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000TenElevenFifth
open P196.Direct196Nongrowth.Earlier000TenFourthEightProfiles
open P196.Direct196Nongrowth.TerminalTenEightSixthProfiles
open P196.Direct196Nongrowth.TerminalTenBadFifth
open P196.Direct196Nongrowth.TerminalTwoFlatReverseOneLow
open P196.Direct196Nongrowth.Earlier000TenEightEightPhysical

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 7 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hEight : TenEightUpstream u L)
    (hG5 : nextColumns (nextColumns (nextColumns u L) L) L 5 = 8) :
    TenEightEightUpstream u L := by
  exact physical_ten_eight_eight_upstream u L hu hL hcU hcV hcR hEight hG5

example
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 7 ≤ N)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hResult : TenEightTerminalResult g N)
    (hG5 : g 5 = 8)
    (hD6 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 6 ≤ 9) :
    TenEightTerminalResult g N ∧ g 6 ≠ 9 := by
  exact physical_ten_eight_eight_not_nine g N hg hN hcG hcE hcB hResult hG5 hD6

example
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 7 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hEight : (fun (u : Nat → Nat) (L : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  (fun (u : Nat → Nat) (L g3 g4 : Nat) =>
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
    9 ≤ r 4 ∧ carry r 5 = 1)) u L 10 8 ∧
  u 4 = 10 ∧ v 4 = 1 ∧ r 4 = 3 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 5 = 1 ∧ carry v 5 = 0 ∧ carry r 5 = 0) u L)
    (hG5 : nextColumns (nextColumns (nextColumns u L) L) L 5 = 8) :
    (fun (u : Nat → Nat) (L : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  (fun (u : Nat → Nat) (L : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  (fun (u : Nat → Nat) (L g3 g4 : Nat) =>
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
    9 ≤ r 4 ∧ carry r 5 = 1)) u L 10 8 ∧
  u 4 = 10 ∧ v 4 = 1 ∧ r 4 = 3 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 5 = 1 ∧ carry v 5 = 0 ∧ carry r 5 = 0) u L ∧
  u 5 = 8 ∧ v 5 = 17 ∧ r 5 = 14 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 0 ∧ carry r (L - 6) = 0 ∧
  carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  (2 ≤ u 6 → nextColumns r L 6 = 9)) u L := by
  exact physical_ten_eight_eight_upstream u L hu hL hcU hcV hcR hEight hG5

example
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 7 ≤ N)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hResult : (fun (g : Nat → Nat) (N : Nat) =>
let e := nextColumns g N
  let b := nextColumns e (N + 1)
  let d := nextColumns b (N + 1)
  (fun (g : Nat → Nat) (N : Nat) =>
let e := nextColumns g N
  let b := nextColumns e (N + 1)
  let d := nextColumns b (N + 1)
  (fun (g : Nat → Nat) (N : Nat) =>
let e := nextColumns g N
  let b := nextColumns e (N + 1)
  carry g 4 = 1 ∧ carry g (N - 3) = 1 ∧
  e 3 = carry g 3 ∧ carry e 4 = 0 ∧ carry b 4 = 0) g N ∧
  e 4 = 9 ∧ b 4 = 9 ∧ d 4 = 9 ∧
  carry g (N - 4) = 0 ∧
  carry g 5 = 0 ∧ carry e 5 = 0 ∧ carry b 5 = 0 ∧
  carry e ((N + 1) - 5) = 1 ∧ carry b ((N + 1) - 5) = 1) g N ∧
  g 5 ≤ 15 ∧
  carry g (N - 5) = (g 5 + carry g (N - 6)) / 10 ∧
  e 5 = g 5 % 10 + 8 + carry g (N - 5) ∧
  (fun (e b d x y : Nat) =>
(e = 9 ∧ b = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1) ∨
  (e = 14 ∧ b = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1) ∨
  (e = 15 ∧ b = 10 + x ∧ d = 2 * x + y) ∨
  (e = 16 ∧ b = 12 + x ∧ d = 4 + 2 * x + y) ∨
  (e = 17 ∧ b = 14 ∧ d = 8 + y ∧ x = 0)) (e 5) (b 5) (d 5)
    (carry e ((N + 1) - 6)) (carry b ((N + 1) - 6)) ∧
  (fun (g e b d a t x y : Nat) =>
(g = 1 ∧ a = 0 ∧ e = 9 ∧ b = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1) ∨
  (g = 6 ∧ a = 0 ∧ e = 14 ∧ b = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1) ∨
  (g = 7 ∧ a = 0 ∧ e = 15 ∧ b = 10 + x ∧ d = 2 * x + y) ∨
  (g = 8 ∧ a = 0 ∧ e = 16 ∧ b = 12 + x ∧ d = 4 + 2 * x + y) ∨
  (g = 9 ∧ a = 0 ∧ t = 0 ∧ e = 17 ∧ b = 14 ∧ d = 8 + y ∧ x = 0) ∨
  (g = 10 ∧ a = 1 ∧ e = 9 ∧ b = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1) ∨
  (g = 15 ∧ a = 1 ∧ e = 14 ∧ b = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1)) (g 5) (e 5) (b 5) (d 5)
    (carry g (N - 5)) (carry g (N - 6))
    (carry e ((N + 1) - 6)) (carry b ((N + 1) - 6))) g N)
    (hG5 : g 5 = 8)
    (hD6 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 6 ≤ 9) :
    (fun (g : Nat → Nat) (N : Nat) =>
let e := nextColumns g N
  let b := nextColumns e (N + 1)
  let d := nextColumns b (N + 1)
  (fun (g : Nat → Nat) (N : Nat) =>
let e := nextColumns g N
  let b := nextColumns e (N + 1)
  let d := nextColumns b (N + 1)
  (fun (g : Nat → Nat) (N : Nat) =>
let e := nextColumns g N
  let b := nextColumns e (N + 1)
  carry g 4 = 1 ∧ carry g (N - 3) = 1 ∧
  e 3 = carry g 3 ∧ carry e 4 = 0 ∧ carry b 4 = 0) g N ∧
  e 4 = 9 ∧ b 4 = 9 ∧ d 4 = 9 ∧
  carry g (N - 4) = 0 ∧
  carry g 5 = 0 ∧ carry e 5 = 0 ∧ carry b 5 = 0 ∧
  carry e ((N + 1) - 5) = 1 ∧ carry b ((N + 1) - 5) = 1) g N ∧
  g 5 ≤ 15 ∧
  carry g (N - 5) = (g 5 + carry g (N - 6)) / 10 ∧
  e 5 = g 5 % 10 + 8 + carry g (N - 5) ∧
  (fun (e b d x y : Nat) =>
(e = 9 ∧ b = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1) ∨
  (e = 14 ∧ b = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1) ∨
  (e = 15 ∧ b = 10 + x ∧ d = 2 * x + y) ∨
  (e = 16 ∧ b = 12 + x ∧ d = 4 + 2 * x + y) ∨
  (e = 17 ∧ b = 14 ∧ d = 8 + y ∧ x = 0)) (e 5) (b 5) (d 5)
    (carry e ((N + 1) - 6)) (carry b ((N + 1) - 6)) ∧
  (fun (g e b d a t x y : Nat) =>
(g = 1 ∧ a = 0 ∧ e = 9 ∧ b = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1) ∨
  (g = 6 ∧ a = 0 ∧ e = 14 ∧ b = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1) ∨
  (g = 7 ∧ a = 0 ∧ e = 15 ∧ b = 10 + x ∧ d = 2 * x + y) ∨
  (g = 8 ∧ a = 0 ∧ e = 16 ∧ b = 12 + x ∧ d = 4 + 2 * x + y) ∨
  (g = 9 ∧ a = 0 ∧ t = 0 ∧ e = 17 ∧ b = 14 ∧ d = 8 + y ∧ x = 0) ∨
  (g = 10 ∧ a = 1 ∧ e = 9 ∧ b = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1) ∨
  (g = 15 ∧ a = 1 ∧ e = 14 ∧ b = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1)) (g 5) (e 5) (b 5) (d 5)
    (carry g (N - 5)) (carry g (N - 6))
    (carry e ((N + 1) - 6)) (carry b ((N + 1) - 6))) g N ∧ g 6 ≠ 9 := by
  exact physical_ten_eight_eight_not_nine g N hg hN hcG hcE hcB hResult hG5 hD6

#print axioms P196.Direct196Nongrowth.Earlier000TenEightEightPhysical.physical_ten_eight_eight_upstream
#print axioms P196.Direct196Nongrowth.Earlier000TenEightEightPhysical.physical_ten_eight_eight_not_nine

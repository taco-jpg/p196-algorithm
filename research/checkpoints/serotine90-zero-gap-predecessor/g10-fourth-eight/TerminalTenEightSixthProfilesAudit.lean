import P196.Direct196Nongrowth.TerminalTenEightSixthProfiles

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.TerminalTenBadFifth
open P196.Direct196Nongrowth.TerminalTwoFlatReverseOneLow
open P196.Direct196Nongrowth.TerminalTenEightSixthProfiles
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (b d x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (hB : b = 9 + (9 + x) % 10)
    (hD : d = b % 10 + (b + y) % 10)
    (hLow : d ≤ 9) :
    b = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1 := by
  exact nine_low_seed b d x y hx hy hB hD hLow

example
    (g e b d a t x y : Nat) (hg : g ≤ 15) (ht : t ≤ 1)
    (ha : a = (g + t) / 10)
    (he : e = g % 10 + 8 + a)
    (hCases : TwoFlatReverseOneLowCases e b d x y) :
    TenEightSixthCases g e b d a t x y := by
  exact ten_eight_sixth_cases g e b d a t x y hg ht ha he hCases

example
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 6 ≤ N)
    (hG2 : g 2 = 9) (hG3 : g 3 = 10) (hG4 : g 4 = 8)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD4 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 4 ≤ 9) :
    TenEightTerminalSeed g N := by
  exact physical_ten_eight_terminal_seed g N hg hN hG2 hG3 hG4 hcG hcE hcB hD4

example
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 6 ≤ N)
    (hG2 : g 2 = 9) (hG3 : g 3 = 10) (hG4 : g 4 = 8)
    (hG5 : g 5 ≤ 15)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD4 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 4 ≤ 9)
    (hD5 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 5 ≤ 9) :
    TenEightTerminalResult g N := by
  exact physical_ten_eight_terminal_sixth g N hg hN hG2 hG3 hG4 hG5 hcG hcE hcB hD4 hD5

example
    (g e b d a t x y : Nat) (hg : g ≤ 15) (ht : t ≤ 1)
    (ha : a = (g + t) / 10)
    (he : e = g % 10 + 8 + a)
    (hCases : (fun (e b d x y : Nat) =>
(e = 9 ∧ b = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1) ∨
  (e = 14 ∧ b = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1) ∨
  (e = 15 ∧ b = 10 + x ∧ d = 2 * x + y) ∨
  (e = 16 ∧ b = 12 + x ∧ d = 4 + 2 * x + y) ∨
  (e = 17 ∧ b = 14 ∧ d = 8 + y ∧ x = 0)) e b d x y) :
    (fun (g e b d a t x y : Nat) =>
(g = 1 ∧ a = 0 ∧ e = 9 ∧ b = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1) ∨
  (g = 6 ∧ a = 0 ∧ e = 14 ∧ b = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1) ∨
  (g = 7 ∧ a = 0 ∧ e = 15 ∧ b = 10 + x ∧ d = 2 * x + y) ∨
  (g = 8 ∧ a = 0 ∧ e = 16 ∧ b = 12 + x ∧ d = 4 + 2 * x + y) ∨
  (g = 9 ∧ a = 0 ∧ t = 0 ∧ e = 17 ∧ b = 14 ∧ d = 8 + y ∧ x = 0) ∨
  (g = 10 ∧ a = 1 ∧ e = 9 ∧ b = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1) ∨
  (g = 15 ∧ a = 1 ∧ e = 14 ∧ b = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1)) g e b d a t x y := by
  exact ten_eight_sixth_cases g e b d a t x y hg ht ha he hCases

example
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 6 ≤ N)
    (hG2 : g 2 = 9) (hG3 : g 3 = 10) (hG4 : g 4 = 8)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD4 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 4 ≤ 9) :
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
  carry e ((N + 1) - 5) = 1 ∧ carry b ((N + 1) - 5) = 1) g N := by
  exact physical_ten_eight_terminal_seed g N hg hN hG2 hG3 hG4 hcG hcE hcB hD4

example
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 6 ≤ N)
    (hG2 : g 2 = 9) (hG3 : g 3 = 10) (hG4 : g 4 = 8)
    (hG5 : g 5 ≤ 15)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD4 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 4 ≤ 9)
    (hD5 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 5 ≤ 9) :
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
    (carry e ((N + 1) - 6)) (carry b ((N + 1) - 6))) g N := by
  exact physical_ten_eight_terminal_sixth g N hg hN hG2 hG3 hG4 hG5 hcG hcE hcB hD4 hD5

#print axioms nine_low_seed
#print axioms ten_eight_sixth_cases
#print axioms physical_ten_eight_terminal_seed
#print axioms physical_ten_eight_terminal_sixth

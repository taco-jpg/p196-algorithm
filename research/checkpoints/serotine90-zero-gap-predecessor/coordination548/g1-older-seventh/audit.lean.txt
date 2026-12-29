import P196.Direct196Nongrowth.Earlier000TenOneNineOlderSeventh

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000TenElevenGrowingAncestorFifth
open P196.Direct196Nongrowth.Earlier000TenOneNineOlderSeventh

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

/-- Complete named full13 imported contract. -/
example
    (b s : Nat → Nat) (H J : Nat)
    (hb : Admissible H b) (hH : 8 ≤ H) (hJH : J = H + 1)
    (hGrow : carry b H = 1)
    (hMap : ∀ i, i < J → nextColumns b H i = s i)
    (hPorts : TenElevenGrowingPorts b H)
    (hS4 : s 4 = 12) (hS5 : s 5 = 11) (hS6 : s 6 = 9) :
    TenElevenGrowingPorts b H ∧ TwelveElevenNineOlderPorts b s H := by
  exact growing_twelve_eleven_nine_seventh_upper b s H J hb hH hJH hGrow hMap hPorts hS4 hS5 hS6

/-- Complete expanded full13 contract, including all retained growing ports. -/
example
    (b s : Nat → Nat) (H J : Nat)
    (hb : Admissible H b) (hH : 8 ≤ H) (hJH : J = H + 1)
    (hGrow : carry b H = 1)
    (hMap : ∀ i, i < J → nextColumns b H i = s i)
    (hPorts : (nextColumns b H 3 = 11 ∧
  (12 ≤ nextColumns b H 4 ∧ nextColumns b H 4 ≤ 18) ∧
  b 3 = 9 + 9 * carry b (H - 3) ∧
  carry b 4 = carry b (H - 3) ∧
  carry b 3 ≤ carry b (H - 3) ∧
  (carry b (H - 3) = 0 → carry b (H - 4) = 0) ∧
  b 4 = (nextColumns b H 4 - 9) + 9 * carry b (H - 4) ∧
  carry b 5 = carry b (H - 4) ∧
  carry b (H - 3) = (b 3 + carry b (H - 4)) / 10 ∧
  carry b (H - 4) = (b 4 + carry b (H - 5)) / 10 ∧
  (nextColumns b H 4 = 18 →
    ((fun (a p x y : Nat) =>
      (p = 0 ∧ x = 0 ∧ a = 9 ∧ y = 0) ∨
  (p = 1 ∧ x = 1 ∧ a = 18)) (b 4) (carry b (H - 3))
      (carry b (H - 4)) (carry b (H - 5)))) ∧
  nextColumns b H 4 ≤ nextColumns b H 5 + 10 ∧
  nextColumns b H 5 ≤ nextColumns b H 4 + 1))
    (hS4 : s 4 = 12) (hS5 : s 5 = 11) (hS6 : s 6 = 9) :
    (nextColumns b H 3 = 11 ∧
  (12 ≤ nextColumns b H 4 ∧ nextColumns b H 4 ≤ 18) ∧
  b 3 = 9 + 9 * carry b (H - 3) ∧
  carry b 4 = carry b (H - 3) ∧
  carry b 3 ≤ carry b (H - 3) ∧
  (carry b (H - 3) = 0 → carry b (H - 4) = 0) ∧
  b 4 = (nextColumns b H 4 - 9) + 9 * carry b (H - 4) ∧
  carry b 5 = carry b (H - 4) ∧
  carry b (H - 3) = (b 3 + carry b (H - 4)) / 10 ∧
  carry b (H - 4) = (b 4 + carry b (H - 5)) / 10 ∧
  (nextColumns b H 4 = 18 →
    ((fun (a p x y : Nat) =>
      (p = 0 ∧ x = 0 ∧ a = 9 ∧ y = 0) ∨
  (p = 1 ∧ x = 1 ∧ a = 18)) (b 4) (carry b (H - 3))
      (carry b (H - 4)) (carry b (H - 5)))) ∧
  nextColumns b H 4 ≤ nextColumns b H 5 + 10 ∧
  nextColumns b H 5 ≤ nextColumns b H 4 + 1) ∧
    (b 5 = 8 + 9 * carry b (H - 5) ∧
  carry b 6 = carry b (H - 5) ∧
  b 6 = 1 + 9 * carry b (H - 6) ∧
  carry b 7 = carry b (H - 6) ∧
  s 7 ≤ 11) := by
  exact growing_twelve_eleven_nine_seventh_upper b s H J hb hH hJH hGrow hMap hPorts hS4 hS5 hS6

#print axioms growing_twelve_eleven_nine_seventh_upper

import P196.Direct196Nongrowth.Earlier000TenElevenGrowingAncestorFifth

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth
open P196.Direct196Nongrowth.Earlier000TenElevenGrowingAncestorFifth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000

/-- Complete named full7 imported physical contract. -/
example
    (b : Nat → Nat) (H : Nat) (hb : Admissible H b) (hH : 6 ≤ H)
    (hPrior : FiveSevenFourGrowingIncoming b H)
    (hS3 : nextColumns b H 3 = 11)
    (hS4 : 12 ≤ nextColumns b H 4 ∧ nextColumns b H 4 ≤ 18) :
    FiveSevenFourGrowingIncoming b H ∧ TenElevenGrowingPorts b H :=
  growing_ten_eleven_ancestor_fifth b H hb hH hPrior hS3 hS4

/-- Complete expanded full7 imported physical contract and all carry ports. -/
example
    (b : Nat → Nat) (H : Nat) (hb : Admissible H b) (hH : 6 ≤ H)
    (hPrior : (let q := b
     let L := H
    carry q L = 1 ∧ nextWidth q L = L + 1 ∧
      q 0 = 14 ∧ carry q 1 = 1 ∧
      ((q 1 = 2 ∧ carry q 2 = 0 ∧ carry q (L - 1) = 0) ∨
       (q 1 = 11 ∧ carry q 2 = 1 ∧ carry q (L - 1) = 1)) ∧
      ((q 2 = 2 ∧ carry q 3 = 0 ∧ carry q (L - 2) = 0) ∨
       (q 2 = 11 ∧ carry q 3 = 1 ∧ carry q (L - 2) = 1)) ∧
      carry q (L - 3) ≤ 1))
    (hS3 : nextColumns b H 3 = 11)
    (hS4 : 12 ≤ nextColumns b H 4 ∧ nextColumns b H 4 ≤ 18) :
    (let q := b
     let L := H
    carry q L = 1 ∧ nextWidth q L = L + 1 ∧
      q 0 = 14 ∧ carry q 1 = 1 ∧
      ((q 1 = 2 ∧ carry q 2 = 0 ∧ carry q (L - 1) = 0) ∨
       (q 1 = 11 ∧ carry q 2 = 1 ∧ carry q (L - 1) = 1)) ∧
      ((q 2 = 2 ∧ carry q 3 = 0 ∧ carry q (L - 2) = 0) ∨
       (q 2 = 11 ∧ carry q 3 = 1 ∧ carry q (L - 2) = 1)) ∧
      carry q (L - 3) ≤ 1) ∧
    (  nextColumns b H 3 = 11 ∧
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
  nextColumns b H 5 ≤ nextColumns b H 4 + 1) :=
  growing_ten_eleven_ancestor_fifth b H hb hH hPrior hS3 hS4

#print axioms P196.Direct196Nongrowth.Earlier000TenElevenGrowingAncestorFifth.growing_ten_eleven_ancestor_fifth

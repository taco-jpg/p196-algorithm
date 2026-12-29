import P196.Direct196Nongrowth.Earlier000NineThirteenGrowingAncestor

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth
open P196.Direct196Nongrowth.Earlier000TenElevenGrowingAncestorFifth
open P196.Direct196Nongrowth.Earlier000NineThirteenGrowingAncestor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

/-- Complete full7 named contract. -/
example
    (b : Nat → Nat) (H : Nat) (hb : Admissible H b) (hH : 6 ≤ H)
    (hPrior : FiveSevenFourGrowingIncoming b H)
    (hS3 : nextColumns b H 3 = 11)
    (hS4 : nextColumns b H 4 = 11) :
    FiveSevenFourGrowingIncoming b H ∧ ElevenElevenGrowingPorts b H := by
  exact growing_eleven_eleven_fourth b H hb hH hPrior hS3 hS4

/-- Complete full7 expanded contract, including all conditional supplier results. -/
example
    (b : Nat → Nat) (H : Nat) (hb : Admissible H b) (hH : 6 ≤ H)
    (hPrior : (carry (b) (H) = 1 ∧ nextWidth (b) (H) = (H) + 1 ∧
      (b) 0 = 14 ∧ carry (b) 1 = 1 ∧
      (((b) 1 = 2 ∧ carry (b) 2 = 0 ∧ carry (b) ((H) - 1) = 0) ∨
       ((b) 1 = 11 ∧ carry (b) 2 = 1 ∧ carry (b) ((H) - 1) = 1)) ∧
      (((b) 2 = 2 ∧ carry (b) 3 = 0 ∧ carry (b) ((H) - 2) = 0) ∨
       ((b) 2 = 11 ∧ carry (b) 3 = 1 ∧ carry (b) ((H) - 2) = 1)) ∧
      carry (b) ((H) - 3) ≤ 1))
    (hS3 : nextColumns b H 3 = 11)
    (hS4 : nextColumns b H 4 = 11) :
    (carry (b) (H) = 1 ∧ nextWidth (b) (H) = (H) + 1 ∧
      (b) 0 = 14 ∧ carry (b) 1 = 1 ∧
      (((b) 1 = 2 ∧ carry (b) 2 = 0 ∧ carry (b) ((H) - 1) = 0) ∨
       ((b) 1 = 11 ∧ carry (b) 2 = 1 ∧ carry (b) ((H) - 1) = 1)) ∧
      (((b) 2 = 2 ∧ carry (b) 3 = 0 ∧ carry (b) ((H) - 2) = 0) ∨
       ((b) 2 = 11 ∧ carry (b) 3 = 1 ∧ carry (b) ((H) - 2) = 1)) ∧
      carry (b) ((H) - 3) ≤ 1) ∧ (nextColumns (b) (H) 3 = 11 ∧ nextColumns (b) (H) 4 = 11 ∧
  (b) 3 = 9 + 9 * carry (b) ((H) - 3) ∧
  carry (b) 4 = carry (b) ((H) - 3) ∧
  carry (b) 3 ≤ carry (b) ((H) - 3) ∧
  (carry (b) ((H) - 3) = 0 → carry (b) ((H) - 4) = 0) ∧
  (b) 4 = 2 + 9 * carry (b) ((H) - 4) ∧
  carry (b) 5 = carry (b) ((H) - 4) ∧
  carry (b) ((H) - 3) = ((b) 3 + carry (b) ((H) - 4)) / 10 ∧
  carry (b) ((H) - 4) = ((b) 4 + carry (b) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (b) (H) 5 ∧ nextColumns (b) (H) 5 ≤ 12) := by
  exact growing_eleven_eleven_fourth b H hb hH hPrior hS3 hS4

/-- Complete full7 named contract. -/
example
    (b : Nat → Nat) (H : Nat) (hb : Admissible H b) (hH : 6 ≤ H)
    (hPrior : FiveSevenFourGrowingIncoming b H)
    (hS3 : nextColumns b H 3 = 11)
    (hS4 : nextColumns b H 4 = 11 ∨
      nextColumns b H 4 = 12 ∨ nextColumns b H 4 = 16) :
    FiveSevenFourGrowingIncoming b H ∧ NineThirteenGrowingPorts b H := by
  exact growing_nine_thirteen_ancestor_fifth b H hb hH hPrior hS3 hS4

/-- Complete full7 expanded contract, including all conditional supplier results. -/
example
    (b : Nat → Nat) (H : Nat) (hb : Admissible H b) (hH : 6 ≤ H)
    (hPrior : (carry (b) (H) = 1 ∧ nextWidth (b) (H) = (H) + 1 ∧
      (b) 0 = 14 ∧ carry (b) 1 = 1 ∧
      (((b) 1 = 2 ∧ carry (b) 2 = 0 ∧ carry (b) ((H) - 1) = 0) ∨
       ((b) 1 = 11 ∧ carry (b) 2 = 1 ∧ carry (b) ((H) - 1) = 1)) ∧
      (((b) 2 = 2 ∧ carry (b) 3 = 0 ∧ carry (b) ((H) - 2) = 0) ∨
       ((b) 2 = 11 ∧ carry (b) 3 = 1 ∧ carry (b) ((H) - 2) = 1)) ∧
      carry (b) ((H) - 3) ≤ 1))
    (hS3 : nextColumns b H 3 = 11)
    (hS4 : nextColumns b H 4 = 11 ∨
      nextColumns b H 4 = 12 ∨ nextColumns b H 4 = 16) :
    (carry (b) (H) = 1 ∧ nextWidth (b) (H) = (H) + 1 ∧
      (b) 0 = 14 ∧ carry (b) 1 = 1 ∧
      (((b) 1 = 2 ∧ carry (b) 2 = 0 ∧ carry (b) ((H) - 1) = 0) ∨
       ((b) 1 = 11 ∧ carry (b) 2 = 1 ∧ carry (b) ((H) - 1) = 1)) ∧
      (((b) 2 = 2 ∧ carry (b) 3 = 0 ∧ carry (b) ((H) - 2) = 0) ∨
       ((b) 2 = 11 ∧ carry (b) 3 = 1 ∧ carry (b) ((H) - 2) = 1)) ∧
      carry (b) ((H) - 3) ≤ 1) ∧ (nextColumns (b) (H) 3 = 11 ∧
  (nextColumns (b) (H) 4 = 11 ∨ nextColumns (b) (H) 4 = 12 ∨ nextColumns (b) (H) 4 = 16) ∧
  (b) 3 = 9 + 9 * carry (b) ((H) - 3) ∧
  carry (b) 4 = carry (b) ((H) - 3) ∧
  carry (b) 3 ≤ carry (b) ((H) - 3) ∧
  (carry (b) ((H) - 3) = 0 → carry (b) ((H) - 4) = 0) ∧
  (b) 4 = (nextColumns (b) (H) 4 - 9) + 9 * carry (b) ((H) - 4) ∧
  carry (b) 5 = carry (b) ((H) - 4) ∧
  carry (b) ((H) - 3) = ((b) 3 + carry (b) ((H) - 4)) / 10 ∧
  carry (b) ((H) - 4) = ((b) 4 + carry (b) ((H) - 5)) / 10 ∧
  nextColumns (b) (H) 4 ≤ nextColumns (b) (H) 5 + 10 ∧
  nextColumns (b) (H) 5 ≤ nextColumns (b) (H) 4 + 1 ∧
  (nextColumns (b) (H) 4 = 11 → (nextColumns (b) (H) 3 = 11 ∧ nextColumns (b) (H) 4 = 11 ∧
  (b) 3 = 9 + 9 * carry (b) ((H) - 3) ∧
  carry (b) 4 = carry (b) ((H) - 3) ∧
  carry (b) 3 ≤ carry (b) ((H) - 3) ∧
  (carry (b) ((H) - 3) = 0 → carry (b) ((H) - 4) = 0) ∧
  (b) 4 = 2 + 9 * carry (b) ((H) - 4) ∧
  carry (b) 5 = carry (b) ((H) - 4) ∧
  carry (b) ((H) - 3) = ((b) 3 + carry (b) ((H) - 4)) / 10 ∧
  carry (b) ((H) - 4) = ((b) 4 + carry (b) ((H) - 5)) / 10 ∧
  1 ≤ nextColumns (b) (H) 5 ∧ nextColumns (b) (H) 5 ≤ 12)) ∧
  (12 ≤ nextColumns (b) (H) 4 → (nextColumns (b) (H) 3 = 11 ∧
  (12 ≤ nextColumns (b) (H) 4 ∧ nextColumns (b) (H) 4 ≤ 18) ∧
  (b) 3 = 9 + 9 * carry (b) ((H) - 3) ∧
  carry (b) 4 = carry (b) ((H) - 3) ∧
  carry (b) 3 ≤ carry (b) ((H) - 3) ∧
  (carry (b) ((H) - 3) = 0 → carry (b) ((H) - 4) = 0) ∧
  (b) 4 = (nextColumns (b) (H) 4 - 9) + 9 * carry (b) ((H) - 4) ∧
  carry (b) 5 = carry (b) ((H) - 4) ∧
  carry (b) ((H) - 3) = ((b) 3 + carry (b) ((H) - 4)) / 10 ∧
  carry (b) ((H) - 4) = ((b) 4 + carry (b) ((H) - 5)) / 10 ∧
  (nextColumns (b) (H) 4 = 18 →
    (((carry (b) ((H) - 3)) = 0 ∧ (carry (b) ((H) - 4)) = 0 ∧ ((b) 4) = 9 ∧ (carry (b) ((H) - 5)) = 0) ∨
  ((carry (b) ((H) - 3)) = 1 ∧ (carry (b) ((H) - 4)) = 1 ∧ ((b) 4) = 18))) ∧
  nextColumns (b) (H) 4 ≤ nextColumns (b) (H) 5 + 10 ∧
  nextColumns (b) (H) 5 ≤ nextColumns (b) (H) 4 + 1))) := by
  exact growing_nine_thirteen_ancestor_fifth b H hb hH hPrior hS3 hS4

#print axioms P196.Direct196Nongrowth.Earlier000NineThirteenGrowingAncestor.growing_eleven_eleven_fourth

#print axioms P196.Direct196Nongrowth.Earlier000NineThirteenGrowingAncestor.growing_nine_thirteen_ancestor_fifth

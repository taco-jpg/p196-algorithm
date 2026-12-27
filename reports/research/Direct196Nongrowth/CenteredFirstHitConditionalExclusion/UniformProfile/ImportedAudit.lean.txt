import P196.Direct196Nongrowth.GroupThreeCenteredFutureProfile

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Direct196Nongrowth.GroupThreeCenteredFutureProfile

example : ∀ (f : Nat → Nat) (cut : Nat)
    (hf : Admissible (2 * cut + 1) f) (hCut : 13 ≤ cut)
    (h0 : f 0 = 18) (h1 : f 1 = 16) (h2 : f 2 = 13)
    (h3 : f 3 = 5) (h4 : f 4 = 8 ∨ f 4 = 17)
    (h5 : f 5 = 6 ∨ f 5 = 15)
    (hNine : ∀ i, 6 ≤ i → i < cut → f i = 9)
    (hCenter : f cut = 16),
    [(iterPairs f (2 * cut + 1) 0).1,
      (iterPairs f (2 * cut + 1) 1).1,
      (iterPairs f (2 * cut + 1) 2).1,
      (iterPairs f (2 * cut + 1) 3).1,
      (iterPairs f (2 * cut + 1) 4).1,
      (iterPairs f (2 * cut + 1) 5).1,
      (iterPairs f (2 * cut + 1) 6).1,
      (iterPairs f (2 * cut + 1) 7).1] = [2 * cut + 1, 2 * cut + 2, 2 * cut + 3, 2 * cut + 4,
      2 * cut + 4, 2 * cut + 4, 2 * cut + 4, 2 * cut + 5] ∧
    [carry (iterPairs f (2 * cut + 1) 0).2 (iterPairs f (2 * cut + 1) 0).1,
      carry (iterPairs f (2 * cut + 1) 1).2 (iterPairs f (2 * cut + 1) 1).1,
      carry (iterPairs f (2 * cut + 1) 2).2 (iterPairs f (2 * cut + 1) 2).1,
      carry (iterPairs f (2 * cut + 1) 3).2 (iterPairs f (2 * cut + 1) 3).1,
      carry (iterPairs f (2 * cut + 1) 4).2 (iterPairs f (2 * cut + 1) 4).1,
      carry (iterPairs f (2 * cut + 1) 5).2 (iterPairs f (2 * cut + 1) 5).1,
      carry (iterPairs f (2 * cut + 1) 6).2 (iterPairs f (2 * cut + 1) 6).1,
      carry (iterPairs f (2 * cut + 1) 7).2 (iterPairs f (2 * cut + 1) 7).1] = [1, 1, 1, 0, 0, 0, 1, 0] ∧
    ((f 5 = 6 ∧ (iterPairs f (2 * cut + 1) 7).2 (cut + 2) = 12 ∧
      carry (iterPairs f (2 * cut + 1) 7).2 (cut + 2) = 1 ∧ (iterPairs f (2 * cut + 1) 7).2 6 = 13) ∨
     (f 5 = 15 ∧ (iterPairs f (2 * cut + 1) 7).2 (cut + 2) = 8 ∧
      carry (iterPairs f (2 * cut + 1) 7).2 (cut + 2) = 0 ∧ (iterPairs f (2 * cut + 1) 7).2 8 = 8)) := @P196.Direct196Nongrowth.GroupThreeCenteredFutureProfile.centered_four_family_seven_steps

#print axioms P196.Direct196Nongrowth.GroupThreeCenteredFutureProfile.centered_four_family_seven_steps

import P196.Direct196Nongrowth.GroupThreeNinePrefixBackOneFuture

set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hL : 9 ≤ L)
    (hp : [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8] = [18, 16, 13, 5, 17, 6, 9, 9, 9])
    (hFBack6 : backCarry f L 6 = 1)  : (iterPairs f L 4).1 = L + 3 ∧
    Admissible (L + 3) (iterPairs f L 4).2 ∧
    [(iterPairs f L 4).2 0, (iterPairs f L 4).2 1,
      (iterPairs f L 4).2 2, (iterPairs f L 4).2 3,
      (iterPairs f L 4).2 4, (iterPairs f L 4).2 5,
      (iterPairs f L 4).2 6, (iterPairs f L 4).2 7] =
        [2, 15, 11, 3, 14, 8, 6, 9] ∧
    10 ≤ (iterPairs f L 4).2 8 ∧ (iterPairs f L 4).2 8 ≤ 13 ∧
    (iterPairs f L 6).1 = L + 3 ∧
    Admissible (L + 3) (iterPairs f L 6).2 ∧
    [(iterPairs f L 6).2 0, (iterPairs f L 6).2 1,
      (iterPairs f L 6).2 2, (iterPairs f L 6).2 3,
      (iterPairs f L 6).2 4, (iterPairs f L 6).2 5,
      (iterPairs f L 6).2 6] = [11, 2, 7, 16, 17, 15, 7] ∧
    (iterPairs f L 7).1 = L + 4 ∧ (iterPairs f L 7).2 6 = 13 := by
  exact P196.Direct196Nongrowth.GroupThreeNinePrefixBackOneFuture.nine_prefix_back_one_future f L hf hL hp hFBack6

#print axioms P196.Direct196Nongrowth.GroupThreeNinePrefixBackOneFuture.nine_prefix_back_one_future

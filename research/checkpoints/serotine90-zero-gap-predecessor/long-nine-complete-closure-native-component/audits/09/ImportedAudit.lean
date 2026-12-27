import P196.Direct196Nongrowth.GroupThreeBackOneAOneFuture

set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hRoom : 13 ≤ L)
    (hPrefix : [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12] = [18, 16, 13, 5, 17, 6, 9, 9, 9, 9, 9, 9, 9])
    (hFBack : backCarry f L 6 = 1)
    (hABack : backCarry (nextColumns f L) (L + 1) 7 = 1)  : (iterPairs f L 6).1 = L + 3 ∧
    Admissible (L + 3) (iterPairs f L 6).2 ∧
    [(iterPairs f L 6).2 0, (iterPairs f L 6).2 1, (iterPairs f L 6).2 2, (iterPairs f L 6).2 3, (iterPairs f L 6).2 4, (iterPairs f L 6).2 5] = [11, 2, 7, 16, 17, 15] ∧
    (iterPairs f L 7).1 = L + 4 ∧ (iterPairs f L 7).2 9 = 3 := by
  exact P196.Direct196Nongrowth.GroupThreeBackOneAOneFuture.six_back_one_a_back_one_forces_ninth_three f L hf hRoom hPrefix hFBack hABack

#print axioms P196.Direct196Nongrowth.GroupThreeBackOneAOneFuture.six_back_one_a_back_one_forces_ninth_three

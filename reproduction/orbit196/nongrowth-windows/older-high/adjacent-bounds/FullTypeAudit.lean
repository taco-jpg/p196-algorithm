import P196.Orbit196.NongrowthWindows.OlderHigh.AdjacentBounds

set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (x w : Nat → Nat) (N i B : Nat)
    (hx : Admissible N x) (hGrow : carry x N = 1)
    (hMap : nextColumns x N (i + 1) = w (i + 1))
    (hRoom : i + 1 < N)
    (hMatched : x i ≤ B + 9 * backCarry x N i)  : w (i + 1) + backCarry x N i ≤ B + 10 := by
  exact P196.Direct196Nongrowth.OlderHighAdjacentBounds.growing_next_bound_of_matched_previous x w N i B hx hGrow hMap hRoom hMatched

#print axioms P196.Direct196Nongrowth.OlderHighAdjacentBounds.growing_next_bound_of_matched_previous

example
    (w v s m : Nat → Nat) (N i : Nat)
    (hw : Admissible N w) (hv : Admissible N v) (hs : Admissible N s)
    (hWNG : carry w N = 0) (hVNG : carry v N = 0) (hSNG : carry s N = 0)
    (hWV : nextColumns w N i = v i)
    (hVS : nextColumns v N i = s i)
    (hSM : nextColumns s N i = m i)
    (hi : i < N) (hWBound : w i ≤ 14)
    (hWLow : carry w i = 0) (hVLow : carry v i = 1)
    (hWBack : backCarry w N i = 1)
    (hVBack : backCarry v N i = 1)  : (w i = 9 ∨ w i = 14) ∧ v i = 9 ∧ s i = 0 ∧ m i ≤ 2 := by
  exact P196.Direct196Nongrowth.OlderHighAdjacentBounds.three_nongrowing_outputs_from_small_high_pair w v s m N i hw hv hs hWNG hVNG hSNG hWV hVS hSM hi hWBound hWLow hVLow hWBack hVBack

#print axioms P196.Direct196Nongrowth.OlderHighAdjacentBounds.three_nongrowing_outputs_from_small_high_pair

example
    (s m : Nat → Nat) (N i : Nat)
    (hs : Admissible N s) (hNG : carry s N = 0)
    (hMap : nextColumns s N i = m i)
    (hMapNext : nextColumns s N (i + 1) = m (i + 1))
    (hRoom : i + 1 < N)
    (hLow : carry s i = 0) (hBack : backCarry s N i = 0)
    (hNine : m i = 9)  : m (i + 1) ≤ 17 := by
  exact P196.Direct196Nongrowth.OlderHighAdjacentBounds.nongrowing_nine_then_next_lt_eighteen s m N i hs hNG hMap hMapNext hRoom hLow hBack hNine

#print axioms P196.Direct196Nongrowth.OlderHighAdjacentBounds.nongrowing_nine_then_next_lt_eighteen

example
    (m k : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hk : Admissible (N + 1) k)
    (hGrow : carry m N = 1)
    (hMap : nextColumns m N (i + 1) = k (i + 1))
    (hRoom : i + 1 < N)
    (hMatched : m i = 3 + 9 * backCarry m N i)
    (hKBack : backCarry k (N + 1) (i + 1) = 1)  : 6 ≤ m (i + 1) := by
  exact P196.Direct196Nongrowth.OlderHighAdjacentBounds.growing_matched_next_lower_of_next_back m k N i hm hk hGrow hMap hRoom hMatched hKBack

#print axioms P196.Direct196Nongrowth.OlderHighAdjacentBounds.growing_matched_next_lower_of_next_back

example
    (x w : Nat → Nat) (N i a b : Nat)
    (hx : Admissible N x) (hGrow : carry x N = 1)
    (hMap : nextColumns x N (i + 1) = w (i + 1))
    (hRoom : i + 1 < N)
    (hPrevious : x i = 10 + a)
    (hLow : carry x (i + 1) = 1)
    (hBack : backCarry x N i = 1)
    (hOutput : w (i + 1) = a + b + 1)
    (hBase : 2 ≤ b ∧ b ≤ 4)  : x (i + 1) = b + 9 * backCarry x N (i + 1) ∧
    carry x (i + 1 + 1) = backCarry x N (i + 1) := by
  exact P196.Direct196Nongrowth.OlderHighAdjacentBounds.growing_matched_next_of_previous_and_output x w N i a b hx hGrow hMap hRoom hPrevious hLow hBack hOutput hBase

#print axioms P196.Direct196Nongrowth.OlderHighAdjacentBounds.growing_matched_next_of_previous_and_output

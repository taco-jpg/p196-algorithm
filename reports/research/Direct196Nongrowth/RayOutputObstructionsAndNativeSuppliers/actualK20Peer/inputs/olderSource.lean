import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. Exact local inequalities for the retained older high-column history. All finite words, widths, local maps and carry premises are explicit. Actual-history extraction of the older ports remains separate; no actual M6 exclusion is asserted.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.OlderHighAdjacentBounds

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)

private theorem back_step (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    backCarry q L i = (q i + backCarry q L (i + 1)) / 10 := by
  have he := (folded_carry_transition q L i hi ha.2.2.2.1).2
  have hind : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, hind] using he

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he

private theorem nongrowing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hGrow : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hGrow
  have hind : L - 1 - i = L - (i + 1) := by omega
  rw [hind] at he
  exact he

theorem growing_next_bound_of_matched_previous
    (x w : Nat → Nat) (N i B : Nat)
    (hx : Admissible N x) (hGrow : carry x N = 1)
    (hMap : nextColumns x N (i + 1) = w (i + 1))
    (hRoom : i + 1 < N)
    (hMatched : x i ≤ B + 9 * backCarry x N i) :
    w (i + 1) + backCarry x N i ≤ B + 10 := by
  have hPrevious : i + 1 - 1 = i := by omega
  have hBalance := growing_balance x N (i + 1) hx (by omega) hRoom hGrow
  rw [hMap, hPrevious] at hBalance
  have hColumn := column_equation x (i + 1)
  have hOutput := output_bounded x (i + 1)
  have hBackBit := back_bit x N (i + 1) hx
  omega

theorem three_nongrowing_outputs_from_small_high_pair
    (w v s m : Nat → Nat) (N i : Nat)
    (hw : Admissible N w) (hv : Admissible N v) (hs : Admissible N s)
    (hWNG : carry w N = 0) (hVNG : carry v N = 0) (hSNG : carry s N = 0)
    (hWV : nextColumns w N i = v i)
    (hVS : nextColumns v N i = s i)
    (hSM : nextColumns s N i = m i)
    (hi : i < N) (hWBound : w i ≤ 14)
    (hWLow : carry w i = 0) (hVLow : carry v i = 1)
    (hWBack : backCarry w N i = 1)
    (hVBack : backCarry v N i = 1) :
    (w i = 9 ∨ w i = 14) ∧ v i = 9 ∧ s i = 0 ∧ m i ≤ 2 := by
  have hWBit := back_bit w N (i + 1) hw
  have hVBit := back_bit v N (i + 1) hv
  have hWStep := back_step w N i hw hi
  have hVStep := back_step v N i hv hi
  rw [hWBack] at hWStep
  rw [hVBack] at hVStep
  have hWLowEq : carry w (i + 1) = (w i + carry w i) / 10 := rfl
  have hVLowEq : carry v (i + 1) = (v i + carry v i) / 10 := rfl
  rw [hWLow] at hWLowEq
  rw [hVLow] at hVLowEq
  have hWBalance := nongrowing_balance w N i hw hi hWNG
  rw [hWV, hWLow, hWBack] at hWBalance
  have hVLower : 9 ≤ v i := by omega
  have hWCases : w i = 9 ∨ w i = 14 := by omega
  have hVNine : v i = 9 := by omega
  have hVNextBack : backCarry v N (i + 1) = 1 := by omega
  have hVNextLow : carry v (i + 1) = 1 := by omega
  have hVBalance := nongrowing_balance v N i hv hi hVNG
  rw [hVS, hVLow, hVBack] at hVBalance
  have hSZero : s i = 0 := by omega
  have hSBit := back_bit s N (i + 1) hs
  have hSLowBit := carry_bounded s N hs.2.2.1 i (by omega)
  have hSStep := back_step s N i hs hi
  rw [hSZero] at hSStep
  have hSBackZero : backCarry s N i = 0 := by omega
  have hSLowEq : carry s (i + 1) = (s i + carry s i) / 10 := rfl
  have hSNextLow : carry s (i + 1) = 0 := by omega
  have hSBalance := nongrowing_balance s N i hs hi hSNG
  rw [hSM, hSZero, hSBackZero, hSNextLow] at hSBalance
  have hMSmall : m i ≤ 2 := by omega
  exact ⟨hWCases, hVNine, hSZero, hMSmall⟩

theorem nongrowing_nine_then_next_lt_eighteen
    (s m : Nat → Nat) (N i : Nat)
    (hs : Admissible N s) (hNG : carry s N = 0)
    (hMap : nextColumns s N i = m i)
    (hMapNext : nextColumns s N (i + 1) = m (i + 1))
    (hRoom : i + 1 < N)
    (hLow : carry s i = 0) (hBack : backCarry s N i = 0)
    (hNine : m i = 9) :
    m (i + 1) ≤ 17 := by
  have hi : i < N := by omega
  have hBit := back_bit s N (i + 1) hs
  have hNextBit := back_bit s N (i + 1 + 1) hs
  have hStep := back_step s N i hs hi
  rw [hBack] at hStep
  have hLowEq : carry s (i + 1) = (s i + carry s i) / 10 := rfl
  rw [hLow] at hLowEq
  have hBalance := nongrowing_balance s N i hs hi hNG
  rw [hMap, hNine, hLow, hBack] at hBalance
  have hFour : s i = 4 := by omega
  have hNextLow : carry s (i + 1) = 0 := by omega
  have hNextBack : backCarry s N (i + 1) = 1 := by omega
  have hNextBound := hs.2.2.1 (i + 1) hRoom
  have hNextStep := back_step s N (i + 1) hs hRoom
  rw [hNextBack] at hNextStep
  have hNextLowEq : carry s (i + 1 + 1) =
      (s (i + 1) + carry s (i + 1)) / 10 := rfl
  rw [hNextLow] at hNextLowEq
  have hNextBalance := nongrowing_balance s N (i + 1) hs hRoom hNG
  rw [hMapNext, hNextLow, hNextBack] at hNextBalance
  omega

theorem growing_matched_next_lower_of_next_back
    (m k : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hk : Admissible (N + 1) k)
    (hGrow : carry m N = 1)
    (hMap : nextColumns m N (i + 1) = k (i + 1))
    (hRoom : i + 1 < N)
    (hMatched : m i = 3 + 9 * backCarry m N i)
    (hKBack : backCarry k (N + 1) (i + 1) = 1) :
    6 ≤ m (i + 1) := by
  apply Classical.byContradiction
  intro hNot
  have hSmall : m (i + 1) ≤ 5 := by omega
  have hi : i < N := by omega
  have hLowBit := carry_bounded m N hm.2.2.1 i (by omega)
  have hBackBit := back_bit m N i hm
  have hNextBit := back_bit m N (i + 1 + 1) hm
  have hLowEq : carry m (i + 1) = (m i + carry m i) / 10 := rfl
  rw [hMatched] at hLowEq
  have hLowMatch : carry m (i + 1) = backCarry m N i := by omega
  have hNextStep := back_step m N (i + 1) hm hRoom
  have hNextBackZero : backCarry m N (i + 1) = 0 := by omega
  have hNextLowEq : carry m (i + 1 + 1) =
      (m (i + 1) + carry m (i + 1)) / 10 := rfl
  have hNextLowZero : carry m (i + 1 + 1) = 0 := by omega
  have hKBit := back_bit k (N + 1) (i + 1 + 1) hk
  have hKStep := back_step k (N + 1) (i + 1) hk (by omega)
  rw [hKBack] at hKStep
  have hKLower : 9 ≤ k (i + 1) := by omega
  have hPrevious : i + 1 - 1 = i := by omega
  have hBalance := growing_balance m N (i + 1) hm (by omega) hRoom hGrow
  rw [hMap, hPrevious, hMatched, hLowMatch, hNextBackZero, hNextLowZero] at hBalance
  omega

theorem growing_matched_next_of_previous_and_output
    (x w : Nat → Nat) (N i a b : Nat)
    (hx : Admissible N x) (hGrow : carry x N = 1)
    (hMap : nextColumns x N (i + 1) = w (i + 1))
    (hRoom : i + 1 < N)
    (hPrevious : x i = 10 + a)
    (hLow : carry x (i + 1) = 1)
    (hBack : backCarry x N i = 1)
    (hOutput : w (i + 1) = a + b + 1)
    (hBase : 2 ≤ b ∧ b ≤ 4) :
    x (i + 1) = b + 9 * backCarry x N (i + 1) ∧
    carry x (i + 1 + 1) = backCarry x N (i + 1) := by
  have hPreviousIndex : i + 1 - 1 = i := by omega
  have hBalance := growing_balance x N (i + 1) hx (by omega) hRoom hGrow
  rw [hMap, hPreviousIndex, hPrevious, hLow, hBack, hOutput] at hBalance
  have hBound := hx.2.2.1 (i + 1) hRoom
  have hLowBit := carry_bounded x N hx.2.2.1 (i + 1 + 1) (by omega)
  have hBackBit := back_bit x N (i + 1) hx
  have hNextBackBit := back_bit x N (i + 1 + 1) hx
  have hStep := back_step x N (i + 1) hx hRoom
  have hEqual : carry x (i + 1 + 1) = backCarry x N (i + 1) := by omega
  exact ⟨by omega, hEqual⟩

#print axioms growing_next_bound_of_matched_previous
#print axioms three_nongrowing_outputs_from_small_high_pair
#print axioms nongrowing_nine_then_next_lt_eighteen
#print axioms growing_matched_next_lower_of_next_back
#print axioms growing_matched_next_of_previous_and_output
end P196.Direct196Nongrowth.OlderHighAdjacentBounds

import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED.
Exact SAME-predecessor profiles for outputs [2,2,4,4,17] and [2,2,4,4,18].
The growing proof retains and discharges both second-input phases 0 and 9.
No inverse enumeration, rank premise, occurrence assertion, or native run.
-/
namespace P196.Direct196Nongrowth.MTwoTwoFourFourHighParents
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

private theorem fringe_carry_equations (q : Nat→Nat) (N i : Nat)
    (hq : Admissible N q) (hi : i<N) :
    carry q (i+1)=(q i+carry q i)/10 ∧
      backCarry q N i=(q i+backCarry q N (i+1))/10 := by
  have hIndex : N-1-i=N-(i+1) := by omega
  simpa only [backCarry,hIndex] using
    folded_carry_transition q N i hi hq.2.2.2.1

private theorem fringe_nongrowing_equation (q : Nat→Nat) (N i : Nat)
    (hq : Admissible N q) (hi : i<N) (hZero : carry q N=0) :
    nextColumns q N i+10*(carry q (i+1)+backCarry q N i) =
      2*q i+carry q i+backCarry q N (i+1) := by
  have hIndex : N-1-i=N-(i+1) := by omega
  simpa only [backCarry,hIndex] using
    next_column_no_overflow q N i hi hq.2.2.2.1 hZero

private theorem canonical_next_map
    (n s : Nat) (b d : Nat → Nat) (K L : Nat)
    (hb : Canonical (orbit n s) b K)
    (hd : Canonical (orbit n (s + 1)) d L) :
    nextWidth (columnSum b K) K = L ∧
      ∀ i, i < L → nextColumns (columnSum b K) K i = columnSum d L i := by
  let q : Nat → Nat := columnSum b K
  obtain ⟨f,hf,hrep⟩ := representation_next (orbit n s) b q K hb
    (fun _ _ => rfl)
  have hdStep : Canonical (step (orbit n s)) d L := hd
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step (orbit n s)) f d (nextWidth q K) L hf hdStep
  refine ⟨hw,?_⟩
  intro i hi
  exact (hrep i (by rw [hw]; exact hi)).symm.trans
    (hcols i (by rw [hw]; exact hi))

private theorem bit_one (b : Nat) (hb : b ≤ 1) (hne : b ≠ 0) :
    b = 1 := by omega

private theorem one_step_clock (t : Nat) (ht : 1 ≤ t) :
    (t - 1) + 1 = t := by
  omega

private theorem fringe_growing_equation (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hi0 : 0 < i) (hi : i < N)
    (hGrow : carry q N = 1) :
    nextColumns q N i + 10 * (carry q (i + 1) + backCarry q N (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q N i := by
  have hIndex : N - (i - 1) = N - i + 1 := by omega
  simpa only [backCarry,hIndex] using
    next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hGrow

private theorem scalar_growing_two (x c b : Nat)
    (_hx : x ≤ 18) (_hcBit : c ≤ 1) (_hb : b ≤ 1)
    (_hc : c = x / 10) (_hr : 1 = (x + b) / 10)
    (_he : 2 + 10 * c = x + 1) :
    x = 11 ∧ c = 1 := by
  have hCases : c = 0 ∨ c = 1 := by omega
  rcases hCases with rfl | rfl <;> omega

private theorem scalar_zero_or_nine (x c b d : Nat)
    (_hx : x ≤ 18) (_hcBit : c ≤ 1) (_hb : b ≤ 1) (_hd : d ≤ 1)
    (_hc : c = (x + 1) / 10) (_hr : b = (x + d) / 10)
    (_he : 10 * c = x + b) :
    (x = 0 ∧ c = 0 ∧ b = 0) ∨
      (x = 9 ∧ c = 1 ∧ b = 1 ∧ d = 1) := by
  have hCCases : c = 0 ∨ c = 1 := by omega
  have hBCases : b = 0 ∨ b = 1 := by omega
  rcases hCCases with rfl | rfl <;>
    rcases hBCases with rfl | rfl <;> omega

private theorem scalar_third_after_zero (x c b d : Nat)
    (_hx : x ≤ 18) (_hcBit : c ≤ 1) (_hb : b ≤ 1) (_hd : d ≤ 1)
    (_hc : c = x / 10) (_hr : b = (x + d) / 10)
    (_he : 4 + 10 * c = x + b) :
    (x = 4 ∧ c = 0 ∧ b = 0) ∨
      (x = 13 ∧ c = 1 ∧ b = 1) := by
  have hCCases : c = 0 ∨ c = 1 := by omega
  have hBCases : b = 0 ∨ b = 1 := by omega
  rcases hCCases with rfl | rfl <;>
    rcases hBCases with rfl | rfl <;> omega

private theorem scalar_third_after_nine (x c d : Nat)
    (_hx : x ≤ 18) (_hcBit : c ≤ 1) (_hd : d ≤ 1)
    (_hc : c = (x + 1) / 10) (_hr : 1 = (x + d) / 10)
    (_he : 4 + 10 * (c + 1) = x + 11) :
    x = 13 ∧ c = 1 := by
  have hCases : c = 0 ∨ c = 1 := by omega
  rcases hCases with rfl | rfl <;> omega

private theorem scalar_fourth_low (x c b d : Nat)
    (_hx : x ≤ 18) (_hcBit : c ≤ 1) (_hb : b ≤ 1) (_hd : d ≤ 1)
    (_hc : c = x / 10) (_hr : b = (x + d) / 10)
    (_he : 10 * c = x + b) :
    x = 0 ∧ c = 0 ∧ b = 0 := by
  have hCCases : c = 0 ∨ c = 1 := by omega
  have hBCases : b = 0 ∨ b = 1 := by omega
  rcases hCCases with rfl | rfl <;>
    rcases hBCases with rfl | rfl <;> omega

private theorem scalar_high_after_zero (y x c b : Nat)
    (_hy : 17 ≤ y) (_hx : x ≤ 18)
    (_hcBit : c ≤ 1) (_hb : b ≤ 1)
    (_hc : c = x / 10) (_he : y + 10 * c = x + b) : False := by
  have hCases : c = 0 ∨ c = 1 := by omega
  rcases hCases with rfl | rfl <;> omega

private theorem scalar_high_after_nine (y x c : Nat)
    (_hy : 17 ≤ y) (_hx : x ≤ 18) (_hcBit : c ≤ 1)
    (_hc : c = (x + 1) / 10)
    (_he : y + 10 * (c + 1) = x + 11) : False := by
  have hCases : c = 0 ∨ c = 1 := by omega
  rcases hCases with rfl | rfl <;> omega

private theorem scalar_nongrowing_high (y x c b : Nat)
    (hTail : y = 17 ∨ y = 18)
    (_hx : x ≤ 18) (_hcBit : c ≤ 1) (_hb : b ≤ 1)
    (_hc : c = x / 10) (_hr : 0 = (x + b) / 10)
    (_he : y + 10 * c = 2 * x + b) :
    (y = 17 ∧ x = 8 ∧ c = 0 ∧ b = 1) ∨
      (y = 18 ∧ x = 9 ∧ c = 0 ∧ b = 0) := by
  have hCCases : c = 0 ∨ c = 1 := by omega
  have hBCases : b = 0 ∨ b = 1 := by omega
  rcases hTail with rfl | rfl <;>
    rcases hCCases with rfl | rfl <;>
    rcases hBCases with rfl | rfl <;> omega

private theorem high_tail_lower (y : Nat) (hTail : y = 17 ∨ y = 18) :
    17 ≤ y := by
  rcases hTail with rfl | rfl <;> decide

private theorem output_width (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 5 ≤ L)
    (h0 : q 0 = 2) (h1 : q 1 = 2) (h2 : q 2 = 4)
    (h3 : q 3 = 4) (h4 : q 4 = 17 ∨ q 4 = 18) : 9 ≤ L := by
  have hCases : L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 ∨ 9 ≤ L := by omega
  have hHigh := high_tail_lower (q 4) h4
  have hs := hq.2.2.2.1 4 (Nat.lt_of_lt_of_le (by decide : 4 < 5) hL)
  rcases hCases with rfl | rfl | rfl | rfl | hNine
  · have hMirror : q 4 = q 0 := hs
    omega
  · have hMirror : q 4 = q 1 := hs
    omega
  · have hMirror : q 4 = q 2 := hs
    omega
  · have hMirror : q 4 = q 3 := hs
    omega
  · exact hNine

private theorem input_width_eight (q : Nat → Nat) (N M : Nat)
    (hWidth : nextWidth q N = M) (hM : 9 ≤ M) : 8 ≤ N := by
  unfold nextWidth at hWidth
  split at hWidth <;> omega


end P196.Direct196Nongrowth.MTwoTwoFourFourHighParents

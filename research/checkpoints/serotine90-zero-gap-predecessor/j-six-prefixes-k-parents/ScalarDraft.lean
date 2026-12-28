import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-! SOURCE_ONLY_UNCOMPILED. Partial scalar proof development for the six-J canonical K core. The complete canonical endpoint is still under construction. -/

namespace P196.Direct196Nongrowth.JSixPrefixesNongrowingKParents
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

private theorem scalar_growing_sixteen (x c : Nat)
    (_hc : c = x / 10) (_he : 16 + 10 * c = x + 1) : False := by
  omega

private theorem scalar_sixteen_outer (x c b : Nat)
    (_hb : b ≤ 1) (_hc : c = x / 10) (_hr : 0 = (x + b) / 10)
    (_he : 16 + 10 * c = 2 * x + b) :
    x = 8 ∧ c = 0 ∧ b = 0 := by
  omega

private theorem scalar_seventeen_after_eight (x c b : Nat)
    (_hb : b ≤ 1) (_hc : c = x / 10) (_hr : 0 = (x + b) / 10)
    (_he : 17 + 10 * c = 2 * x + b) :
    x = 8 ∧ c = 0 ∧ b = 1 := by
  omega

private theorem scalar_fifteen_after_eight (x c b : Nat)
    (_hb : b ≤ 1) (_hc : c = x / 10) (_hr : 1 = (x + b) / 10)
    (_he : 15 + 10 * (c + 1) = 2 * x + b) :
    x = 17 ∧ c = 1 ∧ b = 1 := by
  omega

private theorem scalar_zero_after_seventeen (x c b : Nat)
    (_hb : b ≤ 1) (_hc : c = (x + 1) / 10) (_hr : 1 = (x + b) / 10)
    (_he : 10 * (c + 1) = 2 * x + 1 + b) :
    x = 9 ∧ c = 1 ∧ b = 1 := by
  omega

private theorem scalar_nine_after_seventeen (x c b : Nat)
    (_hb : b ≤ 1) (_hc : c = (x + 1) / 10) (_hr : 1 = (x + b) / 10)
    (_he : 9 + 10 * (c + 1) = 2 * x + 1 + b) :
    x = 14 ∧ c = 1 ∧ b = 0 := by
  omega

private theorem scalar_four_low_tails (u x c b : Nat)
    (hu : u = 2 ∨ u = 11 ∨ u = 7 ∨ u = 16) (_hb : b ≤ 1)
    (_hc : c = (x + 1) / 10) (_hr : 1 = (x + b) / 10)
    (_he : u + 10 * (c + 1) = 2 * x + 1 + b) :
    c = 1 ∧
      ((u = 2 ∧ x = 10 ∧ b = 1) ∨
       (u = 11 ∧ x = 15 ∧ b = 0) ∨
       (u = 7 ∧ x = 13 ∧ b = 0) ∨
       (u = 16 ∧ x = 17 ∧ b = 1)) := by
  have hBit : b = 0 ∨ b = 1 := by omega
  rcases hu with rfl | rfl | rfl | rfl <;>
    rcases hBit with rfl | rfl <;> omega

private theorem scalar_two_high_tails (u x c b : Nat)
    (hu : u = 11 ∨ u = 16) (_hb : b ≤ 1)
    (_hc : c = (x + 1) / 10) (_hr : 0 = (x + b) / 10)
    (_he : u + 10 * c = 2 * x + 1 + b) :
    c = 0 ∧
      ((u = 11 ∧ x = 5 ∧ b = 0) ∨
       (u = 16 ∧ x = 7 ∧ b = 1)) := by
  have hBit : b = 0 ∨ b = 1 := by omega
  rcases hu with rfl | rfl <;> rcases hBit with rfl | rfl <;> omega

private theorem sixteen_forces_nongrowing (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (h0 : nextColumns q N 0 = 16) :
    carry q N = 0 := by
  by_cases hZero : carry q N = 0
  · exact hZero
  · have hGrow := bit_one (carry q N)
      (carry_bounded q N hq.2.2.1 N (Nat.le_refl N)) hZero
    have hEq := next_column_overflow_outer q N hq.1 hGrow
    rw [h0] at hEq
    have hLow : carry q 1 = q 0 / 10 := rfl
    exact False.elim (scalar_growing_sixteen (q 0) (carry q 1) hLow hEq)

end P196.Direct196Nongrowth.JSixPrefixesNongrowingKParents

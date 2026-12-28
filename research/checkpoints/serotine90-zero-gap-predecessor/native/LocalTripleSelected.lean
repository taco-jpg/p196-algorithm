import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED.
The three-column output [15,2,0] is impossible for one admissible decimal step.
The numeric endpoint applies to the supplied canonical row at every positive
orbit age. Only the accepted canonical representation transport is imported.
-/

namespace P196.Direct196Nongrowth.FifteenTwoZeroObstruction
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

private theorem scalar_growing_fifteen (x c : Nat)
    (hc : c = x / 10) (he : 15 + 10 * c = x + 1) : False := by
  omega

private theorem scalar_fifteen_outer (x c b : Nat)
    (hb : b ≤ 1) (hc : c = x / 10) (hr : 0 = (x + b) / 10)
    (he : 15 + 10 * c = 2 * x + b) :
    x = 7 ∧ c = 0 ∧ b = 1 := by
  omega

private theorem scalar_two_after_seven (x c b : Nat)
    (hb : b ≤ 1) (hc : c = x / 10) (hr : 1 = (x + b) / 10)
    (he : 2 + 10 * (c + 1) = 2 * x + b) :
    x = 11 ∧ c = 1 ∧ b = 0 := by
  omega

private theorem scalar_zero_after_eleven (x c b : Nat)
    (hb : b ≤ 1) (hc : c = (x + 1) / 10) (_hr : 0 = (x + b) / 10)
    (he : 10 * c = 2 * x + 1 + b) : False := by
  omega

private theorem fifteen_forces_nongrowing (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (h0 : nextColumns q N 0 = 15) :
    carry q N = 0 := by
  by_cases hZero : carry q N = 0
  · exact hZero
  · have hGrow := bit_one (carry q N)
      (carry_bounded q N hq.2.2.1 N (Nat.le_refl N)) hZero
    have hEq := next_column_overflow_outer q N hq.1 hGrow
    rw [h0] at hEq
    have hLow : carry q 1 = q 0 / 10 := rfl
    exact False.elim (scalar_growing_fifteen (q 0) (carry q 1) hLow hEq)

private theorem one_step_clock (t : Nat) (ht : 1 ≤ t) :
    (t - 1) + 1 = t := by
  omega

theorem no_output_fifteen_two_zero
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q)
    (hWidth : 3 ≤ nextWidth q N)
    (h0 : nextColumns q N 0 = 15)
    (h1 : nextColumns q N 1 = 2)
    (h2 : nextColumns q N 2 = 0) : False := by
  have hZero := fifteen_forces_nongrowing q N hq h0
  have hN : 3 ≤ N := by
    simpa only [nextWidth,hZero,if_pos] using hWidth
  have hI0 : 0 < N := Nat.lt_of_lt_of_le (by decide : 0 < 3) hN
  have hI1 : 1 < N := Nat.lt_of_lt_of_le (by decide : 1 < 3) hN
  have hI2 : 2 < N := Nat.lt_of_lt_of_le (by decide : 2 < 3) hN
  have hBit (i : Nat) : backCarry q N i ≤ 1 :=
    carry_bounded q N hq.2.2.1 (N - i) (Nat.sub_le N i)
  have hLow0 : carry q 0 = 0 := rfl
  have hBack0 : backCarry q N 0 = 0 := by
    simpa only [backCarry,Nat.sub_zero] using hZero
  have hDiv0 : carry q 1 = q 0 / 10 := rfl
  have hStep0 := (fringe_carry_equations q N 0 hq hI0).2
  rw [hBack0] at hStep0
  have hEq0 := fringe_nongrowing_equation q N 0 hq hI0 hZero
  rw [h0,hBack0,hLow0] at hEq0
  have hEq0' : 15 + 10 * carry q 1 = 2 * q 0 + backCarry q N 1 := by
    simpa only [Nat.add_zero] using hEq0
  obtain ⟨_,hLow1,hBack1⟩ := scalar_fifteen_outer
    (q 0) (carry q 1) (backCarry q N 1) (hBit 1) hDiv0 hStep0 hEq0'
  have hDiv1 : carry q 2 = q 1 / 10 := by
    rw [carry,hLow1,Nat.add_zero]
  have hStep1 := (fringe_carry_equations q N 1 hq hI1).2
  rw [hBack1] at hStep1
  have hEq1 := fringe_nongrowing_equation q N 1 hq hI1 hZero
  rw [h1,hBack1,hLow1] at hEq1
  have hEq1' : 2 + 10 * (carry q 2 + 1) = 2 * q 1 + backCarry q N 2 := by
    simpa only [Nat.add_zero] using hEq1
  obtain ⟨_,hLow2,hBack2⟩ := scalar_two_after_seven
    (q 1) (carry q 2) (backCarry q N 2) (hBit 2) hDiv1 hStep1 hEq1'
  have hDiv2 : carry q 3 = (q 2 + 1) / 10 := by
    rw [carry,hLow2]
  have hStep2 := (fringe_carry_equations q N 2 hq hI2).2
  rw [hBack2] at hStep2
  have hEq2 := fringe_nongrowing_equation q N 2 hq hI2 hZero
  rw [h2,hBack2,hLow2] at hEq2
  have hEq2' : 10 * carry q 3 = 2 * q 2 + 1 + backCarry q N 3 := by
    simpa only [Nat.add_zero,Nat.zero_add] using hEq2
  exact scalar_zero_after_eleven
    (q 2) (carry q 3) (backCarry q N 3) (hBit 3) hDiv2 hStep2 hEq2'

theorem numeric_after_one_no_fifteen_two_zero
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 3 ≤ L) :
    ¬ (columnSum d L 0 = 15 ∧ columnSum d L 1 = 2 ∧
      columnSum d L 2 = 0) := by
  rintro ⟨h0,h1,h2⟩
  obtain ⟨b,K,hb⟩ := canonical_exists (orbit n (t - 1))
    (orbit_positive n hn (t - 1))
  have hdNext : Canonical (orbit n ((t - 1) + 1)) d L := by
    rw [one_step_clock t ht]
    exact hd
  obtain ⟨hWidth,hMap⟩ := canonical_next_map n (t - 1) b d K L hb hdNext
  have hbA : Admissible K (columnSum b K) :=
    NormalizationBridge.canonical_admissible (orbit n (t - 1)) b K hb
  have hW : 3 ≤ nextWidth (columnSum b K) K := by
    rw [hWidth]
    exact hL
  exact no_output_fifteen_two_zero (columnSum b K) K hbA hW
    ((hMap 0 (Nat.lt_of_lt_of_le (by decide : 0 < 3) hL)).trans h0)
    ((hMap 1 (Nat.lt_of_lt_of_le (by decide : 1 < 3) hL)).trans h1)
    ((hMap 2 (Nat.lt_of_lt_of_le (by decide : 2 < 3) hL)).trans h2)

#print axioms no_output_fifteen_two_zero
#print axioms numeric_after_one_no_fifteen_two_zero
end P196.Direct196Nongrowth.FifteenTwoZeroObstruction

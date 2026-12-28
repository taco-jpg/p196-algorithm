import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED.
Scalar necessary predecessor restrictions for the child prefix7,1,4,9.
The short theorem uses only the first three outputs. The full theorem
retains every fifth-column alternative and its ordinary/reflected carry.
The canonical wrapper supplies the SAME full transition and equal width.
No PrefixInverse, finite certificate, rank or computed row is a premise.
-/
namespace P196.Direct196Nongrowth.ChildSevenOneFourNinePredecessor
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem scalar_bit_zero (c : Nat) (hc : c ≤ 1)
    (hnot : c = 1 → False) : c = 0 := by omega

private theorem scalar_growing_seven (a l : Nat) (hl : l ≤ 1)
    (he : 7 + 10*l = a + 1) :
    (a = 6 ∧ l = 0) ∨ (a = 16 ∧ l = 1) := by omega

private theorem scalar_growing_seven_one_false (a l b : Nat)
    (hl : l = (a+1)/10) (hbit : l ≤ 1)
    (he : 1 + 10*(l+1) = a+17+b) : False := by omega

private theorem scalar_outer_seven (a l b : Nat)
    (hl : l = a/10) (hb : b ≤ 1)
    (he : 7 + 10*l = 2*a+b) :
    a = 3 ∧ l = 0 ∧ b = 1 := by omega

private theorem scalar_one_after_three (a l b : Nat)
    (hl : l = a/10) (hb : b ≤ 1) (hr : 1 = (a+b)/10)
    (he : 1 + 10*(l+1) = 2*a+b) :
    a = 10 ∧ l = 1 ∧ b = 1 := by omega

private theorem scalar_four_after_ten (a l b : Nat)
    (hl : l = (a+1)/10) (hb : b ≤ 1) (hr : 1 = (a+b)/10)
    (he : 4 + 10*(l+1) = 2*a+1+b) :
    a = 11 ∧ l = 1 ∧ b = 1 := by omega

private theorem scalar_nine_after_eleven (a l b : Nat)
    (hl : l = (a+1)/10) (hbit : l ≤ 1) (hb : b ≤ 1) (hr : 1 = (a+b)/10)
    (he : 9 + 10*(l+1) = 2*a+1+b) :
    a = 14 ∧ l = 1 ∧ b = 0 := by omega

private theorem scalar_fifth (v a l b : Nat)
    (hv : v = 17 ∨ v = 9 ∨ v = 14)
    (hl : l = (a+1)/10) (hb : b ≤ 1) (hr : 0 = (a+b)/10)
    (he : v + 10*l = 2*a+1+b) :
    (v = 17 ∧ a = 8 ∧ l = 0 ∧ b = 0) ∨
      (v = 9 ∧ a = 4 ∧ l = 0 ∧ b = 0) ∨
      (v = 9 ∧ a = 9 ∧ l = 1 ∧ b = 0) ∨
      (v = 14 ∧ a = 6 ∧ l = 0 ∧ b = 1) := by omega

private theorem folded_ports (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hi : i < N) :
    carry q (i+1) = (q i + carry q i)/10 ∧
      backCarry q N i = (q i + backCarry q N (i+1))/10 := by
  have h := folded_carry_transition q N i hi hq.2.2.2.1
  have hind : N - (i+1) = N - 1 - i := by omega
  simpa only [backCarry, hind] using h

private theorem growing_one_balance (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 1 < N) (hGrow : carry q N = 1) :
    nextColumns q N 1 + 10*(carry q 2+1) =
      q 1 + q 0 + carry q 1 + backCarry q N 1 := by
  have h := next_column_overflow_interior q N 1 (by decide) hN
    hq.2.2.2.1 hGrow
  have hind : N-1+1=N := Nat.sub_add_cancel (Nat.le_of_lt hN)
  rw [hind, hGrow] at h
  exact h

private theorem nongrowing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hZero : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hZero
  have hind : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, hind] using he

private theorem clock_succ (t : Nat) (ht : 1 ≤ t) :
    t-1+1=t := by omega

private theorem next_width_room (q : Nat → Nat) (N M : Nat)
    (hN : 5 ≤ N) (hw : nextWidth q N = M) : 5 ≤ M := by
  unfold nextWidth at hw
  split at hw <;> omega

theorem child_seven_one_four_predecessor
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 3 ≤ N)
    (h0 : nextColumns q N 0 = 7) (h1 : nextColumns q N 1 = 1)
    (h2 : nextColumns q N 2 = 4) :
    carry q N = 0 ∧ q 0 = 3 ∧ q 1 = 10 ∧ q 2 = 11 ∧
    carry q 1 = 0 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
    backCarry q N 1 = 1 ∧ backCarry q N 2 = 1 ∧ backCarry q N 3 = 1 := by
  have h0N : 0 < N := Nat.lt_of_lt_of_le (by decide : 0 < 3) hN
  have h1N : 1 < N := Nat.lt_of_lt_of_le (by decide : 1 < 3) hN
  have h2N : 2 < N := Nat.lt_of_lt_of_le (by decide : 2 < 3) hN
  have hLowOne := carry_bounded q N hq.2.2.1 1 (Nat.le_of_lt h1N)
  have hLowTwo := carry_bounded q N hq.2.2.1 2 (Nat.le_of_lt h2N)
  have hZero : carry q N = 0 := by
    apply scalar_bit_zero (carry q N)
      (carry_bounded q N hq.2.2.1 N (Nat.le_refl N))
    intro hGrow
    have hOuter := next_column_overflow_outer q N hq.1 hGrow
    rcases scalar_growing_seven (q 0) (carry q 1) hLowOne
        (by simpa only [h0] using hOuter) with ⟨hA0,hL1⟩ | ⟨hA0,hL1⟩
    · have hSmall : q 0 ≤ 8 := by rw [hA0]; decide
      have hz := NormalizationBridge.outer_small_no_overflow q N hq hSmall
      exact Nat.zero_ne_one (hz.symm.trans hGrow)
    · have hBalance := growing_one_balance q N hq h1N hGrow
      have hl : carry q 2 = (q 1+1)/10 := by
        simpa only [hL1] using (folded_ports q N 1 hq h1N).1
      exact scalar_growing_seven_one_false (q 1) (carry q 2)
        (backCarry q N 1) hl hLowTwo
        (by simpa only [h1,hA0,hL1] using hBalance)
  have hLow0 : carry q 0 = 0 := rfl
  have hBack0 : backCarry q N 0 = 0 := by
    simpa only [backCarry,Nat.sub_zero] using hZero
  have hP0 := folded_ports q N 0 hq h0N
  have hE0 := nongrowing_balance q N 0 hq h0N hZero
  obtain ⟨hA0,hL1,hB1⟩ := scalar_outer_seven (q 0) (carry q 1)
    (backCarry q N 1)
    (by simpa only [hLow0,Nat.add_zero] using hP0.1)
    (backCarry_bounded q N 1 hq.2.2.1)
    (by simpa only [h0,hLow0,hBack0,Nat.add_zero] using hE0)
  have hP1 := folded_ports q N 1 hq h1N
  have hE1 := nongrowing_balance q N 1 hq h1N hZero
  obtain ⟨hA1,hL2,hB2⟩ := scalar_one_after_three (q 1) (carry q 2)
    (backCarry q N 2)
    (by simpa only [hL1,Nat.add_zero] using hP1.1)
    (backCarry_bounded q N 2 hq.2.2.1)
    (by simpa only [hB1] using hP1.2)
    (by simpa only [h1,hL1,hB1,Nat.add_zero] using hE1)
  have hP2 := folded_ports q N 2 hq h2N
  have hE2 := nongrowing_balance q N 2 hq h2N hZero
  obtain ⟨hA2,hL3,hB3⟩ := scalar_four_after_ten (q 2) (carry q 3)
    (backCarry q N 3)
    (by simpa only [hL2] using hP2.1)
    (backCarry_bounded q N 3 hq.2.2.1)
    (by simpa only [hB2] using hP2.2)
    (by simpa only [h2,hL2,hB2] using hE2)
  exact ⟨hZero,hA0,hA1,hA2,hL1,hL2,hL3,hB1,hB2,hB3⟩

theorem child_seven_one_four_nine_predecessor
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 5 ≤ N)
    (h0 : nextColumns q N 0 = 7) (h1 : nextColumns q N 1 = 1)
    (h2 : nextColumns q N 2 = 4) (h3 : nextColumns q N 3 = 9)
    (h4 : nextColumns q N 4 = 17 ∨ nextColumns q N 4 = 9 ∨
      nextColumns q N 4 = 14) :
    carry q N = 0 ∧ q 0 = 3 ∧ q 1 = 10 ∧ q 2 = 11 ∧ q 3 = 14 ∧
    carry q 1 = 0 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧ carry q 4 = 1 ∧
    backCarry q N 1 = 1 ∧ backCarry q N 2 = 1 ∧
    backCarry q N 3 = 1 ∧ backCarry q N 4 = 0 ∧
    ((nextColumns q N 4 = 17 ∧ q 4 = 8 ∧
        carry q 5 = 0 ∧ backCarry q N 5 = 0) ∨
      (nextColumns q N 4 = 9 ∧ q 4 = 4 ∧
        carry q 5 = 0 ∧ backCarry q N 5 = 0) ∨
      (nextColumns q N 4 = 9 ∧ q 4 = 9 ∧
        carry q 5 = 1 ∧ backCarry q N 5 = 0) ∨
      (nextColumns q N 4 = 14 ∧ q 4 = 6 ∧
        carry q 5 = 0 ∧ backCarry q N 5 = 1)) := by
  obtain ⟨hZero,hA0,hA1,hA2,hL1,hL2,hL3,hB1,hB2,hB3⟩ :=
    child_seven_one_four_predecessor q N hq
      (Nat.le_trans (by decide : 3 ≤ 5) hN) h0 h1 h2
  have h3N : 3 < N := Nat.lt_of_lt_of_le (by decide : 3 < 5) hN
  have h4N : 4 < N := Nat.lt_of_lt_of_le (by decide : 4 < 5) hN
  have hP3 := folded_ports q N 3 hq h3N
  have hE3 := nongrowing_balance q N 3 hq h3N hZero
  obtain ⟨hA3,hL4,hB4⟩ := scalar_nine_after_eleven (q 3) (carry q 4)
    (backCarry q N 4)
    (by simpa only [hL3] using hP3.1)
    (carry_bounded q N hq.2.2.1 4 (Nat.le_of_lt h4N))
    (backCarry_bounded q N 4 hq.2.2.1)
    (by simpa only [hB3] using hP3.2)
    (by simpa only [h3,hL3,hB3] using hE3)
  have hP4 := folded_ports q N 4 hq h4N
  have hE4 := nongrowing_balance q N 4 hq h4N hZero
  have hCases := scalar_fifth (nextColumns q N 4) (q 4) (carry q 5)
    (backCarry q N 5) h4
    (by simpa only [hL4] using hP4.1)
    (backCarry_bounded q N 5 hq.2.2.1)
    (by simpa only [hB4] using hP4.2)
    (by simpa only [hL4,hB4,Nat.add_zero] using hE4)
  exact ⟨hZero,hA0,hA1,hA2,hA3,hL1,hL2,hL3,hL4,hB1,hB2,hB3,hB4,hCases⟩

theorem child_seven_one_four_nine_actual_predecessor
    (n t : Nat) (ht : 1 ≤ t) (e d : Nat → Nat) (N M : Nat)
    (he : Canonical (orbit n (t - 1)) e N)
    (hd : Canonical (orbit n t) d M) (hN : 5 ≤ N)
    (hPrefix : columnSum d M 0 = 7 ∧ columnSum d M 1 = 1 ∧
      columnSum d M 2 = 4 ∧ columnSum d M 3 = 9 ∧
      (columnSum d M 4 = 17 ∨ columnSum d M 4 = 9 ∨
        columnSum d M 4 = 14)) :
    carry (columnSum e N) N = 0 ∧ M = N ∧
    (∀ i, i < M → nextColumns (columnSum e N) N i = columnSum d M i) ∧
    (columnSum e N) 0 = 3 ∧ (columnSum e N) 1 = 10 ∧ (columnSum e N) 2 = 11 ∧ (columnSum e N) 3 = 14 ∧
    carry (columnSum e N) 1 = 0 ∧ carry (columnSum e N) 2 = 1 ∧ carry (columnSum e N) 3 = 1 ∧ carry (columnSum e N) 4 = 1 ∧
    backCarry (columnSum e N) N 1 = 1 ∧ backCarry (columnSum e N) N 2 = 1 ∧
    backCarry (columnSum e N) N 3 = 1 ∧ backCarry (columnSum e N) N 4 = 0 ∧
    ((columnSum d M 4 = 17 ∧ (columnSum e N) 4 = 8 ∧
        carry (columnSum e N) 5 = 0 ∧ backCarry (columnSum e N) N 5 = 0) ∨
      (columnSum d M 4 = 9 ∧ (columnSum e N) 4 = 4 ∧
        carry (columnSum e N) 5 = 0 ∧ backCarry (columnSum e N) N 5 = 0) ∨
      (columnSum d M 4 = 9 ∧ (columnSum e N) 4 = 9 ∧
        carry (columnSum e N) 5 = 1 ∧ backCarry (columnSum e N) N 5 = 0) ∨
      (columnSum d M 4 = 14 ∧ (columnSum e N) 4 = 6 ∧
        carry (columnSum e N) 5 = 0 ∧ backCarry (columnSum e N) N 5 = 1)) := by
  let q : Nat → Nat := columnSum e N
  have hq : Admissible N q :=
    NormalizationBridge.canonical_admissible (orbit n (t-1)) e N he
  have hdBefore : Canonical (orbit n ((t-1)+1)) d M := by
    rw [clock_succ t ht]
    exact hd
  have hdStep : Canonical (step (orbit n (t-1))) d M := hdBefore
  obtain ⟨f,hf,hrep⟩ := representation_next (orbit n (t-1)) e q N he
    (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step (orbit n (t-1))) f d (nextWidth q N) M hf hdStep
  have hM : 5 ≤ M := next_width_room q N M hN hw
  have hMap (i : Nat) (hi : i < M) :
      nextColumns q N i = columnSum d M i :=
    (hrep i (by rw [hw]; exact hi)).symm.trans
      (hcols i (by rw [hw]; exact hi))
  have h0M : 0 < M := Nat.lt_of_lt_of_le (by decide : 0 < 5) hM
  have h1M : 1 < M := Nat.lt_of_lt_of_le (by decide : 1 < 5) hM
  have h2M : 2 < M := Nat.lt_of_lt_of_le (by decide : 2 < 5) hM
  have h3M : 3 < M := Nat.lt_of_lt_of_le (by decide : 3 < 5) hM
  have h4M : 4 < M := Nat.lt_of_lt_of_le (by decide : 4 < 5) hM
  obtain ⟨hD0,hD1,hD2,hD3,hD4⟩ := hPrefix
  have h4 : nextColumns q N 4 = 17 ∨ nextColumns q N 4 = 9 ∨
      nextColumns q N 4 = 14 := by
    simpa only [hMap 4 h4M] using hD4
  have hAll := child_seven_one_four_nine_predecessor q N hq hN
    ((hMap 0 h0M).trans hD0) ((hMap 1 h1M).trans hD1)
    ((hMap 2 h2M).trans hD2) ((hMap 3 h3M).trans hD3) h4
  have hNext : nextWidth q N = N := by
    unfold nextWidth
    exact if_pos hAll.1
  have hWidth : M = N := hw.symm.trans hNext
  have hProjected :
    carry q N = 0 ∧ q 0 = 3 ∧ q 1 = 10 ∧ q 2 = 11 ∧ q 3 = 14 ∧
    carry q 1 = 0 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧ carry q 4 = 1 ∧
    backCarry q N 1 = 1 ∧ backCarry q N 2 = 1 ∧
    backCarry q N 3 = 1 ∧ backCarry q N 4 = 0 ∧
    ((columnSum d M 4 = 17 ∧ q 4 = 8 ∧
        carry q 5 = 0 ∧ backCarry q N 5 = 0) ∨
      (columnSum d M 4 = 9 ∧ q 4 = 4 ∧
        carry q 5 = 0 ∧ backCarry q N 5 = 0) ∨
      (columnSum d M 4 = 9 ∧ q 4 = 9 ∧
        carry q 5 = 1 ∧ backCarry q N 5 = 0) ∨
      (columnSum d M 4 = 14 ∧ q 4 = 6 ∧
        carry q 5 = 0 ∧ backCarry q N 5 = 1)) := by
    simpa only [hMap 4 h4M] using hAll
  exact ⟨hProjected.1,hWidth,hMap,hProjected.2⟩

#print axioms child_seven_one_four_predecessor
#print axioms child_seven_one_four_nine_predecessor
#print axioms child_seven_one_four_nine_actual_predecessor
end P196.Direct196Nongrowth.ChildSevenOneFourNinePredecessor

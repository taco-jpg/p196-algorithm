import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED.
The [4,4,8,9,18] member of the provisional L family forces an actual
growing predecessor for every positive seed and age at least one.
The supplied canonical witnesses, complete map and width relation are retained.
No inverse enumeration, rank propagation or occurrence premise is used.
-/
namespace P196.Direct196Nongrowth.LFourFourEightNineEighteenGrowing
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

private theorem scalar_four (x c b : Nat)
    (_hx : x ≤ 18) (_hcb : c ≤ 1) (_hb : b ≤ 1)
    (_hc : c = x / 10) (_hr : 0 = (x + b) / 10)
    (_he : 4 + 10 * c = 2 * x + b) :
    x = 2 ∧ c = 0 ∧ b = 0 := by
  omega

private theorem scalar_eight (x c b : Nat)
    (_hx : x ≤ 18) (_hcb : c ≤ 1) (_hb : b ≤ 1)
    (_hc : c = x / 10) (_hr : 0 = (x + b) / 10)
    (_he : 8 + 10 * c = 2 * x + b) :
    x = 4 ∧ c = 0 ∧ b = 0 := by
  omega

private theorem scalar_nine (x c b : Nat)
    (_hx : x ≤ 18) (_hcb : c ≤ 1) (_hb : b ≤ 1)
    (_hc : c = x / 10) (_hr : 0 = (x + b) / 10)
    (_he : 9 + 10 * c = 2 * x + b) :
    x = 4 ∧ c = 0 ∧ b = 1 := by
  omega

private theorem scalar_eighteen_impossible (x c b : Nat)
    (_hx : x ≤ 18) (_hcb : c ≤ 1) (_hb : b ≤ 1)
    (_hc : c = x / 10)
    (_he : 18 + 10 * (c + 1) = 2 * x + b) : False := by
  omega

private theorem scalar_growing_four (x c b : Nat)
    (_hx : x ≤ 18) (_hcb : c ≤ 1) (_hb : b ≤ 1)
    (_hc : c = x / 10) (_hr : 1 = (x + b) / 10)
    (_he : 4 + 10 * c = x + 1) :
    x = 13 ∧ c = 1 := by
  omega

private theorem output_width (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 5 ≤ L)
    (h0 : q 0 = 4) (h1 : q 1 = 4) (h2 : q 2 = 8)
    (h3 : q 3 = 9) (h4 : q 4 = 18) : 9 ≤ L := by
  have hCases : L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 ∨ 9 ≤ L := by omega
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

/-- This exact five-column output cannot arise without a width increase. -/
theorem no_nongrowing_l_448918 (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 5 ≤ N) (hZero : carry q N = 0)
    (h0 : nextColumns q N 0 = 4) (h1 : nextColumns q N 1 = 4)
    (h2 : nextColumns q N 2 = 8) (h3 : nextColumns q N 3 = 9)
    (h4 : nextColumns q N 4 = 18) : False := by
  have hIndex (a : Nat) (ha : a < 5) : a < N :=
    Nat.lt_of_lt_of_le ha hN
  have hDigit (a : Nat) (ha : a < 5) : q a ≤ 18 :=
    hq.2.2.1 a (hIndex a ha)
  have hBit (a : Nat) : backCarry q N a ≤ 1 :=
    carry_bounded q N hq.2.2.1 (N - a) (Nat.sub_le N a)
  have hLowBit (a : Nat) (ha : a ≤ 5) : carry q a ≤ 1 :=
    carry_bounded q N hq.2.2.1 a (Nat.le_trans ha hN)
  have hLow0 : carry q 0 = 0 := rfl
  have hBack0 : backCarry q N 0 = 0 := by
    simpa only [backCarry,Nat.sub_zero] using hZero
  have hDiv0 : carry q 1 = q 0 / 10 := rfl
  have hStep0 := (fringe_carry_equations q N 0 hq (hIndex 0 (by decide))).2
  rw [hBack0] at hStep0
  have hEq0 := fringe_nongrowing_equation q N 0 hq (hIndex 0 (by decide)) hZero
  rw [h0,hBack0,hLow0] at hEq0
  have hEq0' : 4 + 10 * carry q 1 = 2 * q 0 + backCarry q N 1 := by
    simpa only [Nat.add_zero,Nat.zero_add] using hEq0
  obtain ⟨_hQ0,hLow1,hBack1⟩ := scalar_four
    (q 0) (carry q 1) (backCarry q N 1)
    (hDigit 0 (by decide)) (hLowBit 1 (by decide)) (hBit 1)
    hDiv0 hStep0 hEq0'
  have hDiv1 : carry q 2 = q 1 / 10 := by
    rw [carry,hLow1,Nat.add_zero]
  have hStep1 := (fringe_carry_equations q N 1 hq (hIndex 1 (by decide))).2
  rw [hBack1] at hStep1
  have hEq1 := fringe_nongrowing_equation q N 1 hq (hIndex 1 (by decide)) hZero
  rw [h1,hBack1,hLow1] at hEq1
  have hEq1' : 4 + 10 * carry q 2 = 2 * q 1 + backCarry q N 2 := by
    simpa only [Nat.add_zero,Nat.zero_add] using hEq1
  obtain ⟨_hQ1,hLow2,hBack2⟩ := scalar_four
    (q 1) (carry q 2) (backCarry q N 2)
    (hDigit 1 (by decide)) (hLowBit 2 (by decide)) (hBit 2)
    hDiv1 hStep1 hEq1'
  have hDiv2 : carry q 3 = q 2 / 10 := by
    rw [carry,hLow2,Nat.add_zero]
  have hStep2 := (fringe_carry_equations q N 2 hq (hIndex 2 (by decide))).2
  rw [hBack2] at hStep2
  have hEq2 := fringe_nongrowing_equation q N 2 hq (hIndex 2 (by decide)) hZero
  rw [h2,hBack2,hLow2] at hEq2
  have hEq2' : 8 + 10 * carry q 3 = 2 * q 2 + backCarry q N 3 := by
    simpa only [Nat.add_zero,Nat.zero_add] using hEq2
  obtain ⟨_hQ2,hLow3,hBack3⟩ := scalar_eight
    (q 2) (carry q 3) (backCarry q N 3)
    (hDigit 2 (by decide)) (hLowBit 3 (by decide)) (hBit 3)
    hDiv2 hStep2 hEq2'
  have hDiv3 : carry q 4 = q 3 / 10 := by
    rw [carry,hLow3,Nat.add_zero]
  have hStep3 := (fringe_carry_equations q N 3 hq (hIndex 3 (by decide))).2
  rw [hBack3] at hStep3
  have hEq3 := fringe_nongrowing_equation q N 3 hq (hIndex 3 (by decide)) hZero
  rw [h3,hBack3,hLow3] at hEq3
  have hEq3' : 9 + 10 * carry q 4 = 2 * q 3 + backCarry q N 4 := by
    simpa only [Nat.add_zero,Nat.zero_add] using hEq3
  obtain ⟨_hQ3,hLow4,hBack4⟩ := scalar_nine
    (q 3) (carry q 4) (backCarry q N 4)
    (hDigit 3 (by decide)) (hLowBit 4 (by decide)) (hBit 4)
    hDiv3 hStep3 hEq3'
  have hDiv4 : carry q 5 = q 4 / 10 := by
    rw [carry,hLow4,Nat.add_zero]
  have hEq4 := fringe_nongrowing_equation q N 4 hq (hIndex 4 (by decide)) hZero
  rw [h4,hBack4,hLow4] at hEq4
  have hEq4' : 18 + 10 * (carry q 5 + 1) = 2 * q 4 + backCarry q N 5 := by
    simpa only [Nat.add_zero,Nat.zero_add] using hEq4
  exact scalar_eighteen_impossible (q 4) (carry q 5) (backCarry q N 5)
    (hDigit 4 (by decide)) (hLowBit 5 (by decide)) (hBit 5) hDiv4 hEq4'

theorem l_448918_forces_growing_predecessor
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (m l : Nat → Nat) (M L : Nat)
    (hm : Canonical (orbit n (t - 1)) m M)
    (hl : Canonical (orbit n t) l L) (hL : 5 ≤ L)
    (hWord : columnSum l L 0 = 4 ∧ columnSum l L 1 = 4 ∧
      columnSum l L 2 = 8 ∧ columnSum l L 3 = 9 ∧ columnSum l L 4 = 18) :
    9 ≤ L ∧ 8 ≤ M ∧ carry (columnSum m M) M = 1 ∧ L = M + 1 ∧
      nextWidth (columnSum m M) M = L ∧
      (∀ i, i < L → nextColumns (columnSum m M) M i = columnSum l L i) ∧
      columnSum m M 0 = 13 ∧ carry (columnSum m M) 1 = 1 ∧
      backCarry (columnSum m M) M 1 ≤ 1 := by
  have _positiveSeed : 0 < n := hn
  obtain ⟨h0,h1,h2,h3,h4⟩ := hWord
  have hlNext : Canonical (orbit n ((t - 1) + 1)) l L := by
    rw [one_step_clock t ht]
    exact hl
  obtain ⟨hWidth,hMap⟩ := canonical_next_map n (t - 1) m l M L hm hlNext
  have hmA : Admissible M (columnSum m M) :=
    NormalizationBridge.canonical_admissible (orbit n (t - 1)) m M hm
  have hlA : Admissible L (columnSum l L) :=
    NormalizationBridge.canonical_admissible (orbit n t) l L hl
  have hL9 := output_width (columnSum l L) L hlA hL h0 h1 h2 h3 h4
  have hOut0 := (hMap 0 (Nat.lt_of_lt_of_le (by decide : 0 < 5) hL)).trans h0
  have hOut1 := (hMap 1 (Nat.lt_of_lt_of_le (by decide : 1 < 5) hL)).trans h1
  have hOut2 := (hMap 2 (Nat.lt_of_lt_of_le (by decide : 2 < 5) hL)).trans h2
  have hOut3 := (hMap 3 (Nat.lt_of_lt_of_le (by decide : 3 < 5) hL)).trans h3
  have hOut4 := (hMap 4 (Nat.lt_of_lt_of_le (by decide : 4 < 5) hL)).trans h4
  have hNonzero : carry (columnSum m M) M ≠ 0 := by
    intro hZero
    have hML : M = L := by
      simpa only [nextWidth,hZero,if_pos] using hWidth
    have hM5 : 5 ≤ M := by
      rw [hML]
      exact hL
    exact no_nongrowing_l_448918 (columnSum m M) M hmA hM5 hZero
      hOut0 hOut1 hOut2 hOut3 hOut4
  have hGrow := bit_one (carry (columnSum m M) M)
    (carry_bounded (columnSum m M) M hmA.2.2.1 M (Nat.le_refl M)) hNonzero
  have hML : M + 1 = L := by
    simpa only [nextWidth,if_neg hNonzero] using hWidth
  have hM8 : 8 ≤ M := by omega
  have hBack0 : backCarry (columnSum m M) M 0 = 1 := by
    simpa only [backCarry,Nat.sub_zero] using hGrow
  have hDiv : carry (columnSum m M) 1 = columnSum m M 0 / 10 := rfl
  have hStep := (fringe_carry_equations (columnSum m M) M 0 hmA hmA.1).2
  rw [hBack0] at hStep
  have hEq := next_column_overflow_outer (columnSum m M) M hmA.1 hGrow
  rw [hOut0] at hEq
  have hBackBit : backCarry (columnSum m M) M 1 ≤ 1 :=
    carry_bounded (columnSum m M) M hmA.2.2.1 (M - 1) (Nat.sub_le M 1)
  have hLowBit : carry (columnSum m M) 1 ≤ 1 :=
    carry_bounded (columnSum m M) M hmA.2.2.1 1
      (Nat.le_trans (by decide : 1 ≤ 8) hM8)
  obtain ⟨hHead,hLowOne⟩ := scalar_growing_four
    (columnSum m M 0) (carry (columnSum m M) 1) (backCarry (columnSum m M) M 1)
    (hmA.2.2.1 0 hmA.1) hLowBit hBackBit hDiv hStep hEq
  exact ⟨hL9,hM8,hGrow,hML.symm,hWidth,hMap,hHead,hLowOne,hBackBit⟩

#print axioms no_nongrowing_l_448918
#print axioms l_448918_forces_growing_predecessor
end P196.Direct196Nongrowth.LFourFourEightNineEighteenGrowing

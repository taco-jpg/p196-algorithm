import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED.
Exact necessary growing-predecessor profiles for outputs [1,1,2,2,8/9].
The SAME canonical witnesses and complete map are preserved. The factored
profiles retain all eight words for each output tail, both second phases,
and the explicitly free final reflected bit.
No saved inverse or rank calculation is replayed.
-/
namespace P196.Direct196Nongrowth.NOneOneTwoTwoHighParents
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

private theorem fringe_growing_equation (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hi0 : 0 < i) (hi : i < N)
    (hGrow : carry q N = 1) :
    nextColumns q N i + 10 * (carry q (i + 1) + backCarry q N (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q N i := by
  have hIndex : N - (i - 1) = N - i + 1 := by omega
  simpa only [backCarry,hIndex] using
    next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hGrow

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

private theorem scalar_fourth_low (x c b d : Nat)
    (_hx : x ≤ 18) (_hcBit : c ≤ 1) (_hb : b ≤ 1) (_hd : d ≤ 1)
    (_hc : c = x / 10) (_hr : b = (x + d) / 10)
    (_he : 10 * c = x + b) :
    x = 0 ∧ c = 0 ∧ b = 0 := by
  have hCCases : c = 0 ∨ c = 1 := by omega
  have hBCases : b = 0 ∨ b = 1 := by omega
  rcases hCCases with rfl | rfl <;>
    rcases hBCases with rfl | rfl <;> omega

private theorem input_width_eight (q : Nat → Nat) (N M : Nat)
    (hWidth : nextWidth q N = M) (hM : 9 ≤ M) : 8 ≤ N := by
  unfold nextWidth at hWidth
  split at hWidth <;> omega

private theorem growing_from_first_one (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (h0 : nextColumns q N 0 = 1) :
    carry q N = 1 := by
  by_cases hZero : carry q N = 0
  · have hLower := DecimalPrefixObstruction.no_overflow_outer_ge_two q N hq hZero
    omega
  · exact bit_one (carry q N)
      (carry_bounded q N hq.2.2.1 N (Nat.le_refl N)) hZero

private theorem scalar_growing_one (x c : Nat)
    (_hPos : 0 < x) (_hx : x ≤ 18) (_hcBit : c ≤ 1)
    (_hc : c = x / 10) (_he : 1 + 10 * c = x + 1) :
    x = 10 ∧ c = 1 := by
  have hCases : c = 0 ∨ c = 1 := by omega
  rcases hCases with rfl | rfl <;> omega

private theorem scalar_third_after_zero (x c b d : Nat)
    (_hx : x ≤ 18) (_hcBit : c ≤ 1) (_hb : b ≤ 1) (_hd : d ≤ 1)
    (_hc : c = x / 10) (_hr : b = (x + d) / 10)
    (_he : 2 + 10 * c = x + b) :
    (x = 2 ∧ c = 0 ∧ b = 0) ∨
      (x = 11 ∧ c = 1 ∧ b = 1) := by
  have hCCases : c = 0 ∨ c = 1 := by omega
  have hBCases : b = 0 ∨ b = 1 := by omega
  rcases hCCases with rfl | rfl <;>
    rcases hBCases with rfl | rfl <;> omega

private theorem scalar_third_after_nine (x c d : Nat)
    (_hx : x ≤ 18) (_hcBit : c ≤ 1) (_hd : d ≤ 1)
    (_hc : c = (x + 1) / 10) (_hr : 1 = (x + d) / 10)
    (_he : 2 + 10 * (c + 1) = x + 11) :
    x = 11 ∧ c = 1 := by
  have hCases : c = 0 ∨ c = 1 := by omega
  rcases hCases with rfl | rfl <;> omega

private theorem scalar_tail_after_zero (y x c b d : Nat)
    (hTail : y = 8 ∨ y = 9)
    (_hx : x ≤ 18) (_hcBit : c ≤ 1) (_hb : b ≤ 1) (_hd : d ≤ 1)
    (_hc : c = x / 10) (_hr : b = (x + d) / 10)
    (_he : y + 10 * c = x + b) :
    (c = 0 ∧ b = 0 ∧ ((y = 8 ∧ x = 8) ∨ (y = 9 ∧ x = 9 ∧ d = 0))) ∨
      (c = 1 ∧ b = 1 ∧ ((y = 8 ∧ x = 17) ∨ (y = 9 ∧ x = 18))) := by
  have hCCases : c = 0 ∨ c = 1 := by omega
  have hBCases : b = 0 ∨ b = 1 := by omega
  rcases hTail with rfl | rfl <;>
    rcases hCCases with rfl | rfl <;>
    rcases hBCases with rfl | rfl <;> omega

private theorem scalar_tail_after_nine (y x c d : Nat)
    (hTail : y = 8 ∨ y = 9)
    (_hx : x ≤ 18) (_hcBit : c ≤ 1) (_hd : d ≤ 1)
    (_hc : c = (x + 1) / 10) (_hr : 1 = (x + d) / 10)
    (_he : y + 10 * (c + 1) = x + 11) :
    c = 1 ∧ ((y = 8 ∧ x = 17) ∨ (y = 9 ∧ x = 18)) := by
  have hCases : c = 0 ∨ c = 1 := by omega
  rcases hTail with rfl | rfl <;>
    rcases hCases with rfl | rfl <;> omega

private theorem output_width (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 5 ≤ L)
    (h0 : q 0 = 1) (h1 : q 1 = 1) (h2 : q 2 = 2)
    (h3 : q 3 = 2) (h4 : q 4 = 8 ∨ q 4 = 9) : 9 ≤ L := by
  have hCases : L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 ∨ 9 ≤ L := by omega
  have hHigh : 8 ≤ q 4 := by omega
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

private theorem growing_initial_profile (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 5 ≤ N) (hGrow : carry q N = 1)
    (h0 : nextColumns q N 0 = 1) (h1 : nextColumns q N 1 = 1)
    (h2 : nextColumns q N 2 = 2) :
    q 0 = 10 ∧ carry q 1 = 1 ∧
      ((q 1 = 0 ∧ carry q 2 = 0 ∧ backCarry q N 1 = 0 ∧
          ((q 2 = 2 ∧ carry q 3 = 0 ∧ backCarry q N 2 = 0) ∨
           (q 2 = 11 ∧ carry q 3 = 1 ∧ backCarry q N 2 = 1))) ∨
       (q 1 = 9 ∧ carry q 2 = 1 ∧ backCarry q N 1 = 1 ∧
          q 2 = 11 ∧ carry q 3 = 1 ∧ backCarry q N 2 = 1)) := by
  have hIndex (a : Nat) (ha : a < 5) : a < N :=
    Nat.lt_of_lt_of_le ha hN
  have hDigit (a : Nat) (ha : a < 5) : q a ≤ 18 :=
    hq.2.2.1 a (hIndex a ha)
  have hBit (a : Nat) : backCarry q N a ≤ 1 :=
    carry_bounded q N hq.2.2.1 (N - a) (Nat.sub_le N a)
  have hLowBit (a : Nat) (ha : a ≤ 5) : carry q a ≤ 1 :=
    carry_bounded q N hq.2.2.1 a (Nat.le_trans ha hN)
  have hBack0 : backCarry q N 0 = 1 := by
    simpa only [backCarry,Nat.sub_zero] using hGrow
  have hDiv0 : carry q 1 = q 0 / 10 := rfl
  have hEq0 := next_column_overflow_outer q N hq.1 hGrow
  rw [h0] at hEq0
  obtain ⟨hQ0,hLow1⟩ := scalar_growing_one (q 0) (carry q 1)
    hq.2.1 (hDigit 0 (by decide)) (hLowBit 1 (by decide)) hDiv0 hEq0
  have hDiv1 : carry q 2 = (q 1 + 1) / 10 := by
    rw [carry,hLow1]
  have hStep1 := (fringe_carry_equations q N 1 hq (hIndex 1 (by decide))).2
  have hEq1 := fringe_growing_equation q N 1 hq (by decide) (hIndex 1 (by decide)) hGrow
  rw [h1,hQ0,hLow1,hBack0] at hEq1
  have hEq1' : 10 * carry q 2 = q 1 + backCarry q N 1 := by
    have hNumeralBalance :
        1 + 10 * (carry q 2 + 1) = q 1 + 10 + 1 + backCarry q N 1 := hEq1
    omega
  have hSecond := scalar_zero_or_nine
    (q 1) (carry q 2) (backCarry q N 1) (backCarry q N 2)
    (hDigit 1 (by decide)) (hLowBit 2 (by decide)) (hBit 1) (hBit 2)
    hDiv1 hStep1 hEq1'
  refine ⟨hQ0,hLow1,?_⟩
  rcases hSecond with ⟨hQ1,hLow2,hBack1⟩ | ⟨hQ1,hLow2,hBack1,hBack2⟩
  · have hDiv2 : carry q 3 = q 2 / 10 := by
      rw [carry,hLow2,Nat.add_zero]
    have hStep2 := (fringe_carry_equations q N 2 hq (hIndex 2 (by decide))).2
    have hEq2 := fringe_growing_equation q N 2 hq (by decide) (hIndex 2 (by decide)) hGrow
    rw [h2,hQ1,hLow2,hBack1] at hEq2
    have hEq2' : 2 + 10 * carry q 3 = q 2 + backCarry q N 2 := by
      simpa only [Nat.add_zero,Nat.zero_add] using hEq2
    have hThird := scalar_third_after_zero
      (q 2) (carry q 3) (backCarry q N 2) (backCarry q N 3)
      (hDigit 2 (by decide)) (hLowBit 3 (by decide)) (hBit 2) (hBit 3)
      hDiv2 hStep2 hEq2'
    exact Or.inl ⟨hQ1,hLow2,hBack1,hThird⟩
  · have hDiv2 : carry q 3 = (q 2 + 1) / 10 := by
      rw [carry,hLow2]
    have hStep2 := (fringe_carry_equations q N 2 hq (hIndex 2 (by decide))).2
    rw [hBack2] at hStep2
    have hEq2 := fringe_growing_equation q N 2 hq (by decide) (hIndex 2 (by decide)) hGrow
    rw [h2,hQ1,hLow2,hBack1,hBack2] at hEq2
    have hEq2' : 2 + 10 * (carry q 3 + 1) = q 2 + 11 := by omega
    obtain ⟨hQ2,hLow3⟩ := scalar_third_after_nine
      (q 2) (carry q 3) (backCarry q N 3)
      (hDigit 2 (by decide)) (hLowBit 3 (by decide)) (hBit 3)
      hDiv2 hStep2 hEq2'
    exact Or.inr ⟨hQ1,hLow2,hBack1,hQ2,hLow3,hBack2⟩

private theorem growing_fourth_profile (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 5 ≤ N) (hGrow : carry q N = 1)
    (h3 : nextColumns q N 3 = 2)
    (hThird : (q 2 = 2 ∧ carry q 3 = 0 ∧ backCarry q N 2 = 0) ∨
      (q 2 = 11 ∧ carry q 3 = 1 ∧ backCarry q N 2 = 1)) :
    (q 3 = 0 ∧ carry q 4 = 0 ∧ backCarry q N 3 = 0) ∨
      (q 2 = 11 ∧ q 3 = 9 ∧ carry q 4 = 1 ∧ backCarry q N 3 = 1 ∧ backCarry q N 4 = 1) := by
  have hIndex : 3 < N := Nat.lt_of_lt_of_le (by decide : 3 < 5) hN
  have hDigit : q 3 ≤ 18 := hq.2.2.1 3 hIndex
  have hBit (a : Nat) : backCarry q N a ≤ 1 :=
    carry_bounded q N hq.2.2.1 (N - a) (Nat.sub_le N a)
  have hLowBit : carry q 4 ≤ 1 :=
    carry_bounded q N hq.2.2.1 4 (Nat.le_trans (by decide : 4 ≤ 5) hN)
  have hStep3 := (fringe_carry_equations q N 3 hq hIndex).2
  have hEq3 := fringe_growing_equation q N 3 hq (by decide) hIndex hGrow
  rcases hThird with ⟨hQ2,hLow3,hBack2⟩ | ⟨hQ2,hLow3,hBack2⟩
  · have hDiv3 : carry q 4 = q 3 / 10 := by
      rw [carry,hLow3,Nat.add_zero]
    rw [h3,hQ2,hLow3,hBack2] at hEq3
    have hEq3' : 10 * carry q 4 = q 3 + backCarry q N 3 := by
      have hNumeralBalance :
          2 + 10 * (carry q 4 + 0) = q 3 + 2 + 0 + backCarry q N 3 := hEq3
      omega
    exact Or.inl (scalar_fourth_low
      (q 3) (carry q 4) (backCarry q N 3) (backCarry q N 4)
      hDigit hLowBit (hBit 3) (hBit 4) hDiv3 hStep3 hEq3')
  · have hDiv3 : carry q 4 = (q 3 + 1) / 10 := by
      rw [carry,hLow3]
    rw [h3,hQ2,hLow3,hBack2] at hEq3
    have hEq3' : 10 * carry q 4 = q 3 + backCarry q N 3 := by
      have hNumeralBalance :
          2 + 10 * (carry q 4 + 1) = q 3 + 11 + 1 + backCarry q N 3 := hEq3
      omega
    have hFourth := scalar_zero_or_nine
      (q 3) (carry q 4) (backCarry q N 3) (backCarry q N 4)
      hDigit hLowBit (hBit 3) (hBit 4) hDiv3 hStep3 hEq3'
    rcases hFourth with hZero | ⟨hQ3,hLow4,hBack3,hBack4⟩
    · exact Or.inl hZero
    · exact Or.inr ⟨hQ2,hQ3,hLow4,hBack3,hBack4⟩

private theorem growing_following_profile (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 5 ≤ N) (hGrow : carry q N = 1)
    (h3 : nextColumns q N 3 = 2)
    (h4 : nextColumns q N 4 = 8 ∨ nextColumns q N 4 = 9)
    (hThird : (q 2 = 2 ∧ carry q 3 = 0 ∧ backCarry q N 2 = 0) ∨
      (q 2 = 11 ∧ carry q 3 = 1 ∧ backCarry q N 2 = 1)) :
    ((q 3 = 0 ∧ carry q 4 = 0 ∧ backCarry q N 3 = 0 ∧
          ((carry q 5 = 0 ∧ backCarry q N 4 = 0 ∧
              ((nextColumns q N 4 = 8 ∧ q 4 = 8) ∨
               (nextColumns q N 4 = 9 ∧ q 4 = 9 ∧ backCarry q N 5 = 0))) ∨
           (carry q 5 = 1 ∧ backCarry q N 4 = 1 ∧
              ((nextColumns q N 4 = 8 ∧ q 4 = 17) ∨ (nextColumns q N 4 = 9 ∧ q 4 = 18))))) ∨
       (q 2 = 11 ∧ q 3 = 9 ∧ carry q 4 = 1 ∧ backCarry q N 3 = 1 ∧
          carry q 5 = 1 ∧ backCarry q N 4 = 1 ∧
          ((nextColumns q N 4 = 8 ∧ q 4 = 17) ∨ (nextColumns q N 4 = 9 ∧ q 4 = 18)))) := by
  have hFourth := growing_fourth_profile q N hq hN hGrow h3 hThird
  have hIndex : 4 < N := Nat.lt_of_lt_of_le (by decide : 4 < 5) hN
  have hDigit : q 4 ≤ 18 := hq.2.2.1 4 hIndex
  have hBit (a : Nat) : backCarry q N a ≤ 1 :=
    carry_bounded q N hq.2.2.1 (N - a) (Nat.sub_le N a)
  have hLowBit : carry q 5 ≤ 1 :=
    carry_bounded q N hq.2.2.1 5 hN
  have hStep4 := (fringe_carry_equations q N 4 hq hIndex).2
  have hEq4 := fringe_growing_equation q N 4 hq (by decide) hIndex hGrow
  rcases hFourth with ⟨hQ3,hLow4,hBack3⟩ | ⟨hQ2,hQ3,hLow4,hBack3,hBack4⟩
  · have hDiv4 : carry q 5 = q 4 / 10 := by
      rw [carry,hLow4,Nat.add_zero]
    rw [hQ3,hLow4,hBack3] at hEq4
    have hEq4' : nextColumns q N 4 + 10 * carry q 5 =
        q 4 + backCarry q N 4 := by
      simpa only [Nat.add_zero,Nat.zero_add] using hEq4
    have hTail := scalar_tail_after_zero (nextColumns q N 4) (q 4)
      (carry q 5) (backCarry q N 4) (backCarry q N 5) h4
      hDigit hLowBit (hBit 4) (hBit 5) hDiv4 hStep4 hEq4'
    exact Or.inl ⟨hQ3,hLow4,hBack3,hTail⟩
  · have hDiv4 : carry q 5 = (q 4 + 1) / 10 := by
      rw [carry,hLow4]
    rw [hBack4] at hStep4
    rw [hQ3,hLow4,hBack3,hBack4] at hEq4
    have hEq4' : nextColumns q N 4 + 10 * (carry q 5 + 1) =
        q 4 + 11 := by omega
    obtain ⟨hLow5,hTail⟩ := scalar_tail_after_nine (nextColumns q N 4) (q 4)
      (carry q 5) (backCarry q N 5) h4
      hDigit hLowBit (hBit 5) hDiv4 hStep4 hEq4'
    exact Or.inr ⟨hQ2,hQ3,hLow4,hBack3,hLow5,hBack4,hTail⟩

theorem n_one_one_two_two_high_profile (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 5 ≤ N)
    (hWord : nextColumns q N 0 = 1 ∧ nextColumns q N 1 = 1 ∧
      nextColumns q N 2 = 2 ∧ nextColumns q N 3 = 2 ∧
      (nextColumns q N 4 = 8 ∨ nextColumns q N 4 = 9)) :
    carry q N = 1 ∧ q 0 = 10 ∧ carry q 1 = 1 ∧ backCarry q N 5 ≤ 1 ∧
      ((q 1 = 0 ∧ carry q 2 = 0 ∧ backCarry q N 1 = 0 ∧
          ((q 2 = 2 ∧ carry q 3 = 0 ∧ backCarry q N 2 = 0) ∨
           (q 2 = 11 ∧ carry q 3 = 1 ∧ backCarry q N 2 = 1))) ∨
       (q 1 = 9 ∧ carry q 2 = 1 ∧ backCarry q N 1 = 1 ∧
          q 2 = 11 ∧ carry q 3 = 1 ∧ backCarry q N 2 = 1)) ∧
      ((q 3 = 0 ∧ carry q 4 = 0 ∧ backCarry q N 3 = 0 ∧
          ((carry q 5 = 0 ∧ backCarry q N 4 = 0 ∧
              ((nextColumns q N 4 = 8 ∧ q 4 = 8) ∨
               (nextColumns q N 4 = 9 ∧ q 4 = 9 ∧ backCarry q N 5 = 0))) ∨
           (carry q 5 = 1 ∧ backCarry q N 4 = 1 ∧
              ((nextColumns q N 4 = 8 ∧ q 4 = 17) ∨ (nextColumns q N 4 = 9 ∧ q 4 = 18))))) ∨
       (q 2 = 11 ∧ q 3 = 9 ∧ carry q 4 = 1 ∧ backCarry q N 3 = 1 ∧
          carry q 5 = 1 ∧ backCarry q N 4 = 1 ∧
          ((nextColumns q N 4 = 8 ∧ q 4 = 17) ∨ (nextColumns q N 4 = 9 ∧ q 4 = 18)))) := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hWord
  have hGrow := growing_from_first_one q N hq h0
  obtain ⟨hQ0,hLow1,hInitial⟩ := growing_initial_profile q N hq hN hGrow h0 h1 h2
  have hThird : (q 2 = 2 ∧ carry q 3 = 0 ∧ backCarry q N 2 = 0) ∨
      (q 2 = 11 ∧ carry q 3 = 1 ∧ backCarry q N 2 = 1) := by
    rcases hInitial with ⟨_hQ1,_hLow2,_hBack1,hThird⟩ |
      ⟨_hQ1,_hLow2,_hBack1,hQ2,hLow3,hBack2⟩
    · exact hThird
    · exact Or.inr ⟨hQ2,hLow3,hBack2⟩
  have hFollowing := growing_following_profile q N hq hN hGrow h3 h4 hThird
  have hBack5 : backCarry q N 5 ≤ 1 :=
    carry_bounded q N hq.2.2.1 (N - 5) (Nat.sub_le N 5)
  exact ⟨hGrow,hQ0,hLow1,hBack5,hInitial,hFollowing⟩


theorem n_one_one_two_two_high_parents (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (a m : Nat → Nat) (N M : Nat)
    (ha : Canonical (orbit n (t - 1)) a N)
    (hm : Canonical (orbit n t) m M) (hM : 5 ≤ M)
    (hWord : columnSum m M 0 = 1 ∧ columnSum m M 1 = 1 ∧
      columnSum m M 2 = 2 ∧ columnSum m M 3 = 2 ∧
      (columnSum m M 4 = 8 ∨ columnSum m M 4 = 9)) :
    9 ≤ M ∧ 8 ≤ N ∧ carry (columnSum a N) N = 1 ∧ M = N + 1 ∧
      nextWidth (columnSum a N) N = M ∧
      (∀ i, i < M → nextColumns (columnSum a N) N i = columnSum m M i) ∧
      (columnSum a N) 0 = 10 ∧ carry (columnSum a N) 1 = 1 ∧ backCarry (columnSum a N) N 5 ≤ 1 ∧
      (((columnSum a N) 1 = 0 ∧ carry (columnSum a N) 2 = 0 ∧ backCarry (columnSum a N) N 1 = 0 ∧
          (((columnSum a N) 2 = 2 ∧ carry (columnSum a N) 3 = 0 ∧ backCarry (columnSum a N) N 2 = 0) ∨
           ((columnSum a N) 2 = 11 ∧ carry (columnSum a N) 3 = 1 ∧ backCarry (columnSum a N) N 2 = 1))) ∨
       ((columnSum a N) 1 = 9 ∧ carry (columnSum a N) 2 = 1 ∧ backCarry (columnSum a N) N 1 = 1 ∧
          (columnSum a N) 2 = 11 ∧ carry (columnSum a N) 3 = 1 ∧ backCarry (columnSum a N) N 2 = 1)) ∧
      (((columnSum a N) 3 = 0 ∧ carry (columnSum a N) 4 = 0 ∧ backCarry (columnSum a N) N 3 = 0 ∧
          ((carry (columnSum a N) 5 = 0 ∧ backCarry (columnSum a N) N 4 = 0 ∧
              ((columnSum m M 4 = 8 ∧ (columnSum a N) 4 = 8) ∨
               (columnSum m M 4 = 9 ∧ (columnSum a N) 4 = 9 ∧ backCarry (columnSum a N) N 5 = 0))) ∨
           (carry (columnSum a N) 5 = 1 ∧ backCarry (columnSum a N) N 4 = 1 ∧
              ((columnSum m M 4 = 8 ∧ (columnSum a N) 4 = 17) ∨ (columnSum m M 4 = 9 ∧ (columnSum a N) 4 = 18))))) ∨
       ((columnSum a N) 2 = 11 ∧ (columnSum a N) 3 = 9 ∧ carry (columnSum a N) 4 = 1 ∧ backCarry (columnSum a N) N 3 = 1 ∧
          carry (columnSum a N) 5 = 1 ∧ backCarry (columnSum a N) N 4 = 1 ∧
          ((columnSum m M 4 = 8 ∧ (columnSum a N) 4 = 17) ∨ (columnSum m M 4 = 9 ∧ (columnSum a N) 4 = 18)))) := by
  have _positiveSeed : 0 < n := hn
  have hmNext : Canonical (orbit n ((t - 1) + 1)) m M := by
    rw [one_step_clock t ht]
    exact hm
  obtain ⟨hWidth,hMap⟩ := canonical_next_map n (t - 1) a m N M ha hmNext
  have haA : Admissible N (columnSum a N) :=
    NormalizationBridge.canonical_admissible (orbit n (t - 1)) a N ha
  have hmA : Admissible M (columnSum m M) :=
    NormalizationBridge.canonical_admissible (orbit n t) m M hm
  obtain ⟨h0,h1,h2,h3,h4⟩ := hWord
  have hM9 := output_width (columnSum m M) M hmA hM h0 h1 h2 h3 h4
  have hN8 := input_width_eight (columnSum a N) N M hWidth hM9
  have hN5 : 5 ≤ N := Nat.le_trans (by decide : 5 ≤ 8) hN8
  have hIndex (i : Nat) (hi : i < 5) : i < M :=
    Nat.lt_of_lt_of_le hi hM
  have hOutWord :
      nextColumns (columnSum a N) N 0 = 1 ∧
      nextColumns (columnSum a N) N 1 = 1 ∧
      nextColumns (columnSum a N) N 2 = 2 ∧
      nextColumns (columnSum a N) N 3 = 2 ∧
      (nextColumns (columnSum a N) N 4 = 8 ∨
       nextColumns (columnSum a N) N 4 = 9) := by
    rw [hMap 0 (hIndex 0 (by decide)),hMap 1 (hIndex 1 (by decide)),
      hMap 2 (hIndex 2 (by decide)),hMap 3 (hIndex 3 (by decide)),
      hMap 4 (hIndex 4 (by decide))]
    exact ⟨h0,h1,h2,h3,h4⟩
  obtain ⟨hGrow,hQ0,hLow1,hBack5,hInitial,hFollowing⟩ :=
    n_one_one_two_two_high_profile (columnSum a N) N haA hN5 hOutWord
  have hNM : N + 1 = M := by
    simpa only [nextWidth,hGrow,Nat.one_ne_zero,if_false] using hWidth
  refine ⟨hM9,hN8,hGrow,hNM.symm,hWidth,hMap,hQ0,hLow1,hBack5,hInitial,?_⟩
  simpa only [hMap 4 (hIndex 4 (by decide))] using hFollowing

#print axioms n_one_one_two_two_high_profile
#print axioms n_one_one_two_two_high_parents
end P196.Direct196Nongrowth.NOneOneTwoTwoHighParents

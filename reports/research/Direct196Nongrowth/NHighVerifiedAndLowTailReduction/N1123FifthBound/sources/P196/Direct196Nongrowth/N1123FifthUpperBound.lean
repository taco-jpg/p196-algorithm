import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED. Corrected sharp fifth-column bound for output prefix1123.
The earlier proposed bound10 was not written as a Lean theorem and is false for
the explicit finite row retained below. Bound11 leaves reflected carry4 free.
The initial helpers come from exact NOneOneTwoTwoHighParents source
a84482c676a766243dc33c533b774f435ab010f4. Ten are literal; growing_initial_profile
adds one typed numeral balance after an inherited native failure was reported.
No prior prefix classifier, inverse table, rank proof, provider or native suite is rerun.
The raw domain has predecessor width>=5; the canonical domain has positive age
and the SAME supplied predecessor/current rows with current width>=6.
No claim is made for an unsupplied predecessor at age0, or for MLow at time1.
-/
namespace P196.Direct196Nongrowth.N1123FifthUpperBound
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

/- The new arithmetic begins here. Earlier prefix112 proofs retain the explicit normalization repair above. -/
private theorem scalar_fourth_one_or_ten (x c b d p : Nat)
    (_hx : x ≤ 18) (_hcBit : c ≤ 1) (_hb : b ≤ 1)
    (_hd : d ≤ 1) (_hp : p ≤ 1)
    (_hc : c = (x + p) / 10) (_hr : b = (x + d) / 10)
    (_he : 1 + 10 * c = x + b) :
    (x = 1 ∧ c = 0 ∧ b = 0) ∨ (x = 10 ∧ c = 1 ∧ b = 1) := by
  have hCCases : c = 0 ∨ c = 1 := by omega
  have hBCases : b = 0 ∨ b = 1 := by omega
  rcases hCCases with rfl | rfl <;>
    rcases hBCases with rfl | rfl <;> omega

private theorem growing_fourth_three_profile (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 5 ≤ N) (hGrow : carry q N = 1)
    (h3 : nextColumns q N 3 = 3)
    (hThird : (q 2 = 2 ∧ carry q 3 = 0 ∧ backCarry q N 2 = 0) ∨
      (q 2 = 11 ∧ carry q 3 = 1 ∧ backCarry q N 2 = 1)) :
    (q 3 = 1 ∧ carry q 4 = 0 ∧ backCarry q N 3 = 0) ∨
      (q 3 = 10 ∧ carry q 4 = 1 ∧ backCarry q N 3 = 1) := by
  have hIndex : 3 < N := Nat.lt_of_lt_of_le (by decide : 3 < 5) hN
  have hBit (a : Nat) : backCarry q N a ≤ 1 :=
    carry_bounded q N hq.2.2.1 (N - a) (Nat.sub_le N a)
  have hLowBit (a : Nat) (ha : a ≤ 5) : carry q a ≤ 1 :=
    carry_bounded q N hq.2.2.1 a (Nat.le_trans ha hN)
  have hFringe := fringe_carry_equations q N 3 hq hIndex
  have hEq := fringe_growing_equation q N 3 hq (by decide) hIndex hGrow
  have hSimple : 1 + 10 * carry q 4 = q 3 + backCarry q N 3 := by
    rcases hThird with ⟨hQ2,hLow3,hBack2⟩ | ⟨hQ2,hLow3,hBack2⟩
    · rw [h3,hQ2,hLow3,hBack2] at hEq
      have hNumeralBalance :
          3 + 10 * (carry q 4 + 0) = q 3 + 2 + 0 + backCarry q N 3 := hEq
      omega
    · rw [h3,hQ2,hLow3,hBack2] at hEq
      have hNumeralBalance :
          3 + 10 * (carry q 4 + 1) = q 3 + 11 + 1 + backCarry q N 3 := hEq
      omega
  exact scalar_fourth_one_or_ten
    (q 3) (carry q 4) (backCarry q N 3) (backCarry q N 4) (carry q 3)
    (hq.2.2.1 3 hIndex) (hLowBit 4 (by decide)) (hBit 3)
    (hBit 4) (hLowBit 3 (by decide)) hFringe.1 hFringe.2 hSimple

private theorem scalar_fifth_eleven_bound (y z x c a b k : Nat)
    (hz : z ≤ 9) (hb : b ≤ 1) (ha : a = 1 + 9 * k)
    (he : y + 10 * (c + k) = x + a + k + b)
    (hc : z + 10 * c = x + k) : y ≤ 11 := by
  omega

theorem one_one_two_three_next_fifth_le_eleven
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 5 ≤ N)
    (hWord : nextColumns q N 0 = 1 ∧ nextColumns q N 1 = 1 ∧
      nextColumns q N 2 = 2 ∧ nextColumns q N 3 = 3) :
    nextColumns q N 4 ≤ 11 := by
  have hGrow := growing_from_first_one q N hq hWord.1
  have hInitial := growing_initial_profile q N hq hN hGrow
    hWord.1 hWord.2.1 hWord.2.2.1
  have hThird : (q 2 = 2 ∧ carry q 3 = 0 ∧ backCarry q N 2 = 0) ∨
      (q 2 = 11 ∧ carry q 3 = 1 ∧ backCarry q N 2 = 1) := by
    rcases hInitial.2.2 with ⟨_hQ1,_hLow2,_hBack1,hThird⟩ |
      ⟨_hQ1,_hLow2,_hBack1,hQ2,hLow3,hBack2⟩
    · exact hThird
    · exact Or.inr ⟨hQ2,hLow3,hBack2⟩
  have hFourth := growing_fourth_three_profile q N hq hN hGrow hWord.2.2.2 hThird
  have hMatched : q 3 = 1 + 9 * carry q 4 ∧ backCarry q N 3 = carry q 4 := by
    rcases hFourth with ⟨hQ3,hLow4,hBack3⟩ | ⟨hQ3,hLow4,hBack3⟩
    · rw [hQ3,hLow4,hBack3]
      exact ⟨rfl,rfl⟩
    · rw [hQ3,hLow4,hBack3]
      exact ⟨rfl,rfl⟩
  have hIndex : 4 < N := Nat.lt_of_lt_of_le (by decide : 4 < 5) hN
  have hEq := fringe_growing_equation q N 4 hq (by decide) hIndex hGrow
  rw [hMatched.2] at hEq
  exact scalar_fifth_eleven_bound
    (nextColumns q N 4) (output q 4) (q 4) (carry q 5)
    (q 3) (backCarry q N 4) (carry q 4)
    (output_bounded q 4)
    (carry_bounded q N hq.2.2.1 (N - 4) (Nat.sub_le N 4))
    hMatched.1 hEq (column_equation q 4)

theorem canonical_one_one_two_three_fifth_le_eleven
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (p d : Nat → Nat) (N L : Nat)
    (hp : Canonical (orbit n (t - 1)) p N)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (hWord : columnSum d L 0 = 1 ∧ columnSum d L 1 = 1 ∧
      columnSum d L 2 = 2 ∧ columnSum d L 3 = 3) :
    5 ≤ N ∧ carry (columnSum p N) N = 1 ∧ N + 1 = L ∧
      nextWidth (columnSum p N) N = L ∧
      (∀ i, i < L → nextColumns (columnSum p N) N i = columnSum d L i) ∧
      columnSum d L 4 ≤ 11 := by
  have _positiveSeed : 0 < n := hn
  have hdNext : Canonical (orbit n ((t - 1) + 1)) d L := by
    rw [one_step_clock t ht]
    exact hd
  obtain ⟨hWidth,hMap⟩ := canonical_next_map n (t - 1) p d N L hp hdNext
  have hN : 5 ≤ N := by
    unfold nextWidth at hWidth
    split at hWidth <;> omega
  have hpA : Admissible N (columnSum p N) :=
    NormalizationBridge.canonical_admissible (orbit n (t - 1)) p N hp
  have hOut : nextColumns (columnSum p N) N 0 = 1 ∧
      nextColumns (columnSum p N) N 1 = 1 ∧
      nextColumns (columnSum p N) N 2 = 2 ∧
      nextColumns (columnSum p N) N 3 = 3 := by
    rw [hMap 0 (by omega),hMap 1 (by omega),hMap 2 (by omega),hMap 3 (by omega)]
    exact hWord
  have hGrow := growing_from_first_one (columnSum p N) N hpA hOut.1
  have hNL : N + 1 = L := by
    simpa only [nextWidth,hGrow,Nat.one_ne_zero,if_false] using hWidth
  have hBound := one_one_two_three_next_fifth_le_eleven (columnSum p N) N hpA hN hOut
  rw [hMap 4 (by omega)] at hBound
  exact ⟨hN,hGrow,hNL,hWidth,hMap,hBound⟩

def ten_bound_counterexample : Nat → Nat
  | 0 => 10
  | 1 => 0
  | 2 => 2
  | 3 => 1
  | 4 => 9
  | 5 => 10
  | 6 => 9
  | 7 => 1
  | 8 => 2
  | 9 => 0
  | 10 => 10
  | _ => 0

private theorem ten_bound_counterexample_admissible :
    Admissible 11 ten_bound_counterexample := by
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro i hi
    have hCases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
        i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
    rcases hCases with h | h | h | h | h | h | h | h | h | h | h <;>
      subst i <;> decide
  · intro i hi
    have hCases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
        i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
    rcases hCases with h | h | h | h | h | h | h | h | h | h | h <;>
      subst i <;> decide
  · intro i hi hMiddle
    have hFive : i = 5 := by omega
    subst i
    decide

theorem one_one_two_three_fifth_ten_counterexample :
    Admissible 11 ten_bound_counterexample ∧
      nextColumns ten_bound_counterexample 11 0 = 1 ∧
      nextColumns ten_bound_counterexample 11 1 = 1 ∧
      nextColumns ten_bound_counterexample 11 2 = 2 ∧
      nextColumns ten_bound_counterexample 11 3 = 3 ∧
      nextColumns ten_bound_counterexample 11 4 = 11 ∧
      ¬ nextColumns ten_bound_counterexample 11 4 ≤ 10 := by
  refine ⟨ten_bound_counterexample_admissible,?_,?_,?_,?_,?_,?_⟩ <;> decide

#print axioms one_one_two_three_next_fifth_le_eleven
#print axioms canonical_one_one_two_three_fifth_le_eleven
#print axioms one_one_two_three_fifth_ten_counterexample

end P196.Direct196Nongrowth.N1123FifthUpperBound
